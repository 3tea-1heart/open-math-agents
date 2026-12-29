import OMAStatements.S_mo_258124
import Mathlib
-- Earlier partial proof by: gpt-6.3-astra

open OMA.S_mo_258124
open Matrix Polynomial
open Sum (inl inr)
namespace Generation

section Regular
variable {R M F : Type} [Ring R] [AddCommGroup M] [AddCommGroup F]

-- The depth counts free presentations until the kernel is a direct summand.
private def Splits [Module R M] (W : Submodule R M) : Prop :=
  ∃ p : M →ₗ[R] M, (∀ x, p x ∈ W) ∧ ∀ x ∈ W, p x = x

private def Depth (R : Type) [Ring R] : ℕ →
    ∀ {M : Type} [AddCommGroup M] [Module R M], Submodule R M → Prop
  | 0, _, _, _, W => Splits W
  | n+1, M, _, _, W =>
    ∀ (F : Type) [AddCommGroup F] [Module R F] [Module.Free R F]
      (f : F →ₗ[R] M), LinearMap.range f = W → Depth R n (LinearMap.ker f)

private lemma liftRange [Module R M] [Module R F] {L : Type} [AddCommGroup L]
    [Module R L] [Module.Free R L] (f : F →ₗ[R] M) (p : L →ₗ[R] M)
    (h : ∀ x, p x ∈ LinearMap.range f) :
    ∃ g : L →ₗ[R] F, ∀ x, f (g x) = p x := by
  obtain ⟨g,eq⟩ := Module.projective_lifting_property f.rangeRestrict
    (p.codRestrict (LinearMap.range f) h) f.surjective_rangeRestrict
  exact ⟨g, fun x => congrArg Subtype.val (DFunLike.congr_fun eq x)⟩

private lemma depth_map [Module R M] [Module R F] (n : ℕ)
    (i : M →ₗ[R] F) (r : F →ₗ[R] M) (ri : ∀ x, r (i x) = x)
    (W : Submodule R M) (h : Depth R n W) : Depth R n (W.map i) := by
  cases n with
  | zero =>
    change Splits W at h
    obtain ⟨p,hp,hq⟩ := h
    change Splits _
    refine ⟨i.comp (p.comp r), fun x => ⟨_,hp (r x),rfl⟩, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    simp [ri,hq x hx]
  | succ n =>
    intro L _ _ _ f hf
    have hr : LinearMap.range (r.comp f) = W := by
      rw [LinearMap.range_comp,hf,← Submodule.map_comp,show r.comp i = LinearMap.id from
        LinearMap.ext ri,Submodule.map_id]
    have hk : LinearMap.ker (r.comp f) = LinearMap.ker f := by
      ext x
      obtain ⟨y,_,e⟩ := show f x ∈ W.map i by rw [← hf]; exact ⟨x,rfl⟩
      simp only [LinearMap.mem_ker,LinearMap.comp_apply,← e,ri]
      exact ⟨fun hy => by rw [hy,map_zero], fun hy => by rw [← ri y,hy,map_zero]⟩
    rw [← hk]
    exact h L _ hr

section PolynomialStep
variable [Module R M] [Module R F] [Module (Polynomial R) M] [Module (Polynomial R) F]
  [IsScalarTower R (Polynomial R) M] [IsScalarTower R (Polynomial R) F]

private lemma constAct (r : R) (x : M) : (C r : Polynomial R) • x = r • x := by
  rw [show (C r : Polynomial R) = r • (1 : Polynomial R) by rw [← C_mul',mul_one],
    smul_assoc,one_smul]

private noncomputable def shiftX (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
    [Module (Polynomial R) M] [IsScalarTower R (Polynomial R) M] : M →ₗ[R] M where
  toFun x := (X : Polynomial R) • x
  map_add' := smul_add _
  map_smul' r x := by
    change (X : Polynomial R) • (r • x) = r • ((X : Polynomial R) • x)
    rw [← constAct r x,← constAct r ((X : Polynomial R) • x),← mul_smul,← mul_smul,X_mul_C]

private lemma freeRestrict [Module.Free (Polynomial R) M] : Module.Free R M :=
  Module.Free.of_basis ((basisMonomials R).smulTower
    (Module.Free.chooseBasis (Polynomial R) M))

-- A commutator equation has a solution on a polynomial free module:
-- prescribe values recursively on the powers of X times each basis vector.
private lemma solveShift [Module.Free (Polynomial R) M] (d : M →ₗ[R] F) :
    ∃ h : M →ₗ[R] F, ∀ x, h ((X : Polynomial R) • x) =
      (X : Polynomial R) • h x + d x := by
  let b := Module.Free.chooseBasis (Polynomial R) M
  let e := (basisMonomials R).smulTower b
  let v := fun (j : Module.Free.ChooseBasisIndex (Polynomial R) M) =>
    Nat.rec (motive := fun _ => F) 0
      (fun n a => (X : Polynomial R) • a + d (e (n,j)))
  let h := e.constr ℕ fun p => v p.2 p.1
  refine ⟨h,?_⟩
  have step (n j) : shiftX R M (e (n,j)) = e (n+1,j) := by
    change (X : Polynomial R) • e (n,j) = _
    simp only [e,Module.Basis.smulTower_apply,coe_basisMonomials,
      ← X_pow_eq_monomial,pow_succ',mul_smul]
  have eq : h.comp (shiftX R M) = (shiftX R F).comp h + d := by
    apply e.ext
    rintro ⟨n,j⟩
    simp only [LinearMap.comp_apply,LinearMap.add_apply,step,h,Module.Basis.constr_basis]
    rfl
  exact fun x => DFunLike.congr_fun eq x

private lemma polyLinear (p : F →ₗ[R] F)
    (h : ∀ x, p ((X : Polynomial R) • x) = (X : Polynomial R) • p x) :
    ∃ q : F →ₗ[Polynomial R] F, ∀ x, q x = p x := by
  refine ⟨{ toFun := p, map_add' := p.map_add, map_smul' := ?_ },fun _ => rfl⟩
  intro a x
  change p (a • x) = a • p x
  induction a using Polynomial.induction_on generalizing x with
  | C r => rw [constAct,constAct,map_smul]
  | add a b ha hb => rw [add_smul,add_smul,map_add,ha,hb]
  | monomial n a ih => rw [pow_succ,← mul_assoc,mul_smul,ih,h,mul_smul (C a * X ^ n) X]

private lemma splitPolynomial [Module.Free (Polynomial R) M]
    (f : F →ₗ[Polynomial R] M) (h : Splits ((LinearMap.range f).restrictScalars R)) :
    Splits (LinearMap.ker f) := by
  letI : Module.Free R M := freeRestrict (R := R)
  obtain ⟨p,hp,fixp⟩ := h
  obtain ⟨g,hg⟩ := liftRange (f.restrictScalars R) p hp
  change ∀ x, f (g x) = p x at hg
  let d := (g.comp (shiftX R M) - (shiftX R F).comp g).comp p
  have hd (x) : f (d x) = 0 := by
    change f (g ((X : Polynomial R) • p x) - (X : Polynomial R) • g (p x)) = 0
    rw [map_sub,map_smul f,hg,hg,fixp _ ((LinearMap.range f).smul_mem _ (hp x)),
      fixp _ (hp x),sub_self]
  let d' := d.codRestrict ((LinearMap.ker f).restrictScalars R) hd
  obtain ⟨u,hu⟩ := solveShift (R := R) d'
  let v := ((LinearMap.ker f).restrictScalars R).subtype.comp u
  have hv (x) : v ((X : Polynomial R) • x) = (X : Polynomial R) • v x + d x := by
    exact congrArg Subtype.val (hu x)
  have fv (x) : f (v x) = 0 := (u x).property
  let q := LinearMap.id - (g - v).comp (f.restrictScalars R)
  have hq (x) : q x = x - (g (f x) - v (f x)) := rfl
  have qX (x) : q ((X : Polynomial R) • x) = (X : Polynomial R) • q x := by
    have hx : d (f x) = g ((X : Polynomial R) • f x) - (X : Polynomial R) • g (f x) := by
      unfold d
      rw [LinearMap.comp_apply,fixp _ (show f x ∈ LinearMap.range f from ⟨x,rfl⟩)]
      rfl
    rw [hq,hq,map_smul,hv,hx,smul_sub,smul_sub]
    abel
  obtain ⟨q',eq⟩ := polyLinear q qX
  refine ⟨q',?_,?_⟩
  · intro x
    rw [eq,hq,LinearMap.mem_ker,map_sub,map_sub,hg,fv,
      fixp _ (show f x ∈ LinearMap.range f from ⟨x,rfl⟩),sub_zero,sub_self]
  · intro x hx
    rw [eq,hq,LinearMap.mem_ker.mp hx,map_zero,map_zero,sub_zero,sub_zero]

end PolynomialStep

private lemma polyTower [Module (Polynomial R) M] :
    letI := Module.compHom M (C : R →+* Polynomial R)
    IsScalarTower R (Polynomial R) M := by
  letI := Module.compHom M (C : R →+* Polynomial R)
  exact ⟨fun a b x => by rw [← C_mul',mul_smul]; rfl⟩

private lemma depth_step [Module (Polynomial R) M] [Module.Free (Polynomial R) M]
    [Module R M] [IsScalarTower R (Polynomial R) M] (n : ℕ)
    (W : Submodule (Polynomial R) M) (h : Depth R n (W.restrictScalars R)) :
    Depth (Polynomial R) (n+1) W := by
  induction n generalizing M with
  | zero =>
    intro F _ _ _ f hf
    letI := Module.compHom F (C : R →+* Polynomial R)
    letI : IsScalarTower R (Polynomial R) F := polyTower
    subst W
    exact splitPolynomial (R := R) f h
  | succ n ih =>
    intro F _ _ _ f hf
    letI := Module.compHom F (C : R →+* Polynomial R)
    letI : IsScalarTower R (Polynomial R) F := polyTower
    letI : Module.Free R F := freeRestrict (R := R)
    subst W
    apply ih
    exact h F (f.restrictScalars R) rfl

private lemma depth_tower (D : Type) [DivisionRing D] (n : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module (CentralPolynomial D n) M]
      [Module.Free (CentralPolynomial D n) M] (W : Submodule (CentralPolynomial D n) M),
      Depth (CentralPolynomial D n) n W := by
  induction n with
  | zero =>
    change ∀ (M : Type) [AddCommGroup M] [Module D M] [Module.Free D M]
      (W : Submodule D M), Depth D 0 W
    intro M _ _ _ W
    obtain ⟨V,h⟩ := Submodule.exists_isCompl W
    change Splits W
    exact ⟨W.projection V h,Submodule.projection_apply_mem h,
      fun _ hx => Submodule.projection_apply_of_mem_left h hx⟩
  | succ n ih =>
    let S := CentralPolynomial D n
    change ∀ (M : Type) [AddCommGroup M] [Module (Polynomial S) M]
      [Module.Free (Polynomial S) M] (W : Submodule (Polynomial S) M),
      Depth (Polynomial S) (n+1) W
    intro M _ _ _ W
    letI := Module.compHom M (C : S →+* Polynomial S)
    letI : IsScalarTower S (Polynomial S) M := polyTower
    letI : Module.Free S M := freeRestrict (R := S)
    exact depth_step n W (ih M (W.restrictScalars S))

end Regular

section Hilbert
variable {R : Type} [Ring R]

-- Adapted from Mathlib/RingTheory/Polynomial/Basic.lean (Kenny Lau, Apache 2.0).
-- Only powers of the central indeterminate move past coefficients here.
private lemma lcMem (I : Ideal (Polynomial R)) (n : ℕ) (x : R) :
    x ∈ I.leadingCoeffNth n ↔ ∃ p ∈ I, p.degree ≤ n ∧ p.leadingCoeff = x := by
  simp only [Ideal.leadingCoeffNth, Ideal.degreeLE, Submodule.mem_map, lcoeff_apply,
    Submodule.mem_inf,mem_degreeLE]
  constructor
  · rintro ⟨p,⟨hpdeg,hpI⟩,rfl⟩
    rcases lt_or_eq_of_le hpdeg with hpdeg | hpdeg
    · refine ⟨0,I.zero_mem,bot_le,?_⟩
      rw [leadingCoeff_zero,eq_comm]
      exact coeff_eq_zero_of_degree_lt hpdeg
    · refine ⟨p,hpI,le_of_eq hpdeg,?_⟩
      rw [Polynomial.leadingCoeff,natDegree,hpdeg,Nat.cast_withBot,WithBot.unbotD_coe]
  · rintro ⟨p,hpI,hpdeg,rfl⟩
    have t := add_tsub_cancel_of_le (natDegree_le_of_degree_le hpdeg)
    refine ⟨p * X ^ (n - p.natDegree),⟨?_,?_⟩,?_⟩
    · refine le_trans (degree_mul_le _ _) (le_trans
        (add_le_add degree_le_natDegree (degree_X_pow_le _)) ?_)
      rw [← Nat.cast_add,t]
    · rw [← X_pow_mul]
      exact I.mul_mem_left _ hpI
    · rw [Polynomial.leadingCoeff,← coeff_mul_X_pow p (n - p.natDegree),t]

private lemma lcMono (I : Ideal (Polynomial R)) {m n : ℕ} (h : m ≤ n) :
    I.leadingCoeffNth m ≤ I.leadingCoeffNth n := by
  intro x hx
  obtain ⟨p,a,b,c⟩ := (lcMem I m x).mp hx
  exact (lcMem I n x).mpr ⟨p,a,le_trans b (WithBot.coe_le_coe.mpr h),c⟩

private lemma polyNoetherian [inst : IsNoetherianRing R] :
    IsNoetherianRing (Polynomial R) := by
  classical
  apply isNoetherianRing_iff.mpr
  constructor
  intro I
  change Ideal (Polynomial R) at I
  let M := inst.wf.min (Set.range I.leadingCoeffNth) ⟨_,⟨0,rfl⟩⟩
  have hm : M ∈ Set.range I.leadingCoeffNth := WellFounded.min_mem _ _ _
  obtain ⟨N,hN⟩ := hm
  have maxN (k : ℕ) : I.leadingCoeffNth k ≤ I.leadingCoeffNth N := by
    rcases le_or_gt k N with h | h
    · exact lcMono I h
    by_contra e
    have t : ¬ M < I.leadingCoeffNth k := by
      refine WellFounded.not_lt_min inst.wf _ ?_
      exact ⟨k,rfl⟩
    rw [← hN] at t
    exact t ⟨lcMono I h.le,e⟩
  have fg : Submodule.FG (I.degreeLE N) :=
    isNoetherian_submodule_left.1
      (isNoetherian_of_fg_of_noetherian _ ⟨_,degreeLE_eq_span_X_pow.symm⟩) _
  obtain ⟨s,hs⟩ := fg
  let J : Ideal (Polynomial R) := Ideal.span ↑s
  have low : ∀ {x}, x ∈ I.degreeLE N → x ∈ J := by
    rw [← hs]
    intro x hx
    refine Submodule.span_induction (hx := hx) (fun _ h => Ideal.subset_span h)
      (Ideal.zero_mem J) (fun _ _ _ _ => Ideal.add_mem J) ?_
    intro c f _ hf
    rw [← C_mul']
    exact J.mul_mem_left _ hf
  refine ⟨s,le_antisymm (Ideal.span_le.2 fun x hx => ?_) ?_⟩
  · have mem : x ∈ I.degreeLE N := hs ▸ Submodule.subset_span hx
    exact mem.2
  · intro p hp
    change p ∈ J
    generalize hn : p.natDegree = k
    induction k using Nat.strong_induction_on generalizing p with
    | h k ih =>
      rcases le_or_gt k N with h | h
      · subst k
        exact low ⟨mem_degreeLE.2 (le_trans degree_le_natDegree (WithBot.coe_le_coe.2 h)),hp⟩
      have hp0 : p ≠ 0 := by
        rintro rfl
        simp only [natDegree_zero] at hn
        omega
      letI : Nontrivial R := by
        by_contra hh
        haveI : Subsingleton R := not_nontrivial_iff_subsingleton.mp hh
        exact hp0 (Polynomial.ext fun i => Subsingleton.elim _ _)
      have mem := maxN k ((lcMem I k p.leadingCoeff).2
        ⟨p,hp,hn ▸ degree_le_natDegree,rfl⟩)
      obtain ⟨q,hq,hdq,hlqp⟩ := (lcMem I N _).mp mem
      have hq0 : q ≠ 0 := by
        intro H
        apply hp0
        rw [← Polynomial.leadingCoeff_eq_zero,← hlqp,H,leadingCoeff_zero]
      let u := q * X ^ (k - q.natDegree)
      have h1 : p.degree = u.degree := by
        unfold u
        rw [Polynomial.degree_mul',Polynomial.degree_X_pow]
        · rw [degree_eq_natDegree hp0,degree_eq_natDegree hq0,← Nat.cast_add,
            add_tsub_cancel_of_le,hn]
          exact le_trans (natDegree_le_of_degree_le hdq) h.le
        rw [leadingCoeff_X_pow,mul_one]
        exact mt Polynomial.leadingCoeff_eq_zero.1 hq0
      have h2 : p.leadingCoeff = u.leadingCoeff := by
        unfold u
        rw [← hlqp,leadingCoeff_mul_X_pow]
      have ui : u ∈ I := by
        unfold u
        rw [← X_pow_mul]
        exact I.mul_mem_left _ hq
      have uj : u ∈ J := by
        unfold u
        rw [← X_pow_mul]
        exact J.mul_mem_left _ (low ⟨mem_degreeLE.2 hdq,hq⟩)
      have ht := degree_sub_lt_left h1 hp0 h2
      rw [degree_eq_natDegree hp0] at ht
      have sub : p - u ∈ J := by
        by_cases e : p - u = 0
        · rw [e]; exact J.zero_mem
        refine ih _ ?_ (I.sub_mem hp ui) rfl
        rwa [degree_eq_natDegree e,Nat.cast_lt,hn] at ht
      exact (sub_add_cancel p u) ▸ J.add_mem sub uj

private lemma towerNoetherian (D : Type) [DivisionRing D] (n : ℕ) :
    IsNoetherianRing (CentralPolynomial D n) := by
  induction n with
  | zero => exact inferInstanceAs (IsNoetherianRing D)
  | succ n ih =>
    letI := ih
    exact polyNoetherian (R := CentralPolynomial D n)

end Hilbert

def H2 : Prop :=
  ∀ (D : Type) [DivisionRing D] (k m : ℕ), 1 ≤ k → 3 ≤ m →
    let S := Polynomial (CentralPolynomial D k)
    ∀ X : (Matrix (Fin m) (Fin m) S)ˣ,
      (∀ i j, Polynomial.constantCoeff (X.val i j) =
        (1 : Matrix (Fin m) (Fin m) (CentralPolynomial D k)) i j) →
      (let I := Fin m ⊕ Fin 1
       ∃ L : List (Matrix I I S),
         (∀ T ∈ L, ∃ (i j : I) (c : S), i ≠ j ∧
           T = 1 + Matrix.single i j c) ∧
         Matrix.fromBlocks X.val (0 : Matrix (Fin m) (Fin 1) S)
           (0 : Matrix (Fin 1) (Fin m) S)
           (1 : Matrix (Fin 1) (Fin 1) S) = L.prod) →
      ∃ L : List (Matrix (Fin m) (Fin m) S),
        (∀ T ∈ L, ∃ (i j : Fin m) (c : S), i ≠ j ∧
          T = 1 + Matrix.single i j c) ∧ X.val = L.prod
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb976d29054ec2049e1394a8af95c381b0a34e/reductions/mo-258124.R1.H2.R1.lean#L43-L226 (via LTS Wiki)
section Helpers

open Matrix Polynomial
open Sum (inl inr)

variable {R S I J : Type} [Ring R] [Ring S] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

private def E (M : Matrix I I R) : Prop :=
  ∃ L : List (Matrix I I R), (∀ T ∈ L, ∃ (i j : I) (c : R), i ≠ j ∧
    T = 1 + Matrix.single i j c) ∧ M = L.prod

private lemma eid : E (1 : Matrix I I R) := ⟨[], by simp, rfl⟩

private lemma shear {i j : I} (h : i ≠ j) (c : R) :
    E (1 + Matrix.single i j c) :=
  ⟨[1 + Matrix.single i j c], fun T ht => ⟨i,j,c,h,List.mem_singleton.mp ht⟩,
    by rw [List.prod_singleton]⟩

private lemma emul {A B : Matrix I I R} (a : E A) (b : E B) : E (A * B) := by
  obtain ⟨L,h,rfl⟩ := a
  obtain ⟨K,g,rfl⟩ := b
  exact ⟨L ++ K, fun T t => (List.mem_append.mp t).elim (h T) (g T),
    by rw [List.prod_append]⟩

private lemma eind {P : Matrix I I R → Prop} {A : Matrix I I R} (h : E A)
    (one : P 1) (step : ∀ (i j : I) (c : R), i ≠ j → ∀ B, P B →
      P ((1 + Matrix.single i j c) * B)) : P A := by
  obtain ⟨L,g,rfl⟩ := h
  induction L with
  | nil => exact one
  | cons T L ih =>
    obtain ⟨i,j,c,n,rfl⟩ := g T (List.mem_cons_self ..)
    rw [List.prod_cons]
    exact step i j c n _ (ih fun U u => g U (List.mem_cons_of_mem _ u))

private lemma einv {A : Matrix I I R} (a : E A) :
    ∃ B, E B ∧ A * B = 1 ∧ B * A = 1 := by
  refine eind (P := fun M => ∃ B, E B ∧ M * B = 1 ∧ B * M = 1) a
    ⟨1,eid,one_mul _,one_mul _⟩ ?_
  rintro i j c n M ⟨B,b,u,v⟩
  refine ⟨_,emul b (shear n (-c)),?_,?_⟩
  · rw [mul_assoc, ← mul_assoc M, u, one_mul]
    simp [mul_add, add_mul, n.symm, ← Matrix.single_neg, add_assoc]
  · rw [mul_assoc, ← mul_assoc (1 + Matrix.single i j (-c))]
    have t : (1 + Matrix.single i j (-c)) * (1 + Matrix.single i j c) = 1 := by
      simp [mul_add, add_mul, n.symm, ← Matrix.single_neg, add_assoc]
    rw [t, one_mul, v]

private lemma eunit {A : Matrix I I R} (h : E A) : IsUnit A := by
  obtain ⟨B,_,u,v⟩ := einv h
  exact ⟨⟨A,B,u,v⟩,rfl⟩

private lemma emap (f : R →+* S) {A : Matrix I I R} (h : E A) :
    E (f.mapMatrix A) := by
  refine eind (P := fun M => E (f.mapMatrix M)) h (by rw [map_one]; exact eid) ?_
  intro i j c n B b
  rw [map_mul, map_add, map_one]
  refine emul ?_ b
  have t : f.mapMatrix (Matrix.single i j c) = Matrix.single i j (f c) := by
    apply Matrix.ext
    intro x y
    change f (Matrix.single i j c x y) = _
    simp [Matrix.single, apply_ite f]
  rw [t]
  exact shear n _

private lemma erename (e : I ≃ J) {A : Matrix I I R} (h : E A) :
    E (reindexRingEquiv R e A) := by
  refine eind (P := fun M => E (reindexRingEquiv R e M)) h
    (by rw [map_one]; exact eid) ?_
  intro i j c n B b
  rw [map_mul, map_add, map_one]
  refine emul ?_ b
  change E (1 + (Matrix.single i j c).submatrix e.symm e.symm)
  rw [submatrix_single_equiv]
  exact shear (e.injective.ne n) _

private lemma unrename (e : I ≃ J) {A : Matrix I I R}
    (h : E (reindexRingEquiv R e A)) : E A := by
  have t := erename e.symm h
  rw [← symm_reindexRingEquiv, RingEquiv.symm_apply_apply] at t
  exact t

private lemma eblock (I : Type) [Fintype I] [DecidableEq I] {A : Matrix J J R}
    (h : E A) : E (fromBlocks (1 : Matrix I I R) 0 0 A) := by
  refine eind (P := fun M => E (fromBlocks (1 : Matrix I I R) 0 0 M)) h
    (by rw [fromBlocks_one]; exact eid) ?_
  intro i j c n B b
  have t : fromBlocks (1 : Matrix I I R) 0 0 (1 + Matrix.single i j c) =
      1 + Matrix.single (inr i) (inr j) c := by
    apply Matrix.ext
    intro x y
    cases x <;> cases y <;> simp [Matrix.single, Matrix.one_apply]
  have a := shear (show (inr i : I ⊕ J) ≠ inr j by simpa using n) c
  rw [← t] at a
  simpa [fromBlocks_multiply] using emul a b

private lemma upper (A : Matrix I J R) :
    E (fromBlocks (1 : Matrix I I R) A 0 (1 : Matrix J J R)) := by
  refine Matrix.induction_on' (P := fun M => E (fromBlocks (1 : Matrix I I R) M 0 (1 : Matrix J J R)))
    A (by rw [fromBlocks_one]; exact eid) ?_ ?_
  · intro B C b c
    simpa [fromBlocks_multiply, add_comm] using emul b c
  · intro i j c
    have t : fromBlocks (1 : Matrix I I R) (Matrix.single i j c) 0 (1 : Matrix J J R) =
        1 + Matrix.single (inl i) (inr j) c := by
      apply Matrix.ext
      intro x y
      cases x <;> cases y <;> simp [Matrix.single, Matrix.one_apply]
    rw [t]
    exact shear (by simp) _

private lemma lower (A : Matrix J I R) :
    E (fromBlocks (1 : Matrix I I R) 0 A (1 : Matrix J J R)) := by
  refine Matrix.induction_on' (P := fun M => E (fromBlocks (1 : Matrix I I R) 0 M (1 : Matrix J J R)))
    A (by rw [fromBlocks_one]; exact eid) ?_ ?_
  · intro B C b c
    simpa [fromBlocks_multiply, add_comm] using emul b c
  · intro i j c
    have t : fromBlocks (1 : Matrix I I R) 0 (Matrix.single i j c) (1 : Matrix J J R) =
        1 + Matrix.single (inr i) (inl j) c := by
      apply Matrix.ext
      intro x y
      cases x <;> cases y <;> simp [Matrix.single, Matrix.one_apply]
    rw [t]
    exact shear (by simp) _

private def GE (A : Matrix I I R) : Prop :=
  ∃ (d : I → Rˣ) (B : Matrix I I R), E B ∧ A = diagonal (fun i => (d i : R)) * B

private lemma moveDiag {A : Matrix I I R} (a : E A) (d : I → Rˣ) :
    ∃ B, E B ∧ A * diagonal (fun i => (d i : R)) =
      diagonal (fun i => (d i : R)) * B := by
  let Δ := diagonal (fun i => (d i : R))
  refine eind (P := fun M => ∃ B, E B ∧ M * Δ = Δ * B) a ⟨1,eid,by simp⟩ ?_
  rintro i j c n M ⟨B,b,t⟩
  let u := (↑(d i)⁻¹ : R) * c * (d j : R)
  have e : Matrix.single i j c * Δ = Δ * Matrix.single i j u := by
    apply Matrix.ext
    intro x y
    rw [mul_diagonal, diagonal_mul]
    by_cases hx : i = x
    · subst x
      by_cases hy : j = y
      · subst y
        simp [Matrix.single, u, ← mul_assoc]
      · simp [Matrix.single, hy]
    · simp [Matrix.single, hx]
  refine ⟨_,emul (shear n u) b,?_⟩
  rw [mul_assoc, t, ← mul_assoc, ← mul_assoc, add_mul, one_mul, e, mul_add, mul_one]

private lemma geleft {A B : Matrix I I R} (a : E A) (b : GE B) : GE (A * B) := by
  obtain ⟨d,M,h,rfl⟩ := b
  obtain ⟨N,g,t⟩ := moveDiag a d
  exact ⟨d,_,emul g h,by rw [← mul_assoc,t,mul_assoc]⟩

private lemma geright {A B : Matrix I I R} (a : GE A) (b : E B) : GE (A * B) := by
  obtain ⟨d,M,h,rfl⟩ := a
  exact ⟨d,_,emul h b,mul_assoc ..⟩

private lemma gemap (f : R →+* S) {A : Matrix I I R} (a : GE A) :
    GE (f.mapMatrix A) := by
  obtain ⟨d,M,h,rfl⟩ := a
  refine ⟨fun i => Units.map f.toMonoidHom (d i),_,emap f h,?_⟩
  rw [map_mul]
  congr 1
  apply Matrix.ext
  intro i j
  change f (diagonal (fun i => (d i : R)) i j) = diagonal (fun i => f (d i)) i j
  simp [diagonal_apply, apply_ite f]

private lemma gerename (e : I ≃ J) {A : Matrix I I R} (a : GE A) :
    GE (reindexRingEquiv R e A) := by
  obtain ⟨d,M,h,rfl⟩ := a
  refine ⟨fun i => d (e.symm i),_,erename e h,?_⟩
  rw [map_mul]
  congr 1
  apply Matrix.ext
  intro i j
  change diagonal (fun i => (d i : R)) (e.symm i) (e.symm j) = _
  simp [diagonal_apply]

-- A degree descent works for left row operations over a division ring polynomial ring.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb976d29054ec2049e1394a8af95c381b0a34e/reductions/mo-258124.R1.H2.R1.lean#L439-L469 (via LTS Wiki)
private noncomputable def lin (A : Matrix I J R) : Matrix I J (Polynomial R) :=
  Matrix.of fun i j => C (A i j) * X

private lemma lin_right (A B : Matrix I I R) :
    lin (A * B) = lin A * C.mapMatrix B := by
  apply Matrix.ext
  intro i j
  change C ((A * B) i j) * X = _
  rw [Matrix.mul_apply,map_sum,Finset.sum_mul,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change C (A i k * B k j) * X = C (A i k) * X * C (B k j)
  rw [map_mul,mul_assoc,mul_assoc,X_mul_C]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb976d29054ec2049e1394a8af95c381b0a34e/reductions/mo-258124.R1.H2.R1.lean#L656-L658 (via LTS Wiki)
private def pad (J : Type) [DecidableEq J] (A : Matrix I I R) :=
  fromBlocks A 0 0 (1 : Matrix J J R)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb976d29054ec2049e1394a8af95c381b0a34e/reductions/mo-258124.R1.H2.R1.lean#L685-L698 (via LTS Wiki)
private lemma padRename {K L : Type} [Fintype K] [Fintype L] [DecidableEq K]
    [DecidableEq L] (e : I ≃ J) (f : K ≃ L) (A : Matrix I I R) :
    reindexRingEquiv R (Equiv.sumCongr e f) (pad K A) =
      pad L (reindexRingEquiv R e A) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j
  · rfl
  · rfl
  · rfl
  · rename_i i j
    change (1 : Matrix K K R) (f.symm i) (f.symm j) = (1 : Matrix L L R) i j
    simp [Matrix.one_apply]

-- Stabilization and the two eliminations of a block matrix.
private def SE (A : Matrix I I R) : Prop :=
  ∃ n : ℕ, E (pad (Fin n) A)

private lemma flipPad (A : Matrix I I R) (J : Type) [Fintype J] [DecidableEq J] :
    reindexRingEquiv R (Equiv.sumComm I J) (pad J A) =
      fromBlocks (1 : Matrix J J R) 0 0 A := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> rfl

private lemma epad (J : Type) [Fintype J] [DecidableEq J] {A : Matrix I I R}
    (a : E A) : E (pad J A) := by
  apply unrename (Equiv.sumComm I J)
  rw [flipPad]
  exact eblock J a

private lemma stableOfE {A : Matrix I I R} (a : E A) : SE A :=
  ⟨0,epad _ a⟩

private lemma padCombine {K : Type} [Fintype K] [DecidableEq K]
    (A : Matrix I I R) :
    reindexRingEquiv R (Equiv.sumAssoc I J K) (pad K (pad J A)) = pad (J ⊕ K) A := by
  apply Matrix.ext
  intro i j
  rcases i with i | (i|i) <;> rcases j with j | (j|j) <;>
    simp [coe_reindexRingEquiv,Matrix.reindex_apply,pad,Matrix.one_apply]

private lemma epadChange {K : Type} [Fintype K] [DecidableEq K] {A : Matrix I I R}
    (f : J ≃ K) (a : E (pad J A)) : E (pad K A) := by
  have t := erename (Equiv.sumCongr (Equiv.refl I) f) a
  rwa [padRename,reindexRingEquiv_refl,RingEquiv.refl_apply] at t

private lemma seDrop {A : Matrix I I R} (a : SE (pad J A)) : SE A := by
  obtain ⟨n,h⟩ := a
  have t := erename (Equiv.sumAssoc I J (Fin n)) h
  rw [padCombine] at t
  exact ⟨_,epadChange (Fintype.equivFin _) t⟩

private lemma epadMore {A : Matrix I I R} {n m : ℕ}
    (h : E (pad (Fin n) A)) (le : n ≤ m) : E (pad (Fin m) A) := by
  have t := erename (Equiv.sumAssoc I (Fin n) (Fin (m-n))) (epad (Fin (m-n)) h)
  rw [padCombine] at t
  exact epadChange (Fintype.equivOfCardEq (by simp; omega)) t

private lemma sePad (J : Type) [Fintype J] [DecidableEq J] {A : Matrix I I R}
    (h : SE A) : SE (pad J A) := by
  obtain ⟨n,a⟩ := h
  refine ⟨n,unrename (Equiv.sumAssoc I J (Fin n)) ?_⟩
  rw [padCombine]
  exact epadChange (Fintype.equivFin (J ⊕ Fin n)).symm
    (epadMore a (by simp))

private lemma seRename (e : I ≃ J) {A : Matrix I I R} (h : SE A) :
    SE (reindexRingEquiv R e A) := by
  obtain ⟨n,a⟩ := h
  refine ⟨n,?_⟩
  rw [← padRename e (Equiv.refl (Fin n))]
  exact erename _ a

private lemma seMul {A B : Matrix I I R} (a : SE A) (b : SE B) : SE (A * B) := by
  obtain ⟨n,p⟩ := a
  obtain ⟨m,q⟩ := b
  refine ⟨max n m,?_⟩
  simpa [pad,fromBlocks_multiply] using
    emul (epadMore p (le_max_left n m)) (epadMore q (le_max_right n m))

private lemma seExchange (A : Matrix I J R) (B : Matrix J I R)
    (h : SE (1 - B * A)) : SE (1 - A * B) := by
  have d := seRename (Equiv.sumComm J I) (sePad I h)
  rw [flipPad] at d
  have t : SE (fromBlocks 1 A B 1) := by
    have u := seMul (seMul (stableOfE (lower B)) d) (stableOfE (upper A))
    simpa [fromBlocks_multiply,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using u
  have u := seMul (seMul (stableOfE (upper (-A))) t) (stableOfE (lower (-B)))
  apply seDrop (J := J)
  simpa [pad,fromBlocks_multiply,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using u

private lemma linCross (A : Matrix I J R) (B : Matrix J I R) :
    lin (A * B) = lin A * B.map C := by
  apply Matrix.ext
  intro i j
  change C ((A * B) i j) * X = _
  rw [Matrix.mul_apply,map_sum,Finset.sum_mul,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change C (A i k * B k j) * X = C (A i k) * X * C (B k j)
  rw [map_mul,mul_assoc,mul_assoc,X_mul_C]

private lemma linCross' (A : Matrix I J R) (B : Matrix J I R) :
    lin (A * B) = A.map C * lin B := by
  apply Matrix.ext
  intro i j
  change C ((A * B) i j) * X = _
  rw [Matrix.mul_apply,map_sum,Finset.sum_mul,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change C (A i k * B k j) * X = C (A i k) * (C (B k j) * X)
  rw [map_mul,mul_assoc]

private lemma linSwap (A : Matrix I J R) (B : Matrix J I R)
    (h : SE (1 - lin (B * A))) : SE (1 - lin (A * B)) := by
  rw [linCross'] at h
  rw [linCross]
  exact seExchange _ _ h

private lemma linZero : lin (0 : Matrix I I R) = 0 := by
  ext i j
  simp [lin]

private lemma linAdd (A B : Matrix I I R) :
    lin (A + B) = lin A + lin B := by
  ext i j
  simp [lin,add_mul]

private lemma linDisjoint (A B : Matrix I I R) (z : A * B = 0) :
    lin A * lin B = 0 := by
  have h : lin A * C.mapMatrix B = 0 := by rw [← lin_right,z,linZero]
  apply Matrix.ext
  intro i j
  have h' := congrArg (fun T : Matrix I I (Polynomial R) => T i j * X) h
  change (lin A * C.mapMatrix B) i j * X = (0 : Polynomial R) * X at h'
  rw [Matrix.mul_apply,Finset.sum_mul,zero_mul] at h'
  rw [Matrix.mul_apply]
  refine Eq.trans (Finset.sum_congr rfl ?_) h'
  intro k _
  change lin A i k * (C (B k j) * X) = lin A i k * C (B k j) * X
  rw [mul_assoc]

private lemma linCombine (A B : Matrix I I R) (z : A * B = 0) :
    (1 - lin A) * (1 - lin B) = 1 - lin (A+B) := by
  rw [sub_mul,one_mul,mul_sub,mul_one,linDisjoint _ _ z,sub_zero,linAdd]
  abel

private lemma linFactor (A B : Matrix I I R) (z : A * B = 0)
    (a : SE (1 - lin A)) (b : SE (1 - lin B)) : SE (1 - lin (A+B)) := by
  rw [← linCombine _ _ z]
  exact seMul a b

private lemma linNilZero : SE (1 - lin (0 : Matrix I I R)) := by
  rw [linZero,sub_zero]
  exact stableOfE eid

-- If L lifts the action of A*B through B, its error is supported on the kernel.
private lemma linLift (A : Matrix I J R) (B : Matrix J I R) (L : Matrix J J R)
    (e : L * B = B * (A * B)) (l : SE (1 - lin L))
    (d : SE (1 - lin (L - B * A))) : SE (1 - lin (A * B)) := by
  apply linSwap
  have z : (L - B * A) * (B * A) = 0 := by
    rw [← Matrix.mul_assoc,Matrix.sub_mul,e,Matrix.mul_assoc B A B,sub_self,Matrix.zero_mul]
  have u := linCombine _ _ z
  rw [sub_add_cancel] at u
  obtain ⟨n,t⟩ := d
  obtain ⟨T,a,_,v⟩ := einv t
  have b := seMul (stableOfE a) (sePad (Fin n) l)
  rw [← u] at b
  have eq : ∀ P Q : Matrix J J (Polynomial R),
      pad (Fin n) (P * Q) = pad (Fin n) P * pad (Fin n) Q := by
    intro P Q
    simp [pad,fromBlocks_multiply]
  rw [eq,← mul_assoc,v,one_mul] at b
  exact seDrop b

-- Matrices act on the right of rows in free left modules.
private lemma asRows (f : (I → R) →ₗ[R] (J → R)) :
    ∃ P : Matrix I J R, ∀ x, x ᵥ* P = f x := by
  refine ⟨f.toMatrixRight',fun x => ?_⟩
  exact DFunLike.congr_fun (LinearMap.toMatrixRight'.symm_apply_apply f) x

private def Lowers (N : Matrix I I R) (W : ℕ → Submodule R (I → R)) (h : ℕ) : Prop :=
  (∀ x, x ᵥ* N ∈ W h) ∧ ∀ i < h, ∀ x ∈ W (i+1), x ᵥ* N ∈ W i

private lemma splitLowers (W : ℕ → Submodule R (I → R))
    (mono : Monotone W) (zero : W 0 = ⊥) (h : ℕ)
    (split : ∀ i ≤ h, Splits (W i)) (N : Matrix I I R) (low : Lowers N W h) :
    SE (1 - lin N) := by
  induction h generalizing N with
  | zero =>
    have z : N = 0 := by
      apply Matrix.ext_iff_vecMul.mpr
      intro x
      have t := low.1 x
      rw [zero,Submodule.mem_bot] at t
      rw [vecMul_zero,t]
    rw [z]
    exact linNilZero
  | succ h ih =>
    obtain ⟨p,hp,fixp⟩ := split (h+1) le_rfl
    obtain ⟨P,e⟩ := asRows p
    have np : N * P = N := by
      apply Matrix.ext_iff_vecMul.mpr
      intro x
      rw [← vecMul_vecMul,e,fixp _ (low.1 x)]
    have dec : Lowers (P * N) W h := by
      constructor
      · intro x
        rw [← vecMul_vecMul,e]
        exact low.2 h (Nat.lt_succ_self _) _ (hp x)
      · intro i hi x hx
        rw [← vecMul_vecMul,e,fixp _ (mono (Nat.succ_le_succ hi.le) hx)]
        exact low.2 i (Nat.lt_succ_of_lt hi) x hx
    have a := ih (fun i hi => split i (Nat.le_succ_of_le hi)) _ dec
    have z : N * (1 - P) = 0 := by rw [mul_sub,mul_one,np,sub_self]
    have b : SE (1 - lin ((1 - P) * N)) := by
      apply linSwap
      rw [z]
      exact linNilZero
    have u : P * N * ((1 - P) * N) = 0 := by
      rw [mul_assoc,← mul_assoc N,z,zero_mul,mul_zero]
    have t := linFactor _ _ u a b
    rw [sub_mul,one_mul,show P * N + (N - P * N) = N by abel] at t
    exact t

private def slice (R : Type) [Ring R] (g : J → ℕ) (n : ℕ) : Submodule R (J → R) where
  carrier := {x | ∀ j, n < g j → x j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy j hj
    rw [Pi.add_apply,hx j hj,hy j hj,add_zero]
  smul_mem' := by
    intro a x hx j hj
    rw [Pi.smul_apply,hx j hj,smul_zero]

private lemma sliceMono (g : J → ℕ) : Monotone (slice R g) :=
  fun _ _ h _ hx j hj => hx j (lt_of_le_of_lt h hj)

private lemma sliceZero (g : J → ℕ) (pos : ∀ j, 0 < g j) : slice R g 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  exact funext fun j => hx j (pos j)

private lemma sliceTop (g : J → ℕ) (h : ℕ) (bound : ∀ j, g j ≤ h)
    (x : J → R) : x ∈ slice R g h :=
  fun j hj => False.elim (not_lt_of_ge (bound j) hj)

private noncomputable def put (R : Type) [Ring R] (g : J → ℕ) (i : ℕ) :
    ({j // g j ≤ i} → R) →ₗ[R] J → R where
  toFun x j := if h : g j ≤ i then x ⟨j,h⟩ else 0
  map_add' x y := by
    funext j
    by_cases h : g j ≤ i <;> simp [h]
  map_smul' a x := by
    funext j
    by_cases h : g j ≤ i <;> simp [h]

private def cut (R : Type) [Ring R] (g : J → ℕ) (i : ℕ) :
    (J → R) →ₗ[R] {j // g j ≤ i} → R where
  toFun x j := x j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma cutPut (g : J → ℕ) (i : ℕ) (x : {j // g j ≤ i} → R) :
    cut R g i (put R g i x) = x := by
  funext j
  simp [cut,put,j.property]

private lemma putCut (g : J → ℕ) (i : ℕ) (x : J → R) (hx : x ∈ slice R g i) :
    put R g i (cut R g i x) = x := by
  funext j
  rcases le_or_gt (g j) i with h | h
  · simp [put,cut,h]
  · simp [put,not_le.mpr h,hx j h]

private lemma putSlice (g : J → ℕ) (i : ℕ) (x : {j // g j ≤ i} → R) :
    put R g i x ∈ slice R g i := by
  intro j hj
  simp [put,not_le.mpr hj]

private lemma splitSlice (g : J → ℕ) (i : ℕ) : Splits (slice R g i) :=
  ⟨(put R g i).comp (cut R g i),fun _ => putSlice _ _ _,putCut g i⟩

private def Covers (B : Matrix J I R) (g : J → ℕ) (W : ℕ → Submodule R (I → R))
    (h : ℕ) : Prop :=
  ∀ i ≤ h, ∀ x, x ∈ W i ↔ ∃ y ∈ slice R g i, y ᵥ* B = x

private lemma depthSlice {B : Matrix J I R} {g : J → ℕ} {W : ℕ → Submodule R (I → R)}
    {h d i : ℕ} (cov : Covers B g W h) (le : i ≤ h) (step : Depth R (d+1) (W i)) :
    Depth R d (slice R g i ⊓ LinearMap.ker B.vecMulLinear) := by
  let f := B.vecMulLinear.comp (put R g i)
  have surj : LinearMap.range f = W i := by
    ext x
    rw [cov i le x]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,putSlice g i y,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨cut R g i y,by simp [f,putCut g i y hy]⟩
  have t : Depth R d (LinearMap.ker f) := step _ f surj
  have eq : (LinearMap.ker f).map (put R g i) = slice R g i ⊓ LinearMap.ker B.vecMulLinear := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨putSlice g i y,LinearMap.mem_ker.mp hy⟩
    · rintro ⟨hx,hb⟩
      refine ⟨cut R g i x,?_,putCut g i x hx⟩
      change B.vecMulLinear (put R g i (cut R g i x)) = 0
      rw [putCut g i x hx]
      exact hb
  rw [← eq]
  exact depth_map d _ (cut R g i) (cutPut g i) _ t

private lemma sliceImage (g : J → ℕ) (i : ℕ) (B : Matrix J I R)
    (W : Submodule R (I → R)) (rows : ∀ j, g j ≤ i → B j ∈ W)
    (x : J → R) (hx : x ∈ slice R g i) : x ᵥ* B ∈ W := by
  rw [vecMul_eq_sum]
  apply Submodule.sum_mem
  intro j _
  rcases le_or_gt (g j) i with h | h
  · exact W.smul_mem _ (rows j h)
  · rw [hx j h,zero_smul]
    exact W.zero_mem

private lemma basisSlice (R : Type) [Ring R] (g : J → ℕ) (i : ℕ) (j : J)
    (le : g j ≤ i) : Pi.single j (1 : R) ∈ slice R g i := by
  intro k hk
  have ne : k ≠ j := by rintro rfl; exact (not_lt_of_ge le) hk
  exact Pi.single_eq_of_ne ne _

private lemma freeCover [IsNoetherianRing R] (W : ℕ → Submodule R (I → R))
    (mono : Monotone W) (zero : W 0 = ⊥) (h : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (B : Matrix J I R) (g : J → ℕ),
      (∀ j, 0 < g j) ∧ (∀ j, g j ≤ h) ∧ Covers B g W h := by
  classical
  have fg (i : Fin h) := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (W (i.val+1)))
  choose n v hn using fg
  let J := Σ i : Fin h, Fin (n i)
  let g : J → ℕ := fun j => j.1.val+1
  let B : Matrix J I R := Matrix.of fun j => v j.1 j.2
  refine ⟨J,inferInstance,inferInstance,B,g,fun j => Nat.succ_pos _,fun j => j.1.isLt,?_⟩
  intro i le x
  constructor
  · intro hx
    change x ∈ (slice R g i).map B.vecMulLinear
    cases i with
    | zero =>
      rw [zero,Submodule.mem_bot] at hx
      rw [hx]
      exact Submodule.zero_mem _
    | succ i =>
      let k : Fin h := ⟨i,le⟩
      have t : W (i+1) ≤ (slice R g (i+1)).map B.vecMulLinear := by
        change W (k.val+1) ≤ _
        rw [← hn k]
        apply Submodule.span_le.mpr
        rintro _ ⟨l,rfl⟩
        refine ⟨_,basisSlice R g (i+1) ⟨k,l⟩ le_rfl,?_⟩
        rw [vecMulLinear_apply,single_one_vecMul]
        rfl
      exact t hx
  · rintro ⟨y,hy,rfl⟩
    refine sliceImage g i B _ ?_ y hy
    intro j hj
    apply mono hj
    change v j.1 j.2 ∈ W (j.1.val+1)
    rw [← hn j.1]
    exact Submodule.subset_span ⟨_,rfl⟩

private lemma liftedAction (W : ℕ → Submodule R (I → R)) (h : ℕ)
    (N : Matrix I I R) (low : Lowers N W h) (B : Matrix J I R) (g : J → ℕ)
    (pos : ∀ j, 0 < g j) (bound : ∀ j, g j ≤ h) (cov : Covers B g W h) :
    ∃ (A : Matrix I J R) (L : Matrix J J R),
      A * B = N ∧ L * B = B * N ∧ Lowers L (slice R g) h := by
  have fact (i : I) : ∃ y, y ᵥ* B = N i := by
    have t := low.1 (Pi.single i 1)
    rw [single_one_vecMul] at t
    obtain ⟨y,_,e⟩ := (cov h le_rfl (N i)).mp t
    exact ⟨y,e⟩
  choose a ha using fact
  have fib (j : J) : ∃ y ∈ slice R g (g j - 1), y ᵥ* B = B j ᵥ* N := by
    have bj : B j ∈ W (g j) := by
      apply (cov _ (bound j) _).mpr
      exact ⟨_,basisSlice R g _ j le_rfl,single_one_vecMul _ _⟩
    have p := pos j
    have q := bound j
    apply (cov (g j - 1) (by omega) _).mp
    apply low.2 _ (by omega)
    rwa [Nat.sub_add_cancel p]
  choose l hl el using fib
  let A : Matrix I J R := Matrix.of a
  let L : Matrix J J R := Matrix.of l
  refine ⟨A,L,?_,?_,fun x => sliceTop g h bound _,?_⟩
  · exact Matrix.ext fun i j => congrFun (ha i) j
  · exact Matrix.ext fun i j => congrFun (el i) j
  · intro i _ x hx
    refine sliceImage g (i+1) L (slice R g i) ?_ x hx
    intro j hj
    exact sliceMono g (show g j - 1 ≤ i by omega) (hl j)

private lemma errorLowers (h : ℕ) (A : Matrix I J R) (B : Matrix J I R)
    (g : J → ℕ) (bound : ∀ j, g j ≤ h) (L : Matrix J J R)
    (eq : L * B = B * (A * B)) (low : Lowers L (slice R g) h) :
    Lowers (L - B * A) (fun i => slice R g i ⊓ LinearMap.ker B.vecMulLinear) h := by
  have ker (x : J → R) : x ᵥ* (L - B * A) ∈ LinearMap.ker B.vecMulLinear := by
    rw [LinearMap.mem_ker,vecMulLinear_apply,vecMul_vecMul,Matrix.sub_mul,eq,
      Matrix.mul_assoc B A B,sub_self,vecMul_zero]
  refine ⟨fun x => ⟨sliceTop g h bound _,ker x⟩,?_⟩
  intro i hi x hx
  refine ⟨?_,ker x⟩
  have z : x ᵥ* B = 0 := hx.2
  rw [vecMul_sub,← vecMul_vecMul,z,zero_vecMul,sub_zero]
  exact low.2 _ hi x hx.1

private lemma filteredStable [IsNoetherianRing R] (d : ℕ) :
    ∀ (I : Type) [Fintype I] [DecidableEq I] (W : ℕ → Submodule R (I → R)),
      Monotone W → W 0 = ⊥ → ∀ h : ℕ, (∀ i ≤ h, Depth R d (W i)) →
        ∀ N : Matrix I I R, Lowers N W h → SE (1 - lin N) := by
  induction d with
  | zero =>
    intro I _ _ W mono zero h s N low
    exact splitLowers W mono zero h s N low
  | succ d ih =>
    intro I _ _ W mono zero h s N low
    obtain ⟨J,ft,dec,B,g,pos,bound,cov⟩ := freeCover W mono zero h
    obtain ⟨A,L,eq,t,l⟩ := liftedAction W h N low B g pos bound cov
    subst N
    have small := splitLowers (slice R g) (sliceMono g) (sliceZero g pos) h
      (fun i _ => splitSlice g i) L l
    let K := fun i => slice R g i ⊓ LinearMap.ker B.vecMulLinear
    have km : Monotone K := fun _ _ a => inf_le_inf_right _ (sliceMono g a)
    have k0 : K 0 = ⊥ := by simp [K,sliceZero g pos]
    have kd : ∀ i ≤ h, Depth R d (K i) := fun i hi => depthSlice cov hi (s _ hi)
    exact linLift A B L t small
      (ih J K km k0 h kd _ (errorLowers h A B g bound L t l))

private lemma stableNil (D : Type) [DivisionRing D] (k : ℕ)
    (A : Matrix I I (CentralPolynomial D k)) (a : IsNilpotent A) : SE (1 - lin A) := by
  letI := towerNoetherian D k
  obtain ⟨n,z⟩ := a
  let W := fun i : ℕ => LinearMap.ker (A ^ i).vecMulLinear
  have step (i : ℕ) : W i ≤ W (i+1) := by
    intro x hx
    change x ᵥ* (A ^ i) = 0 at hx
    change x ᵥ* (A ^ (i+1)) = 0
    rw [pow_succ,← vecMul_vecMul,hx,zero_vecMul]
  have zero : W 0 = ⊥ := by
    ext x
    simp [W]
  apply filteredStable k I W (monotone_nat_of_le_succ step) zero n
    (fun i _ => depth_tower D k _ _) A
  constructor
  · intro x
    change (x ᵥ* A) ᵥ* (A ^ n) = 0
    rw [z,vecMul_zero]
  · intro i _ x hx
    change x ᵥ* (A ^ (i+1)) = 0 at hx
    change x ᵥ* A ᵥ* (A ^ i) = 0
    rw [vecMul_vecMul,← pow_succ']
    exact hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb976d29054ec2049e1394a8af95c381b0a34e/reductions/mo-258124.R1.H2.R1.lean#L227-L438 (via LTS Wiki)
variable {D : Type} [DivisionRing D]

private lemma dropTerm {p q : Polynomial D} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : q.natDegree ≤ p.natDegree) :
    ∃ c, (p + c * q).degree < p.degree := by
  let a := p.leadingCoeff * q.leadingCoeff⁻¹
  let c := C a * X ^ (p.natDegree - q.natDegree)
  have ha : a ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hq))
  have hc : c ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ X_ne_zero)
  refine ⟨-c,?_⟩
  rw [neg_mul, ← sub_eq_add_neg]
  refine degree_sub_lt_left ?_ hp ?_
  · rw [degree_eq_natDegree hp, degree_eq_natDegree (mul_ne_zero hc hq),
      natDegree_mul hc hq]
    unfold c
    rw [natDegree_C_mul_X_pow _ _ ha, Nat.sub_add_cancel h]
  · rw [leadingCoeff_mul]
    unfold c
    rw [leadingCoeff_C_mul_X_pow]
    simp [a, mul_assoc, leadingCoeff_ne_zero.mpr hq]

open scoped Classical

private noncomputable def cost (p : Polynomial D) : ℕ :=
  if p = 0 then 0 else p.natDegree + 1

private lemma cost_lt {p q : Polynomial D} (h : p.degree < q.degree) :
    cost p < cost q := by
  have hq : q ≠ 0 := by rintro rfl; simp at h
  by_cases hp : p = 0
  · simp [cost,hp,hq]
  rw [degree_eq_natDegree hp,degree_eq_natDegree hq] at h
  simp [cost,hp,hq,show p.natDegree < q.natDegree by exact_mod_cast h]

private lemma colOp (M : Matrix I I R) (i j k : I) (c : R) :
    ((1 + Matrix.single i j c) * M) i k = M i k + c * M j k := by
  rw [add_mul, one_mul, Matrix.add_apply, single_mul_apply_same]

private lemma colOff (M : Matrix I I R) {x i : I} (h : x ≠ i) (j k : I) (c : R) :
    ((1 + Matrix.single i j c) * M) x k = M x k := by
  rw [add_mul, one_mul, Matrix.add_apply, single_mul_apply_of_ne _ _ _ _ _ h, add_zero]

private lemma column (M : Matrix I I (Polynomial D)) (k r : I)
    (nz : ∃ i, M i k ≠ 0) :
    ∃ P : Matrix I I (Polynomial D), E P ∧ (P * M) r k ≠ 0 ∧ ∀ i, i ≠ r → (P * M) i k = 0 := by
  classical
  let w := fun P : Matrix I I (Polynomial D) => ∑ i, cost ((P * M) i k)
  have ex : ∃ n, ∃ P, E P ∧ w P = n := ⟨_,1,eid,rfl⟩
  obtain ⟨P,a,t⟩ := Nat.find_spec ex
  let B := P * M
  have unique : ∀ i j, B i k ≠ 0 → B j k ≠ 0 →
      (B j k).natDegree ≤ (B i k).natDegree → i = j := by
    intro i j hi hj le
    by_contra ne
    obtain ⟨c,lt⟩ := dropTerm hi hj le
    let T := 1 + Matrix.single i j c
    have small : w (T * P) < w P := by
      unfold w
      rw [mul_assoc]
      change ∑ x, cost ((T * B) x k) < ∑ x, cost (B x k)
      have dec : cost ((T * B) i k) < cost (B i k) := by
        rw [show (T * B) i k = _ from colOp B i j k c]
        exact cost_lt lt
      refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,dec⟩
      intro x _
      by_cases h : x = i
      · subst x; exact dec.le
      · exact le_of_eq (congrArg cost (colOff B h j k c))
    rw [t] at small
    exact (Nat.find_min ex small) ⟨_,emul (shear ne c) a,rfl⟩
  have existsB : ∃ i, B i k ≠ 0 := by
    by_contra! z
    obtain ⟨Q,_,_,v⟩ := einv a
    obtain ⟨i,h⟩ := nz
    apply h
    have e : Q * B = M := by rw [show B = P * M from rfl, ← mul_assoc,v,one_mul]
    rw [← e,Matrix.mul_apply]
    simp [z]
  obtain ⟨i,hi⟩ := existsB
  have off : ∀ j, j ≠ i → B j k = 0 := by
    intro j n
    by_contra hj
    rcases le_total (B i k).natDegree (B j k).natDegree with l|l
    · exact n (unique j i hj hi l)
    · exact n (unique i j hi hj l).symm
  by_cases h : r = i
  · subst r; exact ⟨P,a,hi,off⟩
  let U := 1 + Matrix.single r i (1 : Polynomial D)
  let V := 1 + Matrix.single i r (-1 : Polynomial D)
  have u : (U * B) r k = B i k := by
    unfold U
    rw [colOp,off r h,zero_add,one_mul]
  refine ⟨V * (U * P),emul (shear (Ne.symm h) _) (emul (shear h _) a),?_⟩
  rw [mul_assoc,mul_assoc U]
  change (V * (U * B)) r k ≠ 0 ∧ ∀ j, j ≠ r → (V * (U * B)) j k = 0
  constructor
  · unfold V
    rw [colOff _ h,u]
    exact hi
  intro j n
  by_cases e : j = i
  · subst j
    unfold V
    rw [colOp,u,show (U * B) i k = B i k from colOff B (Ne.symm h) i k 1]
    simp
  · unfold V U
    rw [colOff _ e,colOff _ n,off j e]

private lemma direct {a b : R} [NoZeroDivisors R] [Nontrivial R] (h : a * b = 1) :
    b * a = 1 := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show a * (b * a - 1) = 0 by
    rw [mul_sub,← mul_assoc,h,one_mul,mul_one,sub_self])).resolve_left ha

private lemma splitUnit [NoZeroDivisors R] [Nontrivial R]
    (a : Matrix (Fin 1) (Fin 1) R) (b : Matrix (Fin 1) J R) (d : Matrix J J R)
    (h : IsUnit (fromBlocks a b 0 d)) :
    ∃ u : Rˣ, a = diagonal (fun _ => (u : R)) ∧ IsUnit d := by
  obtain ⟨U,e⟩ := h
  let V : Matrix (Fin 1 ⊕ J) (Fin 1 ⊕ J) R := ↑U⁻¹
  have l : V * U.val = 1 := U.inv_val
  have r : U.val * V = 1 := U.val_inv
  have hV : V = fromBlocks V.toBlocks₁₁ V.toBlocks₁₂ V.toBlocks₂₁ V.toBlocks₂₂ :=
    (fromBlocks_toBlocks V).symm
  rw [e,hV,fromBlocks_multiply,← fromBlocks_one] at l r
  simp only [fromBlocks_inj,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add] at l r
  have t := congrArg (fun A : Matrix (Fin 1) (Fin 1) R => A 0 0) l.1
  simp [Matrix.mul_apply] at t
  have z : V.toBlocks₂₁ = 0 := by
    apply Matrix.ext
    intro i j
    fin_cases j
    have s := congrArg (fun A : Matrix J (Fin 1) R => A i 0) l.2.2.1
    simp [Matrix.mul_apply] at s
    exact s.resolve_right (by intro f; rw [f,mul_zero] at t; exact zero_ne_one t)
  refine ⟨⟨a 0 0,V.toBlocks₁₁ 0 0,direct t,t⟩,?_,?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i; fin_cases j
    simp
  · have v := l.2.2.2
    rw [z,Matrix.zero_mul,zero_add] at v
    exact ⟨⟨d,V.toBlocks₂₂,r.2.2.2,v⟩,rfl⟩

private lemma geTri [NoZeroDivisors R] [Nontrivial R]
    (a : Matrix (Fin 1) (Fin 1) R) (b : Matrix (Fin 1) J R) (d : Matrix J J R)
    (h : IsUnit (fromBlocks a b 0 d)) (ih : IsUnit d → GE d) :
    GE (fromBlocks a b 0 d) := by
  obtain ⟨u,rfl,v⟩ := splitUnit a b d h
  obtain ⟨f,B,g,t⟩ := ih v
  let A : Matrix (Fin 1) (Fin 1) R := diagonal (fun _ => (u : R))
  let A' : Matrix (Fin 1) (Fin 1) R := diagonal (fun _ => (↑u⁻¹ : R))
  have cancel : A * A' = 1 := by
    unfold A A'
    rw [diagonal_mul_diagonal]
    simp
  have base : GE (fromBlocks A 0 0 d) := by
    refine ⟨Sum.elim (fun _ => u) f,_,eblock (Fin 1) g,?_⟩
    have e : diagonal (fun i => (Sum.elim (fun _ : Fin 1 => u) f i : Rˣ).val) =
        fromBlocks A 0 0 (diagonal (fun i => (f i : R))) := by
      unfold A
      rw [fromBlocks_diagonal]
      congr 1
      funext i
      cases i <;> rfl
    rw [e,fromBlocks_multiply]
    simp [t]
  have s := geright base (upper (A' * b))
  rw [fromBlocks_multiply,← Matrix.mul_assoc A A',cancel] at s
  simpa using s

private lemma geStep {n : ℕ}
    (ih : ∀ A : Matrix (Fin n) (Fin n) (Polynomial D), IsUnit A → GE A)
    (M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) (Polynomial D)) (h : IsUnit M) :
    GE M := by
  let r : Fin 1 ⊕ Fin n := inl 0
  have nz : ∃ i, M i r ≠ 0 := by
    by_contra! z
    obtain ⟨U,e⟩ := h
    have t := U.inv_val
    rw [e] at t
    have s := congrArg (fun A : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) (Polynomial D) => A r r) t
    simp [Matrix.mul_apply,z] at s
  obtain ⟨P,p,_,off⟩ := column M r r nz
  let N := P * M
  have z : N.toBlocks₂₁ = 0 := by
    apply Matrix.ext
    intro i j
    fin_cases j
    exact off (inr i) (by simp [r])
  have u : IsUnit N := (eunit p).mul h
  have g : GE N := by
    rw [← fromBlocks_toBlocks N,z] at u ⊢
    exact geTri _ _ _ u (ih _)
  obtain ⟨Q,q,_,v⟩ := einv p
  have s := geleft q g
  unfold N at s
  rwa [← mul_assoc,v,one_mul] at s

private lemma univariate (n : ℕ) (A : Matrix (Fin n) (Fin n) (Polynomial D))
    (h : IsUnit A) : GE A := by
  induction n with
  | zero =>
    exact ⟨fun _ => 1,1,eid,Matrix.ext fun i => Fin.elim0 i⟩
  | succ n ih =>
    let e : Fin (n+1) ≃ Fin 1 ⊕ Fin n := Fintype.equivOfCardEq (by simp <;> omega)
    have t := gerename e.symm (geStep ih _ (h.map (reindexRingEquiv _ e)))
    rwa [← symm_reindexRingEquiv,RingEquiv.symm_apply_apply] at t

-- The coefficients of a polynomial right inverse are consecutive powers.
private def Based (M : Matrix I I (Polynomial R)) : Prop :=
  ∀ i j, constantCoeff (M i j) = (1 : Matrix I I R) i j

private lemma basedEq {M : Matrix I I (Polynomial R)} :
    Based M ↔ constantCoeff.mapMatrix M = (1 : Matrix I I R) :=
  ⟨fun h => Matrix.ext h, fun h i j => congrArg (fun B : Matrix I I R => B i j) h⟩

private lemma linearForm (M : Matrix I I (Polynomial R)) (h : Based M)
    (small : ∀ i j, (M i j).natDegree ≤ 1) : ∃ A : Matrix I I R, M = 1 - lin A := by
  refine ⟨Matrix.of fun i j => -((M i j).coeff 1),?_⟩
  apply Matrix.ext
  intro i j
  have t : C ((M i j).coeff 0) = (1 : Matrix I I (Polynomial R)) i j := by
    change C (constantCoeff (M i j)) = _
    rw [h i j,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  have s : (M i j).divX.natDegree = 0 := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    exact Nat.sub_eq_zero_of_le (small i j)
  have e := divX_mul_X_add (M i j)
  rw [eq_C_of_natDegree_eq_zero s,coeff_divX,t] at e
  rw [Matrix.sub_apply]
  change M i j = _ - C (-((M i j).coeff 1)) * X
  rw [map_neg,neg_mul,sub_neg_eq_add,add_comm]
  exact e.symm

private lemma degreeBound (M : Matrix I I (Polynomial R)) :
    ∃ d : ℕ, ∀ i j, (M i j).natDegree ≤ d := by
  let f := fun i => Finset.univ.sup fun j => (M i j).natDegree
  exact ⟨Finset.univ.sup f,fun i j =>
    le_trans (Finset.le_sup (f := fun j => (M i j).natDegree) (Finset.mem_univ j))
      (Finset.le_sup (f := f) (Finset.mem_univ i))⟩

private lemma inverseNil (A : Matrix I I R) (h : IsUnit (1 - lin A)) : IsNilpotent A := by
  obtain ⟨U,e⟩ := h
  let B := (↑U⁻¹ : Matrix I I (Polynomial R))
  have t : (1 - lin A) * B = 1 := by rw [← e]; exact U.val_inv
  rw [sub_mul,one_mul] at t
  have recB : B = 1 + lin A * B := sub_eq_iff_eq_add.mp t
  have co : ∀ n : ℕ, ∀ i j, (B i j).coeff n = (A ^ n) i j := by
    intro n
    induction n with
    | zero =>
      intro i j
      rw [recB,Matrix.add_apply,coeff_add,Matrix.mul_apply,finsetSum_coeff,pow_zero]
      have o : ((1 : Matrix I I (Polynomial R)) i j).coeff 0 =
          (1 : Matrix I I R) i j := by
        rw [Matrix.one_apply,Matrix.one_apply]
        split <;> simp
      rw [o]
      simp [lin,mul_assoc,coeff_C_mul,coeff_X_mul_zero]
    | succ n ih =>
      intro i j
      rw [recB,Matrix.add_apply,coeff_add,Matrix.mul_apply,finsetSum_coeff,pow_succ',
        Matrix.mul_apply]
      have o : ((1 : Matrix I I (Polynomial R)) i j).coeff (n+1) = 0 := by
        rw [Matrix.one_apply]
        split <;> simp [Polynomial.coeff_one]
      rw [o,zero_add]
      apply Finset.sum_congr rfl
      intro k _
      change (C (A i k) * X * B k j).coeff (n+1) = _
      rw [mul_assoc,coeff_C_mul,coeff_X_mul,ih]
  obtain ⟨d,b⟩ := degreeBound B
  refine ⟨d+1,Matrix.ext fun i j => ?_⟩
  rw [← co]
  exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (b i j))

-- Identity blocks may be removed one coordinate at a time.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb976d29054ec2049e1394a8af95c381b0a34e/reductions/mo-258124.R1.H2.R1.lean#L659-L944 (via LTS Wiki)
private lemma padUnit (J : Type) [Fintype J] [DecidableEq J] {A : Matrix I I R}
    (h : IsUnit A) : IsUnit (pad J A) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨⟨pad J (u : Matrix I I R),pad J (↑u⁻¹ : Matrix I I R),by simp [pad,fromBlocks_multiply],
    by simp [pad,fromBlocks_multiply]⟩,rfl⟩

-- Higman linearization. The new row is linear and has weight zero.
private noncomputable def wt (p : Polynomial R) : ℕ :=
  if 2 ≤ p.natDegree then 3 ^ p.natDegree else 0

private noncomputable def weight (M : Matrix I I (Polynomial R)) : ℕ :=
  ∑ i, ∑ j, wt (M i j)

private lemma wtBound {p : Polynomial R} {d : ℕ} (h : p.natDegree ≤ d) :
    wt p ≤ 3 ^ d := by
  unfold wt
  split
  · exact Nat.pow_le_pow_right (by decide) h
  · exact Nat.zero_le _

private noncomputable def headTerm (p : Polynomial R) :=
  C p.leadingCoeff * X ^ (p.natDegree - 1)

private lemma termDrop (p : Polynomial R) (h : 2 ≤ p.natDegree) :
    wt (p - headTerm p * X) + wt (-headTerm p) < wt p := by
  have e : p - headTerm p * X = p.eraseLead := by
    unfold headTerm
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p.natDegree),
      C_mul_X_pow_eq_monomial,self_sub_monomial_natDegree_leadingCoeff]
  have a := wtBound p.eraseLead_natDegree_le
  have b : wt (-headTerm p) ≤ 3 ^ (p.natDegree - 1) := by
    apply wtBound
    rw [natDegree_neg]
    exact natDegree_C_mul_X_pow_le _ _
  rw [e,show wt p = 3 ^ p.natDegree from if_pos h]
  have t : 3 ^ p.natDegree = 3 ^ (p.natDegree - 1) * (3 : ℕ) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p.natDegree)]
  rw [t]
  have pos : 0 < 3 ^ (p.natDegree - 1) := by positivity
  omega

private lemma rowDrop (f : I → Polynomial R) (j : I) (h : 2 ≤ (f j).natDegree) :
    (∑ y, wt (f y - (if j = y then headTerm (f j) * X else 0))) +
      wt (-headTerm (f j)) < ∑ y, wt (f y) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ (fun y => wt (f y)) (Finset.mem_univ j)]
  have e : (∑ y ∈ Finset.univ.erase j,
      wt (f y - (if j = y then headTerm (f j) * X else 0))) =
      ∑ y ∈ Finset.univ.erase j, wt (f y) := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [if_neg (Finset.mem_erase.mp hy).1.symm,sub_zero]
  rw [e,if_pos rfl,add_assoc]
  exact Nat.add_lt_add_left (termDrop _ h) _

private noncomputable def hig (M : Matrix I I (Polynomial R))
    (U : Matrix I (Fin 1) (Polynomial R)) (V : Matrix (Fin 1) I (Polynomial R)) :=
  fromBlocks (M - U * V) (-U) V (1 : Matrix (Fin 1) (Fin 1) (Polynomial R))

private lemma higDrop [Nontrivial R] (M : Matrix I I (Polynomial R)) (i j : I)
    (h : 2 ≤ (M i j).natDegree) :
    weight (hig M (Matrix.single i 0 (headTerm (M i j))) (Matrix.single 0 j X)) <
      weight M := by
  let a := headTerm (M i j)
  have z : wt (0 : Polynomial R) = 0 := by simp [wt]
  have o : wt (1 : Polynomial R) = 0 := by simp [wt]
  have x : wt (X : Polynomial R) = 0 := by
    simp [wt]
  unfold weight hig
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,single_mul_single_same,Fin.sum_univ_one,
    Matrix.one_apply_eq,o,Matrix.neg_apply,Matrix.sub_apply]
  have v : (∑ y, wt (Matrix.single (0 : Fin 1) j (X : Polynomial R) 0 y)) = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    by_cases e : j = y <;> simp [Matrix.single,e,z,x]
  rw [v,add_zero,add_zero]
  have dec : (∑ y, wt (M i y - Matrix.single i j (a * X) i y)) +
      wt (-Matrix.single i (0 : Fin 1) a i 0) < ∑ y, wt (M i y) := by
    simpa [Matrix.single,a] using rowDrop (M i) j h
  refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,dec⟩
  intro y _
  by_cases e : i = y
  · subst y; exact dec.le
  · simp [Matrix.single,e,z]

private lemma higBased (M : Matrix I I (Polynomial R)) (b : Based M) (i j : I)
    (h : 2 ≤ (M i j).natDegree) :
    Based (hig M (Matrix.single i 0 (headTerm (M i j))) (Matrix.single 0 j X)) := by
  have z : constantCoeff (X : Polynomial R) = 0 := coeff_X_zero
  have t : constantCoeff (headTerm (M i j)) = 0 := by
    unfold headTerm
    rw [map_mul,map_pow,z,zero_pow (by omega : (M i j).natDegree - 1 ≠ 0),mul_zero]
  intro x y
  unfold hig
  rw [single_mul_single_same]
  unfold Based at b
  cases x <;> cases y <;>
    simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,Matrix.sub_apply,Matrix.neg_apply,map_sub,map_neg,b] <;>
    simp only [Matrix.single,Matrix.of_apply,apply_ite constantCoeff,map_mul,map_zero,
      map_one,t,z,Matrix.one_apply] <;> simp

private lemma higEq (M : Matrix I I (Polynomial R))
    (U : Matrix I (Fin 1) (Polynomial R)) (V : Matrix (Fin 1) I (Polynomial R)) :
    ∃ P Q, E P ∧ E Q ∧ hig M U V = P * pad (Fin 1) M * Q := by
  refine ⟨_,_,upper (-U),lower V,?_⟩
  simp [hig,pad,fromBlocks_multiply,Matrix.neg_mul,sub_eq_add_neg]

private lemma towerNontrivial (D : Type) [DivisionRing D] (k : ℕ) :
    Nontrivial (CentralPolynomial D k) := by
  induction k with
  | zero => exact inferInstanceAs (Nontrivial D)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Nontrivial (Polynomial (CentralPolynomial D k)))

private lemma liftGE (M : Matrix I I (Polynomial R)) (u : IsUnit M)
    (base : GE (constantCoeff.mapMatrix M))
    (gen : ∀ N : Matrix I I (Polynomial R), IsUnit N → Based N → E N) : GE M := by
  let f : Polynomial R →+* R := constantCoeff
  let c : R →+* Polynomial R := C
  let B := (u.map f.mapMatrix).unit
  let L := c.mapMatrix (B : Matrix I I R)
  let K := c.mapMatrix (↑B⁻¹ : Matrix I I R)
  have cancel : L * K = 1 := by
    unfold L K
    rw [← map_mul,Units.mul_inv,map_one]
  have sectionEq : f.mapMatrix K = (↑B⁻¹ : Matrix I I R) := by
    apply Matrix.ext
    intro i j
    exact coeff_C_zero
  have b : Based (K * M) := by
    apply basedEq.mpr
    change f.mapMatrix (K * M) = 1
    rw [map_mul,sectionEq]
    exact B.inv_val
  have v : IsUnit K := (B⁻¹).isUnit.map c.mapMatrix
  have t : GE (L * (K * M)) := geright (gemap c base) (gen _ (v.mul u) b)
  rwa [← mul_assoc,cancel,one_mul] at t

end Helpers

section Unrestricted
variable {R S I J : Type} [Ring R] [Ring S] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

private lemma seUndo {P Q M : Matrix I I R} (p : E P) (q : E Q)
    (a : SE (P * M * Q)) : SE M := by
  obtain ⟨B,b,_,v⟩ := einv p
  obtain ⟨C',c,u,_⟩ := einv q
  have t := seMul (stableOfE b) (seMul a (stableOfE c))
  rwa [mul_assoc (P * M),u,mul_one,← mul_assoc,v,one_mul] at t

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb976d29054ec2049e1394a8af95c381b0a34e/reductions/mo-258124.R1.H2.R1.lean#L876-L901 (via LTS Wiki)
private lemma basedStable (D : Type) [DivisionRing D] (k n : ℕ) :
    ∀ (J : Type) [Fintype J] [DecidableEq J],
      ∀ M : Matrix J J (Polynomial (CentralPolynomial D k)),
        weight M = n → IsUnit M → Based M → SE M := by
  letI := towerNontrivial D k
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J _ _ M eq u b
    by_cases small : ∀ i j, (M i j).natDegree ≤ 1
    · obtain ⟨A,t⟩ := linearForm M b small
      rw [t] at u ⊢
      exact stableNil D k A (inverseNil A u)
    push Not at small
    obtain ⟨i,j,d⟩ := small
    let U := Matrix.single i (0 : Fin 1) (headTerm (M i j))
    let V := Matrix.single (0 : Fin 1) j (X : Polynomial (CentralPolynomial D k))
    obtain ⟨P,Q,p,q,t⟩ := higEq M U V
    have v : IsUnit (hig M U V) := by
      rw [t]
      exact ((eunit p).mul (padUnit _ u)).mul (eunit q)
    have lt : weight (hig M U V) < n := by
      rw [← eq]
      exact higDrop M i j d
    have a := ih _ lt (J ⊕ Fin 1) _ rfl v (higBased M b i j d)
    rw [t] at a
    exact seDrop (seUndo p q a)

private lemma padMap (f : R →+* S) (J : Type) [Fintype J] [DecidableEq J]
    (M : Matrix I I R) :
    f.mapMatrix (pad J M) = pad J (f.mapMatrix M) := by
  apply Matrix.ext
  intro i j
  change f ((pad J M) i j) = _
  cases i <;> cases j <;> simp [pad,Matrix.one_apply,apply_ite f]

private lemma seMap (f : R →+* S) {M : Matrix I I R} (s : SE M) :
    SE (f.mapMatrix M) := by
  obtain ⟨n,a⟩ := s
  refine ⟨n,?_⟩
  rw [← padMap]
  exact emap f a

private def SGE (M : Matrix I I R) : Prop :=
  ∃ (d : I → Rˣ) (B : Matrix I I R), SE B ∧ M = diagonal (fun i => (d i : R)) * B

private lemma sgeMap (f : R →+* S) {A : Matrix I I R} (a : SGE A) :
    SGE (f.mapMatrix A) := by
  obtain ⟨d,M,h,rfl⟩ := a
  refine ⟨fun i => Units.map f.toMonoidHom (d i),_,seMap f h,?_⟩
  rw [map_mul]
  congr 1
  apply Matrix.ext
  intro i j
  change f (diagonal (fun i => (d i : R)) i j) = diagonal (fun i => f (d i)) i j
  simp [diagonal_apply, apply_ite f]

private lemma divisionGE (D : Type) [DivisionRing D] (m : ℕ)
    (M : Matrix (Fin m) (Fin m) D) (u : IsUnit M) : GE M := by
  let f : D →+* Polynomial D := Polynomial.C
  have t := univariate (D := D) m _ (u.map f.mapMatrix)
  have v := gemap (constantCoeff : Polynomial D →+* D) t
  have eq : (constantCoeff : Polynomial D →+* D).mapMatrix (f.mapMatrix M) = M :=
    Matrix.ext fun i j => coeff_C_zero
  exact (congrArg (fun P : Matrix (Fin m) (Fin m) D => GE P) eq).mp v

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb976d29054ec2049e1394a8af95c381b0a34e/reductions/mo-258124.R1.H2.R1.lean#L902-L925 (via LTS Wiki)
private lemma splitConstant (M : Matrix I I (Polynomial R)) (u : IsUnit M) :
    ∃ N : Matrix I I (Polynomial R), IsUnit N ∧ Based N ∧
      M = C.mapMatrix (constantCoeff.mapMatrix M) * N := by
  let f : Polynomial R →+* R := constantCoeff
  let c : R →+* Polynomial R := C
  let B := (u.map f.mapMatrix).unit
  let L := c.mapMatrix (B : Matrix I I R)
  let K := c.mapMatrix (↑B⁻¹ : Matrix I I R)
  have cancel : L * K = 1 := by
    unfold L K
    rw [← map_mul,Units.mul_inv,map_one]
  have sectionEq : f.mapMatrix K = (↑B⁻¹ : Matrix I I R) := by
    apply Matrix.ext
    intro i j
    exact coeff_C_zero
  have b : Based (K * M) := by
    apply basedEq.mpr
    change f.mapMatrix (K * M) = 1
    rw [map_mul,sectionEq]
    exact B.inv_val
  have v : IsUnit K := (B⁻¹).isUnit.map c.mapMatrix
  refine ⟨_,v.mul u,b,?_⟩
  change M = L * (K * M)
  rw [← mul_assoc,cancel,one_mul]

private lemma stableTower (D : Type) [DivisionRing D] (n m : ℕ) :
    ∀ M : Matrix (Fin m) (Fin m) (CentralPolynomial D n), IsUnit M → SGE M := by
  induction n with
  | zero =>
    intro M u
    obtain ⟨d,B,b,e⟩ := divisionGE D m M u
    exact ⟨d,B,stableOfE b,e⟩
  | succ k ih =>
    intro M u
    change Matrix (Fin m) (Fin m) (Polynomial (CentralPolynomial D k)) at M
    obtain ⟨N,v,b,t⟩ := splitConstant M u
    have a := basedStable D k (weight N) (Fin m) N rfl v b
    have s := ih _ (u.map constantCoeff.mapMatrix)
    obtain ⟨d,B,e,z⟩ := sgeMap (C : CentralPolynomial D k →+* Polynomial _) s
    refine ⟨d,_,seMul e a,?_⟩
    exact t.trans ((congrArg (fun T => T * N) z).trans (mul_assoc ..))

end Unrestricted

-- The two parabolic subgroups used for stability, with the first and last
-- coordinates separated. The block sizes in the following identities are arbitrary.
-- See Bak and Stepanov, Dimension theory and nonstable K-theory for net groups, §5.
section Stability
variable {R I J K : Type} [Ring R] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

private def flag (A : Matrix K K R) (v : Matrix I K R) : Matrix (K ⊕ I) (K ⊕ I) R :=
  fromBlocks A 0 v 1

private def jump (u : Matrix K I R) : Matrix (K ⊕ I) (K ⊕ I) R :=
  fromBlocks 1 u 0 1

private def bridge (J : Type) [DecidableEq J] (t : Matrix I I R) :
    Matrix ((I ⊕ J) ⊕ I) ((I ⊕ J) ⊕ I) R :=
  jump (fromRows t 0)

private def AtLeft (P : Matrix ((I ⊕ J) ⊕ I) ((I ⊕ J) ⊕ I) R) : Prop :=
  ∃ (A : Matrix (J ⊕ I) (J ⊕ I) R) (x : Matrix (J ⊕ I) I R),
    E A ∧ reindexRingEquiv R (Equiv.sumAssoc I J I) P = fromBlocks 1 0 x A

private def Chain (M : Matrix ((I ⊕ J) ⊕ I) ((I ⊕ J) ⊕ I) R) : Prop :=
  ∃ P t B v, AtLeft P ∧ E B ∧ M = P * (bridge J t * flag B v)

private lemma flag_mul (A B : Matrix K K R) (v w : Matrix I K R) :
    flag A v * flag B w = flag (A * B) (v * B + w) := by
  simp [flag,fromBlocks_multiply]

private lemma jump_add (v w : Matrix K I R) : jump v * jump w = jump (v + w) := by
  simp [jump,fromBlocks_multiply,add_comm]

private lemma jump_zero : jump (0 : Matrix K I R) = 1 := fromBlocks_one

private lemma flag_one : flag 1 (0 : Matrix I K R) = 1 := fromBlocks_one

private lemma bridge_zero : bridge J (0 : Matrix I I R) = 1 := by
  simp [bridge,jump_zero]

private lemma alOne : AtLeft (1 : Matrix ((I ⊕ J) ⊕ I) ((I ⊕ J) ⊕ I) R) :=
  ⟨1,0,eid,by rw [map_one,fromBlocks_one]⟩

private lemma alMul {P Q : Matrix ((I ⊕ J) ⊕ I) ((I ⊕ J) ⊕ I) R}
    (a : AtLeft P) (b : AtLeft Q) : AtLeft (P * Q) := by
  obtain ⟨A,x,h,u⟩ := a
  obtain ⟨B,y,g,v⟩ := b
  refine ⟨_,x + A * y,emul h g,?_⟩
  rw [map_mul,u,v,fromBlocks_multiply]
  simp

private lemma alMiddle (u : Matrix J I R) :
    AtLeft (jump (fromRows (0 : Matrix I I R) u)) := by
  refine ⟨_,0,upper u,?_⟩
  apply Matrix.ext
  rintro (i|i|i) (j|j|j) <;>
    simp [coe_reindexRingEquiv,Matrix.reindex_apply,jump,Matrix.one_apply]

private lemma alBottom (v : Matrix I J R) :
    AtLeft (flag 1 (fromCols (0 : Matrix I I R) v)) := by
  refine ⟨_,0,lower v,?_⟩
  apply Matrix.ext
  rintro (i|i|i) (j|j|j) <;>
    simp [coe_reindexRingEquiv,Matrix.reindex_apply,flag,Matrix.one_apply]

private lemma alColumn (u : Matrix J I R) :
    AtLeft (flag (fromBlocks 1 0 u 1) (0 : Matrix I (I ⊕ J) R)) := by
  refine ⟨1,fromRows u 0,eid,?_⟩
  apply Matrix.ext
  rintro (i|i|i) (j|j|j) <;>
    simp [coe_reindexRingEquiv,Matrix.reindex_apply,flag,Matrix.one_apply]

private lemma chLeft {P M : Matrix ((I ⊕ J) ⊕ I) ((I ⊕ J) ⊕ I) R}
    (a : AtLeft P) (b : Chain M) : Chain (P * M) := by
  obtain ⟨Q,t,B,v,h,g,rfl⟩ := b
  exact ⟨_,t,B,v,alMul a h,g,(mul_assoc ..).symm⟩

private lemma chBasic {B : Matrix (I ⊕ J) (I ⊕ J) R} (h : E B)
    (t : Matrix I I R) (v : Matrix I (I ⊕ J) R) :
    Chain (bridge J t * flag B v) :=
  ⟨_,t,B,v,alOne,h,(one_mul _).symm⟩

private lemma chOne : Chain (1 : Matrix ((I ⊕ J) ⊕ I) ((I ⊕ J) ⊕ I) R) := by
  simpa [bridge_zero,flag_one] using
    chBasic (J := J) eid (0 : Matrix I I R) 0

private lemma chRight {M : Matrix ((I ⊕ J) ⊕ I) ((I ⊕ J) ⊕ I) R} (a : Chain M)
    {A : Matrix (I ⊕ J) (I ⊕ J) R} (b : E A) (w : Matrix I (I ⊕ J) R) :
    Chain (M * flag A w) := by
  obtain ⟨P,t,B,v,h,g,rfl⟩ := a
  refine ⟨P,t,_,v * A + w,h,emul g b,?_⟩
  rw [mul_assoc,mul_assoc,flag_mul]

private lemma chJump {B : Matrix (I ⊕ J) (I ⊕ J) R} (h : E B)
    (u : Matrix (I ⊕ J) I R) (v : Matrix I (I ⊕ J) R) :
    Chain (jump u * flag B v) := by
  have a := chLeft (alMiddle u.toRows₂) (chBasic h u.toRows₁ v)
  unfold bridge at a
  rw [← mul_assoc,jump_add] at a
  have eq : fromRows (0 : Matrix I I R) u.toRows₂ + fromRows u.toRows₁ 0 = u := by
    ext (i|i) j <;> simp
  rwa [eq] at a

private lemma chAdjusted (B : Matrix (I ⊕ J) (I ⊕ J) R) (h : E B)
    (t s : Matrix I I R) (w : Matrix I J R) :
    Chain (bridge J t * flag B (fromCols 0 w) * bridge J s) := by
  let u := fromRows s (0 : Matrix J I R)
  let v := fromCols (0 : Matrix I I R) w
  have z : v * u = 0 := by simp [v,u,fromCols_mul_fromRows]
  have e : E (1 - u * v) := by
    have he : 1 - u * v = fromBlocks 1 (-(s*w)) 0 1 := by
      unfold u v
      rw [fromRows_mul_fromCols]
      ext (i|i) (j|j) <;> simp [Matrix.one_apply]
    rw [he]
    exact upper _
  have swap : flag B v * jump u = jump (B * u) * flag (B * (1 - u * v)) v := by
    simp [flag,jump,fromBlocks_multiply,z,Matrix.mul_sub,Matrix.mul_assoc]
  change Chain (bridge J t * flag B v * jump u)
  rw [mul_assoc,swap,← mul_assoc]
  unfold bridge
  rw [jump_add]
  exact chJump (emul h e) _ _

private lemma chShift (B : Matrix (I ⊕ J) (I ⊕ J) R)
    (t : Matrix I I R) (v : Matrix I (I ⊕ J) R) (b : Matrix I J R) :
    bridge J t * flag B v =
    flag 1 (fromCols (0 : Matrix I I R) (-b)) *
      (bridge J t * flag (fromBlocks 1 (-(t*b)) 0 1 * B) (fromCols (0 : Matrix I I R) b * B + v)) := by
  let L : Matrix (I ⊕ J) (I ⊕ J) R := fromBlocks 1 (-(t*b)) 0 1
  have eq : flag 1 (fromCols (0 : Matrix I I R) (-b)) *
      (bridge J t * flag L (fromCols 0 b)) = bridge J t := by
    unfold bridge jump flag L
    rw [fromBlocks_multiply,fromRows_mul_fromCols,fromBlocks_multiply]
    have sum : (fromBlocks (1 : Matrix I I R) (-(t*b)) (0 : Matrix J I R) 1) +
        fromBlocks (t * (0 : Matrix I I R)) (t*b)
          ((0 : Matrix J I R) * (0 : Matrix I I R)) ((0 : Matrix J I R) * b) = 1 := by
      ext (i|i) (j|j) <;> simp [Matrix.one_apply]
    have neg : fromCols (0 : Matrix I I R) (-b) = -(fromCols 0 b) := by simp
    simp only [Matrix.zero_mul,Matrix.mul_zero] at sum
    simp only [Matrix.one_mul,sum,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,zero_add,fromCols_mul_fromRows]
    rw [neg,neg_add_cancel]
  rw [← flag_mul L B (fromCols (0 : Matrix I I R) b) v,← mul_assoc (bridge J t),← mul_assoc,eq]

private lemma chShorten (B : Matrix (I ⊕ J) (I ⊕ J) R)
    (t : Matrix I I R) (v : Matrix I (I ⊕ J) R) (a : Matrix J I R) :
    bridge J t * flag B v =
    (flag (fromBlocks 1 0 (-a) 1) (0 : Matrix I (I ⊕ J) R) *
      jump (fromRows (0 : Matrix I I R) (a*t))) *
      (bridge J t * flag (fromBlocks 1 0 a 1 * B) v) := by
  let L : Matrix (I ⊕ J) (I ⊕ J) R := fromBlocks 1 0 a 1
  let N : Matrix (I ⊕ J) (I ⊕ J) R := fromBlocks 1 0 (-a) 1
  have eq : flag N (0 : Matrix I (I ⊕ J) R) *
      jump (fromRows (0 : Matrix I I R) (a*t)) *
      (bridge J t * flag L 0) = bridge J t := by
    have sum : fromRows (0 : Matrix I I R) (a*t) + fromRows t 0 =
        fromRows t (a*t) := by ext (i|i) j <;> simp
    unfold bridge
    rw [← mul_assoc, mul_assoc (flag N _),jump_add,sum]
    simp [jump,flag,fromBlocks_multiply,fromBlocks_mul_fromRows,L,N]
  have eq' : flag (fromBlocks 1 0 a 1 * B) v = flag L (0 : Matrix I (I ⊕ J) R) * flag B v := by
    simp [flag_mul,L]
  rw [eq',← mul_assoc (bridge J t),← mul_assoc,eq]

private def Shortens (R I J : Type) [Ring R] [Fintype I] [DecidableEq I] [Fintype J] : Prop :=
  ∀ (a : Matrix I I R) (c : Matrix J I R),
    (∃ (l : Matrix I I R) (z : Matrix I J R), l * a + z * c = 1) →
      ∃ (x : Matrix J I R) (y : Matrix I J R), y * (c + x * a) = 1

private lemma chBridgeCore (sr : Shortens R I J) (t s r : Matrix I I R)
    (v : Matrix I J R) (a : Matrix I I R) (b : Matrix I J R)
    (c : Matrix J I R) (d : Matrix J J R) (h : E (fromBlocks a b c d)) :
    Chain (bridge J t * flag (fromBlocks a b c d) (fromCols r v) * bridge J s) := by
  obtain ⟨W,_,_,g⟩ := einv h
  obtain ⟨x,y,e⟩ := sr a c (by
    rw [← fromBlocks_toBlocks W,fromBlocks_multiply,← fromBlocks_one,fromBlocks_inj] at g
    exact ⟨_,_,g.1⟩)
  let L : Matrix (I ⊕ J) (I ⊕ J) R := fromBlocks 1 0 x 1
  let B := fromBlocks a b c d
  let z := -r * y
  let v' := z * (d + x * b) + v
  have adj : fromCols (0 : Matrix I I R) z * (L * B) + fromCols r v = fromCols 0 v' := by
    have u : z * (x * a + c) = -r := by
      unfold z
      rw [Matrix.mul_assoc,add_comm,e,Matrix.mul_one]
    unfold L B
    rw [fromBlocks_multiply,fromCols_mul_fromBlocks]
    simp only [Matrix.one_mul,Matrix.zero_mul,zero_add,u]
    ext i (j|j) <;> simp [v',add_comm d]
  rw [chShorten _ _ _ x,mul_assoc]
  apply chLeft (alMul (alColumn (-x)) (alMiddle _))
  change Chain (bridge J t * flag (L * B) (fromCols r v) * bridge J s)
  rw [chShift _ _ _ z,mul_assoc,adj]
  exact chLeft (alBottom _) (chAdjusted _ (emul (upper _) (emul (lower x) h)) _ _ _)

private lemma chBridge (sr : Shortens R I J)
    {M : Matrix ((I ⊕ J) ⊕ I) ((I ⊕ J) ⊕ I) R} (h : Chain M) (s : Matrix I I R) :
    Chain (M * bridge J s) := by
  obtain ⟨P,t,B,v,g,a,rfl⟩ := h
  rw [mul_assoc,← fromCols_toCols v,← fromBlocks_toBlocks B]
  apply chLeft g
  exact chBridgeCore sr _ _ _ _ _ _ _ _ (by rw [fromBlocks_toBlocks]; exact a)

private lemma bridgeCorner (x : Matrix J I R) :
    flag (fromBlocks 1 0 x 1) (0 : Matrix I (I ⊕ J) R) * bridge J 1 *
      flag (fromBlocks 1 0 (-x) 1) 0 = jump (fromRows 1 x) := by
  simp [flag,bridge,jump,fromBlocks_multiply,fromBlocks_mul_fromRows]

private lemma chUp (sr : Shortens R I J)
    {M : Matrix ((I ⊕ J) ⊕ I) ((I ⊕ J) ⊕ I) R} (h : Chain M)
    (u : Matrix (I ⊕ J) I R) : Chain (M * jump u) := by
  have g := chRight (chBridge sr (chRight h (lower u.toRows₂) 0) 1) (lower (-u.toRows₂)) 0
  rw [mul_assoc,mul_assoc,← mul_assoc (flag _ _),bridgeCorner] at g
  have e := chBridge sr g (u.toRows₁ - 1)
  unfold bridge at e
  rw [mul_assoc,jump_add] at e
  have t : fromRows 1 u.toRows₂ + fromRows (u.toRows₁ - 1) 0 = u := by
    ext (i|i) j <;> simp
  rwa [t] at e

private lemma chShear (sr : Shortens R (Fin 1) J)
    {M : Matrix ((Fin 1 ⊕ J) ⊕ Fin 1) ((Fin 1 ⊕ J) ⊕ Fin 1) R} (h : Chain M)
    {i j : (Fin 1 ⊕ J) ⊕ Fin 1} (ne : i ≠ j) (r : R) :
    Chain (M * (1 + Matrix.single i j r)) := by
  rcases i with i|i <;> rcases j with j|j
  · have eq : (1 + Matrix.single (inl i) (inl j) r) =
        flag (1 + Matrix.single i j r) (0 : Matrix (Fin 1) (Fin 1 ⊕ J) R) := by
      ext (x|x) (y|y) <;> simp [flag,Matrix.one_apply,Matrix.single]
    rw [eq]
    exact chRight h (shear (by simpa using ne) r) 0
  · have eq : (1 + Matrix.single (inl i) (inr j) r) = jump (Matrix.single i j r) := by
      ext (x|x) (y|y) <;> simp [jump,Matrix.one_apply,Matrix.single]
    rw [eq]
    exact chUp sr h _
  · have eq : (1 + Matrix.single (inr i) (inl j) r) = flag 1 (Matrix.single i j r) := by
      ext (x|x) (y|y) <;> simp [flag,Matrix.one_apply,Matrix.single]
    rw [eq]
    exact chRight h eid _
  · exact False.elim (ne (congrArg inr (Subsingleton.elim i j)))

private lemma chOfE (sr : Shortens R (Fin 1) J)
    {M : Matrix ((Fin 1 ⊕ J) ⊕ Fin 1) ((Fin 1 ⊕ J) ⊕ Fin 1) R} (h : E M) :
    Chain M := by
  have all := eind (P := fun A => ∀ B, Chain B → Chain (B * A)) h
    (by intro B b; rwa [mul_one]) (by
      intro i j r ne A ih B b
      rw [← mul_assoc]
      exact ih _ (chShear sr b ne r))
  simpa using all 1 chOne

private lemma turnFlag (a : Matrix I I R) (b : Matrix I J R) (c : Matrix J I R)
    (d : Matrix J J R) (v : Matrix I I R) (w : Matrix I J R) :
    reindexRingEquiv R (Equiv.sumAssoc I J I)
        (flag (fromBlocks a b c d) (fromCols v w)) =
      fromBlocks a (fromCols b 0) (fromRows c v) (fromBlocks d 0 w 1) := by
  apply Matrix.ext
  rintro (i|i|i) (j|j|j) <;> rfl

private lemma turnBridge (t : Matrix I I R) :
    reindexRingEquiv R (Equiv.sumAssoc I J I) (bridge J t) =
      fromBlocks 1 (fromCols (0 : Matrix I J R) t) 0 1 := by
  apply Matrix.ext
  rintro (i|i|i) (j|j|j) <;>
    simp [coe_reindexRingEquiv,Matrix.reindex_apply,bridge,jump,Matrix.one_apply]

private lemma chStrip {P : Matrix ((I ⊕ J) ⊕ I) ((I ⊕ J) ⊕ I) R}
    (p : AtLeft P) (t : Matrix I I R) (B : Matrix (I ⊕ J) (I ⊕ J) R)
    (w : Matrix I (I ⊕ J) R) (u : P * bridge J t = flag B w) : E B := by
  obtain ⟨A,x,h,q⟩ := p
  have e := congrArg (reindexRingEquiv R (Equiv.sumAssoc I J I)) u
  rw [map_mul,q,turnBridge,fromBlocks_multiply,← fromBlocks_toBlocks B,
    ← fromCols_toCols w,turnFlag,fromBlocks_inj] at e
  simp only [Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_one,zero_add,
    add_zero,fromCols_ext_iff] at e
  obtain ⟨a,⟨b,rfl⟩,_,z⟩ := e
  simp only [fromCols_zero,Matrix.mul_zero,zero_add] at z
  rw [z] at h
  have g : E (pad I B.toBlocks₂₂) := by
    simpa [pad,fromBlocks_multiply] using emul h (lower (-w.toCols₂))
  have v := erename (Equiv.sumComm J I) g
  rw [flipPad] at v
  have l := emul (lower B.toBlocks₂₁) v
  rw [← fromBlocks_toBlocks B,← a,← b]
  simpa [fromBlocks_multiply] using l

private lemma chCancel (B : Matrix (I ⊕ J) (I ⊕ J) R) (h : Chain (pad I B)) : E B := by
  obtain ⟨P,t,A,v,p,g,e⟩ := h
  obtain ⟨N,_,an,na⟩ := einv g
  have l : P * bridge J t = flag (B * N) (-(v*N)) := by
    have f : flag A v * flag N (-(v*N)) = 1 := by
      rw [flag_mul,an,add_neg_cancel,flag_one]
    have u : pad I B = flag B (0 : Matrix I (I ⊕ J) R) := rfl
    have q := congrArg (fun T => T * flag N (-(v*N))) e
    change pad I B * flag N (-(v*N)) = P * (bridge J t * flag A v) * flag N (-(v*N)) at q
    rw [u,flag_mul,Matrix.zero_mul,zero_add,mul_assoc,mul_assoc,f,mul_one] at q
    exact q.symm
  have h' := emul (chStrip p t _ _ l) g
  rwa [mul_assoc,na,mul_one] at h'

private lemma cancelOne (sr : Shortens R (Fin 1) J)
    (B : Matrix (Fin 1 ⊕ J) (Fin 1 ⊕ J) R) (h : E (pad (Fin 1) B)) : E B :=
  chCancel _ (chOfE sr h)

end Stability

section UnpadRange
variable {R I : Type} [Ring R] [Fintype I] [DecidableEq I]

def InRange (R : Type) [Ring R] (m : ℕ) : Prop :=
  ∀ j : ℕ, m ≤ j + 1 → Shortens R (Fin 1) (Fin j)

private lemma rangeStep {m : ℕ} (sr : InRange R m) (hm : 1 ≤ m)
    (hi : m ≤ Fintype.card I) (A : Matrix I I R) (a : E (pad (Fin 1) A)) : E A := by
  let j := Fintype.card I - 1
  let e : I ≃ Fin 1 ⊕ Fin j := Fintype.equivOfCardEq (by simp [j]; omega)
  have h := erename (Equiv.sumCongr e (Equiv.refl (Fin 1))) a
  rw [padRename] at h
  exact unrename e (cancelOne (sr j (by unfold j; omega)) _ h)

private lemma rangeDrop {m : ℕ} (sr : InRange R m) (hm : 1 ≤ m)
    (hi : m ≤ Fintype.card I) (A : Matrix I I R) (a : SE A) : E A := by
  obtain ⟨n,h⟩ := a
  induction n with
  | zero =>
    let e : I ⊕ Fin 0 ≃ I := Equiv.sumEmpty I (Fin 0)
    have eq : reindexRingEquiv R e (pad (Fin 0) A) = A := by
      apply Matrix.ext
      intro i j
      rfl
    exact eq ▸ erename e h
  | succ n ih =>
    apply ih
    apply rangeStep sr hm (by simpa using hi.trans (Nat.le_add_right _ n))
    apply unrename (Equiv.sumAssoc I (Fin n) (Fin 1))
    rw [padCombine]
    exact epadChange (Fintype.equivOfCardEq (by simp)) h

theorem inRangeGeneration (D : Type) [DivisionRing D] (n m : ℕ) (hm : 1 ≤ m)
    (sr : InRange (CentralPolynomial D n) m)
    (X : (Matrix (Fin m) (Fin m) (CentralPolynomial D n))ˣ) :
    ∃ (d : Fin m → (CentralPolynomial D n)ˣ)
      (L : List (Matrix (Fin m) (Fin m) (CentralPolynomial D n))),
      (∀ T ∈ L, ∃ i j c, i ≠ j ∧ T = 1 + Matrix.single i j c) ∧
      X.val = Matrix.diagonal (fun i => (d i : CentralPolynomial D n)) * L.prod := by
  obtain ⟨d,B,s,t⟩ := stableTower D n m X.val X.isUnit
  obtain ⟨L,g,e⟩ := rangeDrop sr hm (by simp) B s
  exact ⟨d,L,g,by rw [t,e]⟩

end UnpadRange

-- An interval has level zero if trivial. Each successor allows decreasing
-- chains whose successive quotients eventually have the preceding level.
section Interval
variable {L : Type} [Lattice L] {n : ℕ} {A B C P Q : L}

private def Level : ℕ → L → L → Prop
  | 0, A, B => B ≤ A
  | k+1, A, B => ∀ f : ℕ → L, Antitone f → (∀ i, A ≤ f i) → (∀ i, f i ≤ B) →
      ∃ N, ∀ i ≥ N, Level k (f (i+1)) (f i)

private lemma levelSub (h : Level n A B) (a : A ≤ P) (b : Q ≤ B) : Level n P Q := by
  cases n with
  | zero => exact b.trans ((show B ≤ A from h).trans a)
  | succ k =>
    intro f m u v
    exact h f m (fun i => a.trans (u i)) (fun i => (v i).trans b)

private lemma levelZero (h : B ≤ A) : Level n A B := by
  induction n generalizing A B with
  | zero => exact h
  | succ k ih =>
    intro f _ u v
    exact ⟨0, fun i _ => ih ((v i).trans (h.trans (u _)))⟩

private lemma levelUp (h : Level n A B) : Level (n+1) A B := by
  intro f _ u v
  exact ⟨0, fun i _ => levelSub h (u _) (v i)⟩

private lemma levelLift {T : Type} [Lattice T] {U V : T} (h : Level n A B)
    (f : L → T) (g : T → L) (fm : Monotone f) (gm : Monotone g)
    (uv : U ≤ V) (u : A ≤ g U) (v : g V ≤ B) (eq : ∀ x, U ≤ x → x ≤ V → f (g x) = x) :
    Level n U V := by
  induction n generalizing A B U V with
  | zero =>
    have e : g V ≤ g U := v.trans ((show B ≤ A from h).trans u)
    have t := fm e
    rwa [eq V uv le_rfl,eq U le_rfl uv] at t
  | succ n ih =>
    intro p m a b
    obtain ⟨N,t⟩ := h (g ∘ p) (fun i j l => gm (m l))
      (fun i => u.trans (gm (a i))) (fun i => (gm (b i)).trans v)
    exact ⟨N,fun i hi => ih (t i hi) (m (Nat.le_succ i)) le_rfl le_rfl
      (fun x l r => eq x ((a _).trans l) (r.trans (b _)))⟩

variable [IsModularLattice L]

private lemma levelSup (h : Level n A B) (ab : A ≤ B) (D : L) :
    Level n (A ⊔ D) (B ⊔ D) := by
  refine levelLift h (fun x => x ⊔ D) (fun x => x ⊓ B)
    (fun _ _ l => sup_le_sup l le_rfl) (fun _ _ l => inf_le_inf l le_rfl)
    (sup_le_sup ab le_rfl) (le_inf le_sup_left ab) inf_le_right ?_
  intro x l r
  have dx : D ≤ x := le_sup_right.trans l
  change x ⊓ B ⊔ D = x
  rw [sup_comm,inf_comm,← sup_inf_assoc_of_le _ dx,sup_comm D,inf_eq_right.mpr r]

private lemma levelInf (h : Level n A B) (ab : A ≤ B) (D : L) :
    Level n (A ⊓ D) (B ⊓ D) := by
  refine levelLift h (fun x => x ⊓ D) (fun x => x ⊔ A)
    (fun _ _ l => inf_le_inf l le_rfl) (fun _ _ l => sup_le_sup l le_rfl)
    (inf_le_inf ab le_rfl) le_sup_right (sup_le inf_le_left ab) ?_
  intro x l r
  change (x ⊔ A) ⊓ D = x
  rw [sup_inf_assoc_of_le _ (r.trans inf_le_right),sup_eq_left.mpr l]

private lemma levelTrans (ab : A ≤ B) (bc : B ≤ C)
    (h : Level n A B) (g : Level n B C) : Level n A C := by
  induction n generalizing A B C with
  | zero => exact (show C ≤ B from g).trans h
  | succ n ih =>
    intro f m u v
    obtain ⟨N,t⟩ := h (fun i => B ⊓ f i) (fun _ _ l => inf_le_inf le_rfl (m l))
      (fun i => le_inf ab (u i)) (fun _ => inf_le_left)
    obtain ⟨K,w⟩ := g (fun i => f i ⊔ B) (fun _ _ l => sup_le_sup (m l) le_rfl)
      (fun _ => le_sup_right) (fun i => sup_le (v i) bc)
    refine ⟨max N K,?_⟩
    intro i hi
    have le : f (i+1) ≤ f i := m (Nat.le_succ i)
    have t' := levelSup (t i (by omega)) (inf_le_inf le_rfl le) (f (i+1))
    have w' := levelInf (w i (by omega)) (sup_le_sup le le_rfl) (f i)
    rw [sup_eq_right.mpr inf_le_right,sup_comm] at t'
    rw [sup_inf_assoc_of_le _ le,inf_eq_right.mpr (show f i ≤ f i ⊔ B from le_sup_left)] at w'
    exact ih le_sup_left (sup_le le inf_le_right) t' w'

end Interval

section PolyLevel
variable {R : Type} [Ring R] {A B : Ideal (Polynomial R)}

private lemma lcOrdered (h : A ≤ B) (j : ℕ) : A.leadingCoeffNth j ≤ B.leadingCoeffNth j := by
  intro x hx
  obtain ⟨f,e,u,v⟩ := (lcMem A j x).mp hx
  exact (lcMem B j x).mpr ⟨f,h e,u,v⟩

private lemma topOrdered (h : A ≤ B) : A.leadingCoeff ≤ B.leadingCoeff :=
  iSup_mono (lcOrdered h)

private lemma lcDetect (ba : B ≤ A) (h : ∀ j, A.leadingCoeffNth j ≤ B.leadingCoeffNth j) : A ≤ B := by
  intro p hp
  generalize hn : p.natDegree = k
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_cases hp0 : p = 0
    · rw [hp0]; exact B.zero_mem
    have mem := h k ((lcMem A k p.leadingCoeff).mpr ⟨p,hp,hn ▸ degree_le_natDegree,rfl⟩)
    simp only [Ideal.leadingCoeffNth,Ideal.degreeLE,Submodule.mem_map,lcoeff_apply,
      Submodule.mem_inf,mem_degreeLE] at mem
    obtain ⟨q,⟨qdeg,hq⟩,e⟩ := mem
    have qk : q.degree = k := by
      refine le_antisymm qdeg (le_of_not_gt ?_)
      intro l
      rw [coeff_eq_zero_of_degree_lt l] at e
      exact hp0 (Polynomial.leadingCoeff_eq_zero.mp e.symm)
    have lead : q.leadingCoeff = p.leadingCoeff := by
      rwa [Polynomial.leadingCoeff,show q.natDegree = k by
        rw [natDegree,qk,Nat.cast_withBot,WithBot.unbotD_coe]]
    have sub : p - q ∈ B := by
      by_cases e0 : p - q = 0
      · rw [e0]; exact B.zero_mem
      have lt := degree_sub_lt_left (by rw [degree_eq_natDegree hp0,hn,qk]) hp0 lead.symm
      rw [degree_eq_natDegree e0,degree_eq_natDegree hp0,Nat.cast_lt,hn] at lt
      exact ih _ lt (A.sub_mem hp (ba hq)) rfl
    exact (sub_add_cancel p q) ▸ B.add_mem sub hq

private lemma lcCut [inst : IsNoetherianRing R] (I : Ideal (Polynomial R)) :
    ∃ N, I.leadingCoeff ≤ I.leadingCoeffNth N := by
  classical
  let M := inst.wf.min (Set.range I.leadingCoeffNth) ⟨_,⟨0,rfl⟩⟩
  have hm : M ∈ Set.range I.leadingCoeffNth := WellFounded.min_mem _ _ _
  obtain ⟨N,hN⟩ := hm
  refine ⟨N,iSup_le ?_⟩
  intro k
  rcases le_or_gt k N with h | h
  · exact lcMono I h
  by_contra e
  have t : ¬ M < I.leadingCoeffNth k := by
    refine WellFounded.not_lt_min inst.wf _ ?_
    exact ⟨k,rfl⟩
  rw [← hN] at t
  exact t ⟨lcMono I h.le,e⟩

private lemma finiteEventually (P : ℕ → ℕ → Prop) (h : ∀ j, ∃ N, ∀ i ≥ N, P i j) (K : ℕ) :
    ∃ N, ∀ i ≥ N, ∀ j < K, P i j := by
  induction K with
  | zero => exact ⟨0,by intros; omega⟩
  | succ k ih =>
    obtain ⟨N,u⟩ := ih
    obtain ⟨M,v⟩ := h k
    refine ⟨max N M,?_⟩
    intro i hi j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact u i (by omega) j lt
    · exact v i (by omega)

private lemma polyStep [IsNoetherianRing R] {k : ℕ}
    (lo : ∀ j, Level (k+1) (A.leadingCoeffNth j) (B.leadingCoeffNth j))
    (hi : Level k A.leadingCoeff B.leadingCoeff) (f : ℕ → Ideal (Polynomial R))
    (m : Antitone f) (a : ∀ i, A ≤ f i) (b : ∀ i, f i ≤ B) :
    ∃ N, ∀ i ≥ N, ∀ j, Level k ((f (i+1)).leadingCoeffNth j) ((f i).leadingCoeffNth j) := by
    obtain ⟨K,hK⟩ := lcCut A
    obtain ⟨N,e⟩ := finiteEventually (fun i j =>
      Level k ((f (i+1)).leadingCoeffNth j) ((f i).leadingCoeffNth j))
      (fun j => lo j (fun i => (f i).leadingCoeffNth j)
        (fun _ _ l => lcOrdered (m l) j)
        (fun i => lcOrdered (a i) j) (fun i => lcOrdered (b i) j)) K
    refine ⟨N,?_⟩
    intro i l j
    rcases lt_or_ge j K with t|t
    · exact e i l j t
    · exact levelSub hi ((hK.trans (lcMono A t)).trans (lcOrdered (a _) j))
        ((lcOrdered (b i) j).trans (le_iSup _ j))

private lemma polyLevel [IsNoetherianRing R] {k : ℕ}
    (lo : ∀ j, Level (k+1) (A.leadingCoeffNth j) (B.leadingCoeffNth j))
    (hi : Level k A.leadingCoeff B.leadingCoeff) : Level (k+1) A B := by
  induction k generalizing A B with
  | zero =>
    intro f m a b
    obtain ⟨N,e⟩ := polyStep lo hi f m a b
    exact ⟨N,fun i l => lcDetect (m (Nat.le_succ i)) (e i l)⟩
  | succ k ih =>
    intro f m a b
    obtain ⟨N,e⟩ := polyStep lo hi f m a b
    obtain ⟨M,w⟩ := hi (fun i => (f i).leadingCoeff)
      (fun _ _ l => topOrdered (m l))
      (fun i => topOrdered (a i)) (fun i => topOrdered (b i))
    exact ⟨max N M,fun i l => ih (e i (by omega)) (w i (by omega))⟩

private lemma towerLevel (D : Type) [DivisionRing D] (n : ℕ) :
    Level (n+1) (⊥ : Ideal (CentralPolynomial D n)) ⊤ := by
  induction n with
  | zero =>
    change Level 1 (⊥ : Ideal D) ⊤
    intro f m _ _
    by_cases z : ∃ i, f i = ⊥
    · obtain ⟨i,e⟩ := z
      exact ⟨i,fun j l => (m l).trans (e.le.trans bot_le)⟩
    · have all (i) : f i = ⊤ := by
        rcases eq_bot_or_eq_top (f i) with e|e
        · exact False.elim (z ⟨i,e⟩)
        · exact e
      exact ⟨0,fun i _ => (all i).le.trans (all (i+1)).ge⟩
  | succ n ih =>
    letI := towerNoetherian D n
    change Level (n+1+1) (⊥ : Ideal (Polynomial (CentralPolynomial D n))) ⊤
    exact polyLevel (fun _ => levelUp (levelSub ih bot_le le_top)) (levelSub ih bot_le le_top)

end PolyLevel

section Saturation
variable {R : Type} [Ring R] {n : ℕ} {A B D : Ideal R}

private def pre (A : Ideal R) (b : R) : Ideal R :=
  Submodule.comap (LinearMap.mulRight R b) A

private def push (A : Ideal R) (b : R) (J : Ideal R) : Ideal R :=
  A ⊔ Submodule.map (LinearMap.mulRight R b) J

private lemma pushMem (b x : R) : x ∈ push A b B ↔
    ∃ a ∈ A, ∃ t ∈ B, a + t * b = x := by
  constructor
  · intro h
    obtain ⟨a,u,y,⟨t,v,rfl⟩,w⟩ := Submodule.mem_sup.mp h
    exact ⟨a,u,t,v,w⟩
  · rintro ⟨a,u,t,v,rfl⟩
    exact Submodule.mem_sup.mpr ⟨a,u,t*b,⟨t,v,rfl⟩,rfl⟩

private lemma preMem (b x : R) : x ∈ pre A b ↔ x * b ∈ A := Iff.rfl

private lemma pushLe {b : R} : push A b B ≤ D ↔ A ≤ D ∧ B ≤ pre D b :=
  sup_le_iff.trans (and_congr_right' Submodule.map_le_iff_le_comap)

private lemma pushBase (A B : Ideal R) (b : R) : A ≤ push A b B := le_sup_left

private lemma pushMul (b : R) {t : R} (h : t ∈ B) : t * b ∈ push A b B :=
  (pushMem b _).mpr ⟨0,A.zero_mem,t,h,zero_add _⟩

private lemma pushGen (A : Ideal R) (b : R) : b ∈ push A b ⊤ := by
  simpa only [one_mul] using pushMul (A := A) b (show (1:R) ∈ (⊤ : Ideal R) from trivial)

private lemma preMono (b : R) (h : A ≤ B) : pre A b ≤ pre B b :=
  fun _ ht => h ht

private lemma pushMono (A : Ideal R) (b : R) (h : B ≤ D) : push A b B ≤ push A b D :=
  sup_le_sup le_rfl (Submodule.map_mono h)

private lemma prePush (b : R) (h : pre A b ≤ B) : pre (push A b B) b = B := by
  refine le_antisymm ?_ (pushLe.mp le_rfl).2
  intro x hx
  obtain ⟨a,u,t,v,w⟩ := (pushMem b (x*b)).mp hx
  have m : x - t ∈ pre A b := by
    rw [preMem,sub_mul,← w,add_sub_cancel_right]
    exact u
  exact (sub_add_cancel x t) ▸ B.add_mem (h m) v

private lemma pushPre (b : R) (u : A ≤ B) (v : B ≤ push A b ⊤) :
    push A b (pre B b) = B := by
  refine le_antisymm (pushLe.mpr ⟨u,le_rfl⟩) ?_
  intro x hx
  obtain ⟨a,w,t,_,rfl⟩ := (pushMem b x).mp (v hx)
  refine (pushMem b _).mpr ⟨a,w,t,?_,rfl⟩
  rw [preMem]
  exact (add_sub_cancel_left a (t*b)) ▸ B.sub_mem hx (u w)

private lemma levelPre (b : R) (ab : A ≤ B) (h : Level n A B) :
    Level n (pre A b) (pre B b) := by
  refine levelLift h (fun I => pre I b) (push A b)
    (fun _ _ => preMono b) (fun _ _ => pushMono A b)
    (preMono b ab) (pushBase ..) (pushLe.mpr ⟨ab,le_rfl⟩) ?_
  exact fun _ u _ => prePush b u

private lemma levelPush (b : R) (A : Ideal R) (h : Level n B D) (bd : B ≤ D) (k : pre A b ≤ B) :
    Level n (push A b B) (push A b D) := by
  refine levelLift h (push A b) (fun I => pre I b)
    (fun _ _ => pushMono A b) (fun _ _ => preMono b) (pushMono A b bd)
    (pushLe.mp le_rfl).2 ?_ ?_
  · exact (prePush b (k.trans bd)).le
  · intro X u v
    exact pushPre b ((pushBase ..).trans u) (v.trans (pushMono A b le_top))

variable [inst : IsNoetherianRing R]

private lemma idealMax (P : Ideal R → Prop) (w : ∃ A, P A) :
    ∃ A, P A ∧ ∀ B, P B → A ≤ B → B ≤ A := by
  let S := {A | P A}
  let X := inst.wf.min S w
  refine ⟨X,WellFounded.min_mem _ _ _,?_⟩
  intro B b h
  by_contra e
  have t : ¬ X < B := WellFounded.not_lt_min inst.wf S (show B ∈ S from b)
  exact t ⟨h,e⟩

private lemma satExists (n : ℕ) (A : Ideal R) :
    ∃ B, A ≤ B ∧ Level n A B ∧ ∀ D, A ≤ D → Level n A D → D ≤ B := by
  obtain ⟨B,⟨u,v⟩,m⟩ := idealMax (fun B => A ≤ B ∧ Level n A B)
    ⟨A,le_rfl,levelZero le_rfl⟩
  refine ⟨B,u,v,?_⟩
  intro D l h
  have t := levelSup h l B
  rw [sup_eq_right.mpr u] at t
  exact le_sup_left.trans (m (D ⊔ B) ⟨l.trans le_sup_left,
    levelTrans u le_sup_right v t⟩ le_sup_right)

private noncomputable def sat (n : ℕ) (A : Ideal R) : Ideal R :=
  (satExists n A).choose

private lemma leSat (n : ℕ) (A : Ideal R) : A ≤ sat n A :=
  (satExists n A).choose_spec.1

private lemma satSmall (n : ℕ) (A : Ideal R) : Level n A (sat n A) :=
  (satExists n A).choose_spec.2.1

private lemma intoSat (l : A ≤ B) (h : Level n A B) : B ≤ sat n A :=
  (satExists n A).choose_spec.2.2 B l h

private lemma satMono (n : ℕ) (l : A ≤ B) : sat n A ≤ sat n B := by
  have e := levelSup (satSmall n A) (leSat n A) B
  rw [sup_eq_right.mpr l] at e
  exact le_sup_left.trans (intoSat le_sup_right e)

private lemma satSat (n : ℕ) (A : Ideal R) : sat n (sat n A) = sat n A :=
  le_antisymm (intoSat ((leSat ..).trans (leSat ..))
    (levelTrans (leSat ..) (leSat ..) (satSmall ..) (satSmall ..))) (leSat ..)

private lemma satEq (n : ℕ) (h : A ≤ sat n B) : sat n A ≤ sat n B :=
  (satMono n h).trans (satSat ..).le

private lemma satInf (n : ℕ) (A B : Ideal R) : sat n (A ⊓ B) = sat n A ⊓ sat n B := by
  refine le_antisymm (le_inf (satMono n inf_le_left) (satMono n inf_le_right)) ?_
  have u := levelInf (satSmall n A) (leSat ..) B
  have v := levelInf (satSmall n B) (leSat ..) (sat n A)
  rw [inf_comm B,inf_comm (sat n B)] at v
  exact intoSat (inf_le_inf (leSat ..) (leSat ..))
    (levelTrans (inf_le_inf (leSat ..) le_rfl) (inf_le_inf le_rfl (leSat ..)) u v)

private lemma satPre (n : ℕ) (A : Ideal R) (b : R) : sat n (pre A b) = pre (sat n A) b := by
  refine le_antisymm ?_ (intoSat (preMono b (leSat ..))
    (levelPre b (leSat ..) (satSmall ..)))
  have e := levelPush b A (satSmall n (pre A b)) (leSat ..) le_rfl
  rw [pushPre b le_rfl (pushBase ..)] at e
  exact (pushLe.mp (intoSat (pushBase ..) e)).2

private lemma satMin (n : ℕ) (A : Ideal R) (size : Level (n+1) A ⊤)
    (P : Ideal R → Prop) (w : ∃ X, P X) (base : ∀ X, P X → A ≤ X)
    (cl : ∀ X, P X → sat n X = X) :
    ∃ X, P X ∧ ∀ Y, P Y → Y ≤ X → X ≤ Y := by
  classical
  by_contra! h
  have drop (X : {X // P X}) : ∃ Y : {X // P X}, Y.val < X.val := by
    obtain ⟨Y,p,u,v⟩ := h X X.property
    exact ⟨⟨Y,p⟩,u,v⟩
  choose g hg using drop
  obtain ⟨X,p⟩ := w
  let t (i : ℕ) := g^[i] (⟨X,p⟩ : {X // P X})
  have step (i : ℕ) : (t (i+1)).val < (t i).val := by
    unfold t
    rw [Function.iterate_succ_apply']
    exact hg _
  obtain ⟨N,v⟩ := size (fun i => (t i).val)
    (antitone_nat_of_succ_le (fun i => (step i).le))
    (fun i => base _ (t i).property) (fun _ => le_top)
  have e := intoSat (step N).le (v N le_rfl)
  rw [cl _ (t (N+1)).property] at e
  exact (step N).not_ge e

end Saturation

section Center
variable {D R : Type} [DivisionRing D] [Ring R]

private def CentralSpan (f : D →+* R) : Prop :=
  ∀ x : R, ∃ (I : Type) (_ : Fintype I) (a : I → D) (z : I → R),
    (∀ i r, Commute (z i) r) ∧ ∑ i, f (a i) * z i = x

private lemma polyCentralSpan {f : D →+* R} (h : CentralSpan f) :
    CentralSpan ((C : R →+* Polynomial R).comp f) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨I,i,a,z,u,hp⟩ := hp
    obtain ⟨J,j,b,w,v,hq⟩ := hq
    refine ⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim z w,?_,?_⟩
    · rintro (k|k)
      · exact u k
      · exact v k
    · rw [Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) hp hq
  | monomial n x =>
    obtain ⟨I,i,a,z,u,rfl⟩ := h x
    refine ⟨I,i,a,fun k => C (z k) * X ^ n,?_,?_⟩
    · intro k r
      apply Commute.mul_left _ (commute_X_pow r n)
      show C (z k) * r = r * C (z k)
      ext j
      rw [coeff_C_mul,coeff_mul_C]
      exact u _ _
    · simp only [← C_mul_X_pow_eq_monomial,map_sum,map_mul,Finset.sum_mul,
        RingHom.comp_apply,mul_assoc]

private lemma towerSpans (D : Type) [DivisionRing D] (k : ℕ) :
    ∃ f : D →+* CentralPolynomial D k, CentralSpan f := by
  induction k with
  | zero =>
    refine ⟨RingHom.id D,?_⟩
    change CentralSpan (RingHom.id D)
    intro x
    exact ⟨Fin 1,inferInstance,fun _ => x,fun _ => 1,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨f,h⟩ := ih
    exact ⟨_,polyCentralSpan h⟩

private def ByCenter (R : Type) [Ring R] : Prop :=
  ∀ T W : Ideal R, (∀ t ∈ T, ∀ r, t*r ∈ T) →
    (∀ t ∈ T, (∀ r, Commute t r) → t ∈ W) → T ≤ W

private lemma centerOfScalars {f : D →+* R} (h : CentralSpan f) (x : R)
    (c : ∀ d, Commute x (f d)) : ∀ r, Commute x r := by
  intro r
  obtain ⟨I,i,a,z,u,rfl⟩ := h r
  show x * _ = _ * x
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => ((c (a k)).mul_right (u k x).symm).eq)

-- Eliminate a coefficient from a shortest expression by taking a commutator.
private lemma spanCenter {f : D →+* R} (h : CentralSpan f) : ByCenter R := by
  classical
  intro T W tr cw x hx
  obtain ⟨I,i,a,z,u,rfl⟩ := h x
  suffices e : ∀ s : Finset I, ∀ b : I → D, (∑ k ∈ s, f (b k) * z k) ∈ T →
      (∑ k ∈ s, f (b k) * z k) ∈ W from e _ a hx
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let M := fun b : I → D => ∑ k ∈ s, f (b k) * z k
    have sm (b : I → D) (j : I) (hj : j ∈ s) (e : b j = 0) (t : M b ∈ T) :
        M b ∈ W := by
      have eq : M b = ∑ k ∈ s.erase j, f (b k) * z k := by
        unfold M
        rw [← Finset.add_sum_erase s _ hj,e,map_zero,zero_mul,zero_add]
      rw [eq] at t ⊢
      exact ih _ (Finset.erase_ssubset hj) _ t
    have smul (c : D) (b : I → D) : M (fun j => c * b j) = f c * M b := by
      simp [M,Finset.mul_sum,mul_assoc]
    have sub (b d : I → D) : M (fun j => b j - d j) = M b - M d := by
      simp [M,sub_mul,Finset.sum_sub_distrib]
    intro b hb
    change M b ∈ T at hb
    change M b ∈ W
    by_contra bad
    have free (d : I → D) (ht : M d ∈ T) (hw : M d ∈ W) (j : I) (hj : j ∈ s) :
        d j = 0 := by
      by_contra n
      let c := b j * (d j)⁻¹
      have eq : M (fun k => b k - c * d k) = M b - f c * M d := by
        rw [sub b (fun k => c * d k),smul]
      have inW := sm (fun k => b k - c * d k) j hj
        (by simp [c,mul_assoc,n]) (by rw [eq]; exact T.sub_mem hb (T.mul_mem_left _ ht))
      rw [eq] at inW
      exact bad ((sub_add_cancel (M b) (f c * M d)) ▸ W.add_mem inW (W.mul_mem_left _ hw))
    obtain ⟨j,hj⟩ : s.Nonempty := by
      by_contra e
      simp [M,Finset.not_nonempty_iff_eq_empty.mp e] at bad
    have nz : b j ≠ 0 := fun e => bad (sm b j hj e hb)
    let v := fun k => (b j)⁻¹ * b k
    have vj : v j = 1 := inv_mul_cancel₀ nz
    have hv : M v ∈ T := by
      unfold v
      rw [smul]
      exact T.mul_mem_left _ hb
    have comm (c : D) : Commute (M v) (f c) := by
      let d := fun k => v k * c - c * v k
      have e : M d = M v * f c - f c * M v := by
        unfold d
        rw [sub (fun k => v k * c) (fun k => c * v k),smul]
        congr 1
        unfold M
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_mul,mul_assoc,mul_assoc,(u k (f c)).eq]
      have t : M d ∈ T := by
        rw [e]
        exact T.sub_mem (tr _ hv _) (T.mul_mem_left _ hv)
      have w := sm d j hj (by simp [d,vj]) t
      have zero : M d = 0 := Finset.sum_eq_zero (fun k hk => by rw [free d t w k hk,map_zero,zero_mul])
      exact sub_eq_zero.mp (e.symm.trans zero)
    have w := W.mul_mem_left (f (b j)) (cw _ hv (centerOfScalars h _ comm))
    have eq : f (b j) * M v = M b := by
      rw [← smul]
      have be : (fun k => b j * v k) = b := by
        funext k
        unfold v
        rw [← mul_assoc,mul_inv_cancel₀ nz,one_mul]
      rw [be]
    exact bad (eq ▸ w)

private lemma towerCenter (D : Type) [DivisionRing D] (n : ℕ) :
    ByCenter (CentralPolynomial D n) := by
  obtain ⟨f,h⟩ := towerSpans D n
  exact spanCenter h
end Center

section Bass
variable {R : Type} [Ring R] [IsNoetherianRing R] {n : ℕ} {A B L H J U T : Ideal R}

private def Full (n : ℕ) (X : Ideal R) : Prop := sat n X = ⊤

private lemma satTop (n : ℕ) : sat n (⊤ : Ideal R) = ⊤ := top_unique (leSat _ _)

private lemma fullLe (h : Full n A) (l : A ≤ B) : Full n B :=
  top_unique (h.ge.trans (satMono n l))

private lemma fullEq (h : Full n A) (l : A ≤ sat n B) : Full n B :=
  top_unique (h.ge.trans (satEq n l))

private lemma fullAll (h : Full n A) (l : A ≤ B) (cl : sat n B = B) : B = ⊤ :=
  top_unique ((fullLe h l).ge.trans cl.le)

private lemma pushTopLe (a : R) (u : A ≤ B) (v : a ∈ B) : push A a ⊤ ≤ B :=
  pushLe.mpr ⟨u,fun x _ => B.mul_mem_left x v⟩

private lemma pushSat (H : Ideal R) (a : R) (h : pre H a ≤ A) :
    pre (sat n (push H a A)) a = sat n A := by
  rw [← satPre,prePush a h]

private lemma noDescent (size : Level (n+1) H ⊤) (a : R) (k : pre H a ≤ T)
    (large : T ≤ sat n (push H a T)) : Full n (push H a ⊤) := by
  let F := fun X => sat n (push H a X)
  let P := fun X => T ≤ X ∧ H ≤ X ∧ sat n X = X ∧ F X < X
  by_contra h
  have top : P ⊤ := ⟨le_top,le_top,satTop _,lt_top_iff_ne_top.mpr h⟩
  obtain ⟨X,⟨t,b,c,d⟩,m⟩ := satMin n H size P ⟨⊤,top⟩ (fun _ w => w.2.1) (fun _ w => w.2.2.1)
  have s : T ≤ F X := large.trans (satMono _ (pushMono _ _ t))
  have l : F (F X) < F X := by
    refine ⟨satMono _ (pushMono _ _ d.le),?_⟩
    intro u
    have z := preMono a u
    unfold F at z
    rw [pushSat H a (k.trans t),c,pushSat H a (k.trans s),satSat] at z
    exact d.not_ge z
  exact d.not_ge (m (F X) ⟨s,(pushBase ..).trans (leSat ..),satSat ..,l⟩ d.le)

private def Peak (n : ℕ) (A L : Ideal R) : Prop :=
  A ≤ L ∧ sat n L = L ∧ L ≠ ⊤ ∧ ∀ X, sat n X = X → X ≠ ⊤ → L ≤ X → X ≤ L

private lemma peakOf (a : A ≤ B) (h : ¬ Full n B) : ∃ L, Peak n A L ∧ B ≤ L := by
  obtain ⟨L,⟨u,v,w⟩,m⟩ := idealMax
    (fun X => B ≤ X ∧ sat n X = X ∧ X ≠ ⊤) ⟨_,leSat n B,satSat ..,h⟩
  exact ⟨L,⟨a.trans u,v,w,fun X c p l => m X ⟨u.trans l,c,p⟩ l⟩,u⟩

private lemma peakFull (p : Peak n A L) (l : L ≤ B) (e : ¬ B ≤ L) : Full n B := by
  by_contra h
  exact e ((leSat ..).trans (p.2.2.2 _ (satSat ..) h (l.trans (leSat ..))))

private def radical (n : ℕ) (A : Ideal R) : Ideal R := sInf {L | Peak n A L}

private lemma leRadical (n : ℕ) (A : Ideal R) : A ≤ radical n A :=
  le_sInf (by intro L p; exact p.1)

private lemma radicalLe (p : Peak n A L) : radical n A ≤ L :=
  sInf_le (show L ∈ {L | Peak n A L} from p)

private lemma reduceRadical (a : A ≤ B) (h : Full n (radical n A ⊔ B)) : Full n B := by
  by_contra bad
  obtain ⟨L,p,l⟩ := peakOf a bad
  exact p.2.2.1 (fullAll h (sup_le (radicalLe p) l) p.2.1)

private def annih (H J : Ideal R) : Ideal R where
  carrier := {t | ∀ x ∈ J, t * x ∈ H}
  zero_mem' := by intro x _; rw [zero_mul]; exact H.zero_mem
  add_mem' := by
    intro a b ha hb x hx
    rw [add_mul]
    exact H.add_mem (ha x hx) (hb x hx)
  smul_mem' := by
    intro r a ha x hx
    rw [smul_eq_mul,mul_assoc]
    exact H.mul_mem_left _ (ha x hx)

private lemma annihRight (H J : Ideal R) (t : R) (ht : t ∈ annih H J) (r : R) :
    t * r ∈ annih H J := by
  intro x hx
  rw [mul_assoc]
  exact ht _ (J.mul_mem_left _ hx)

private lemma coverFull (cen : ByCenter R) (size : Level (n+1) H ⊤)
    (a : R) (u : U ≤ sat n (H ⊔ J)) (hu : H ≤ U) (cl : sat n U = U)
    (cov : Full n (push H a ⊤ ⊔ U)) (k : pre H a ≤ annih H (J ⊓ U)) :
    Full n (push H a ⊤) := by
  let T := annih H (J ⊓ U)
  apply noDescent size a k
  apply cen T _ (annihRight H (J ⊓ U))
  intro t ht tc
  let S := sat n (push H a T)
  let P := pre S t
  have pcl : sat n P = P := by unfold P S; rw [satPre,satSat]
  have hp : H ≤ P := by
    intro x hx
    change x * t ∈ S
    rw [← (tc x).eq]
    exact leSat _ _ (pushBase H T a (H.mul_mem_left _ hx))
  have ap : a ∈ P := by
    change a * t ∈ S
    rw [← (tc a).eq]
    exact leSat _ _ (pushMul a ht)
  have ju : J ⊓ U ≤ P := by
    intro x hx
    change x * t ∈ S
    rw [← (tc x).eq]
    exact leSat _ _ (pushBase H T a (ht x hx))
  have up : U ≤ P := by
    have g : U ≤ sat n ((H ⊔ J) ⊓ U) := by
      rw [satInf,cl]
      exact le_inf u le_rfl
    rw [sup_inf_assoc_of_le _ hu] at g
    exact (g.trans (satMono _ (sup_le hp ju))).trans pcl.le
  have eq := fullAll cov (sup_le (pushTopLe a hp ap) up) pcl
  have one : (1:R) ∈ P := eq.ge trivial
  change (1:R)*t ∈ S at one
  rwa [one_mul] at one

private lemma shrink (p : Peak n A L) (v : Full n (B ⊔ U)) (cl : sat n U = U)
    (e : ¬ B ⊓ U ≤ L) : Full n (B ⊔ (L ⊓ U)) := by
  have c : Full n (B ⊓ U ⊔ L) :=
    peakFull p le_sup_right (fun h => e (le_sup_left.trans h))
  have u : U ≤ sat n ((B ⊓ U ⊔ L) ⊓ U) := by
    rw [satInf,c,cl,top_inf_eq]
  rw [sup_inf_assoc_of_le _ inf_le_right] at u
  exact fullEq v (sup_le (le_sup_left.trans (leSat ..))
    (u.trans (satMono _ (sup_le_sup inf_le_left le_rfl))))

end Bass

section Shorten
variable {R : Type} [Ring R] [IsNoetherianRing R] {n : ℕ} {A J : Ideal R}

private lemma replaceCover {H U : Ideal R} {a y : R} (hy : y ∈ U)
    (h : Full n (push H a ⊤ ⊔ U)) : Full n (push H (a+y) ⊤ ⊔ U) := by
  apply fullLe h
  refine sup_le (pushTopLe a ((pushBase ..).trans le_sup_left) ?_) le_sup_right
  have t : a + y ∈ push H (a+y) ⊤ ⊔ U := Submodule.mem_sup_left (pushGen H (a+y))
  simpa only [add_sub_cancel_right] using (push H (a+y) ⊤ ⊔ U).sub_mem t (Submodule.mem_sup_right hy)

private lemma bassStep (cen : ByCenter R) (size : Level (n+1) A ⊤)
    (a : R) (h : push A a ⊤ ⊔ J = ⊤) :
    ∃ y ∈ J, Level n (push A (a+y) ⊤) ⊤ := by
  let H := radical n A
  have ah : A ≤ H := leRadical .. 
  have dim := levelSub size ah le_rfl
  let P := fun U : Ideal R => H ≤ U ∧ sat n U = U ∧ U ≤ sat n (H ⊔ J) ∧
    ∃ z ∈ J, Full n (push H (a+z) ⊤ ⊔ U)
  have w : ∃ U, P U := by
    refine ⟨sat n (H ⊔ J),le_sup_left.trans (leSat ..),satSat ..,le_rfl,0,J.zero_mem,?_⟩
    rw [add_zero]
    have s : Full n (push A a ⊤ ⊔ J) := by unfold Full; rw [h,satTop]
    exact fullLe s (sup_le_sup (pushTopLe a (ah.trans (pushBase ..)) (pushGen H a))
      (le_sup_right.trans (leSat ..)))
  obtain ⟨U,⟨hu,cl,u,z,zj,cov⟩,minU⟩ :=
    satMin n H dim P w (fun _ h => h.1) (fun _ h => h.2.1)
  let b := a + z
  have k : pre H b ≤ annih H (J ⊓ U) := by
    intro t ht y hy
    by_contra bad
    have ex : ∃ L, Peak n A L ∧ t*y ∉ L := by
      by_contra! e
      apply bad
      exact (Submodule.mem_sInf.mpr fun L p => e L p)
    obtain ⟨L,p,l⟩ := ex
    let B := push H (b+y) ⊤
    have v : Full n (B ⊔ U) := replaceCover hy.2 cov
    have e : ¬ B ⊓ U ≤ L := by
      intro le
      apply l
      apply le
      refine ⟨?_,U.mul_mem_left _ hy.2⟩
      have m : t * (b+y) ∈ B := pushMul _ (show t ∈ (⊤ : Ideal R) from trivial)
      rw [mul_add] at m
      exact (add_sub_cancel_left (t*b) (t*y)) ▸ B.sub_mem m (pushBase H ⊤ (b+y) ht)
    have new : P (L ⊓ U) := by
      refine ⟨le_inf (radicalLe p) hu,?_,inf_le_right.trans u,z+y,J.add_mem zj hy.1,?_⟩
      · rw [satInf,p.2.1,cl]
      · rw [← add_assoc]
        exact shrink p v cl e
    exact e (inf_le_right.trans ((minU _ new inf_le_right).trans inf_le_left))
  have v := coverFull cen dim b u hu cl cov k
  have g : Full n (H ⊔ push A b ⊤) :=
    fullLe v (pushTopLe b le_sup_left (Submodule.mem_sup_right (pushGen A b)))
  have w' := reduceRadical (pushBase A ⊤ b) g
  exact ⟨z,zj,levelSub (satSmall n (push A b ⊤)) le_rfl w'.ge⟩

end Shorten

section Columns
variable {R : Type} [Ring R] {j : ℕ}

private def combine (c : Fin j → R) : Ideal R where
  carrier := {x | ∃ v : Fin j → R, (∑ i, v i * c i) = x}
  zero_mem' := ⟨fun _ => 0,by simp⟩
  add_mem' := by
    rintro a b ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨fun i => v i + w i,by simp [add_mul,Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro r a ⟨v,rfl⟩
    exact ⟨fun i => r * v i,by simp [Finset.mul_sum,mul_assoc]⟩

private lemma inCombine (c : Fin j → R) (i : Fin j) : c i ∈ combine c := by
  exact ⟨fun k => if i = k then 1 else 0,by simp [ite_mul]⟩

private lemma adjustFirst (I : Ideal R) (a c t : R) (v d x : Fin j → R)
    (h : c + (t - ∑ i, v i * x i) * a ∈ I) (g : ∀ i, d i + x i * a ∈ I) :
    c + ((∑ i, v i * d i) + t * a) ∈ I := by
  have u : (∑ i, v i * (d i + x i * a)) ∈ I :=
    I.sum_mem fun i _ => I.mul_mem_left _ (g i)
  have e : c + ((∑ i, v i * d i) + t * a) =
      (c + (t - ∑ i, v i * x i) * a) + ∑ i, v i * (d i + x i * a) := by
    simp only [mul_add,sub_mul,Finset.sum_mul,Finset.sum_add_distrib,mul_assoc]
    abel
  exact e.symm ▸ I.add_mem h u

private lemma shortenAux [IsNoetherianRing R] (cen : ByCenter R) (a : R)
    (j : ℕ) (A : Ideal R) (size : Level j A ⊤) (c : Fin j → R)
    (h : ∀ I : Ideal R, A ≤ I → a ∈ I → (∀ i, c i ∈ I) → I = ⊤) :
    ∃ x : Fin j → R, ∀ I : Ideal R, A ≤ I → (∀ i, c i + x i * a ∈ I) → I = ⊤ := by
  induction j generalizing A with
  | zero =>
    exact ⟨fun _ => 0,fun I l _ => top_unique ((show ⊤ ≤ A from size).trans l)⟩
  | succ j ih =>
    let d : Fin j → R := fun i => c i.succ
    let J := push (combine d) a ⊤
    have f : push A (c 0) ⊤ ⊔ J = ⊤ := by
      apply h _ ((pushBase ..).trans le_sup_left) (Submodule.mem_sup_right (pushGen (combine d) a))
      intro i
      cases i using Fin.cases with
      | zero => exact Submodule.mem_sup_left (pushGen A (c 0))
      | succ k => exact Submodule.mem_sup_right (pushBase (combine d) ⊤ a (inCombine d k))
    obtain ⟨y,yj,small⟩ := bassStep cen size (c 0) f
    obtain ⟨b,⟨v,rfl⟩,t,_,rfl⟩ := (pushMem a y).mp yj
    let u := c 0 + ((∑ i, v i * d i) + t * a)
    obtain ⟨x,p⟩ := ih _ small d (by
      intro I l ha g
      apply h I ((pushBase ..).trans l) ha
      intro i
      cases i using Fin.cases with
      | zero =>
        have m : (∑ i, v i * d i) + t * a ∈ I :=
          I.add_mem (I.sum_mem fun i _ => I.mul_mem_left _ (g i)) (I.mul_mem_left _ ha)
        have w : u ∈ I := l (pushGen A u)
        unfold u at w
        simpa only [add_sub_cancel_right] using I.sub_mem w m
      | succ i => exact g i)
    refine ⟨Fin.cons (t - ∑ i, v i * x i) x,?_⟩
    intro I l e
    have g (i) : d i + x i * a ∈ I := by simpa [d] using e i.succ
    refine p I (pushTopLe u l ?_) g
    exact adjustFirst I a (c 0) t v d x (by simpa using e 0) g

private lemma levelGrow {A B : Ideal R} {k : ℕ} (h : Level k A B) (l : k ≤ j) :
    Level j A B := by
  induction l with
  | refl => exact h
  | step _ ih => exact levelUp ih

private lemma shorten [IsNoetherianRing R] (cen : ByCenter R) (size : Level j (⊥ : Ideal R) ⊤) :
    Shortens R (Fin 1) (Fin j) := by
  rintro a c ⟨l,z,v⟩
  let u : Fin j → R := fun i => c i 0
  have all : ∀ I : Ideal R, (⊥ : Ideal R) ≤ I → a 0 0 ∈ I → (∀ i, u i ∈ I) → I = ⊤ := by
    intro I _ h g
    have e := congrArg (fun M : Matrix (Fin 1) (Fin 1) R => M 0 0) v
    simp [Matrix.mul_apply] at e
    exact I.eq_top_iff_one.mpr (e ▸ I.add_mem (I.mul_mem_left (l 0 0) h)
      (I.sum_mem fun i _ => I.mul_mem_left (z 0 i) (g i)))
  obtain ⟨x,g⟩ := shortenAux cen (a 0 0) j ⊥ size u all
  let d := fun i => u i + x i * a 0 0
  have e : (1:R) ∈ combine d := (g (combine d) bot_le (inCombine d)).ge trivial
  obtain ⟨w,t⟩ := e
  refine ⟨Matrix.of fun i _ => x i, Matrix.of fun _ i => w i,?_⟩
  ext i k
  fin_cases i; fin_cases k
  simpa [Matrix.mul_apply,d,u] using t

theorem highRankGeneration (D : Type) [DivisionRing D] (n m : ℕ) (hm : n + 2 ≤ m)
    (X : (Matrix (Fin m) (Fin m) (CentralPolynomial D n))ˣ) :
    ∃ (d : Fin m → (CentralPolynomial D n)ˣ)
      (L : List (Matrix (Fin m) (Fin m) (CentralPolynomial D n))),
      (∀ T ∈ L, ∃ i j c, i ≠ j ∧ T = 1 + Matrix.single i j c) ∧
      X.val = Matrix.diagonal (fun i => (d i : CentralPolynomial D n)) * L.prod := by
  apply inRangeGeneration D n m (by omega) _ X
  intro j l
  letI := towerNoetherian D n
  exact shorten (towerCenter D n) (levelGrow (towerLevel D n) (by omega))

end Columns

section SharpPadding

theorem exactInRange (D : Type) [DivisionRing D] (n m : ℕ)
    (hn : n+2 ≤ m)
    (X : (Matrix (Fin m) (Fin m) (CentralPolynomial D n))ˣ) :
    ∃ (d : Fin m → (CentralPolynomial D n)ˣ)
      (factors : List (Matrix (Fin m) (Fin m) (CentralPolynomial D n))),
      (∀ T ∈ factors, ∃ (i j : Fin m) (c : CentralPolynomial D n),
        i ≠ j ∧ T = 1 + Matrix.of (fun a b => if a = i ∧ b = j then c else 0)) ∧
      (X : Matrix (Fin m) (Fin m) (CentralPolynomial D n)) =
        Matrix.diagonal (fun i => (d i : CentralPolynomial D n)) * factors.prod := by
  obtain ⟨d,L,g,v⟩ := highRankGeneration D n m hn X
  refine ⟨d,L,?_,v⟩
  intro T t
  obtain ⟨i,j,c,ne,rfl⟩ := g T t
  refine ⟨i,j,c,ne,?_⟩
  apply congrArg (fun P : Matrix (Fin m) (Fin m) (CentralPolynomial D n) => 1 + P)
  apply Matrix.ext
  intro x y
  simp only [Matrix.single,Matrix.of_apply,eq_comm]

end SharpPadding

section LoopBase

private noncomputable def divisionFromUnits (R : Type) [Ring R] [Nontrivial R]
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) :
    DivisionRing R :=
    { ‹Ring R› with
      inv := Ring.inverse
      inv_zero := Ring.inverse_zero _
      mul_inv_cancel := fun x hx => Ring.mul_inverse_cancel _ (inv x hx)
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }

private lemma laurentUnits (D : Type) [DivisionRing D] (x : LaurentSeries D)
    (hx : x ≠ 0) : IsUnit x := by
  have a : IsUnit (HahnSeries.single x.order 1 : LaurentSeries D) := by
    let y : LaurentSeries D := HahnSeries.single (-x.order) 1
    exact ⟨⟨_,y,by simp [y,HahnSeries.single_mul_single],
      by simp [y,HahnSeries.single_mul_single]⟩,rfl⟩
  have b : IsUnit (LaurentSeries.powerSeriesPart x) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      LaurentSeries.powerSeriesPart_coeff,Nat.cast_zero,add_zero,isUnit_iff_ne_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hx
  have h := a.mul (b.map (HahnSeries.ofPowerSeries ℤ D))
  rw [LaurentSeries.single_order_mul_powerSeriesPart] at h
  exact h

private noncomputable def atInfinity (D : Type) [Ring D] :
    Polynomial D →+* LaurentSeries D :=
  Polynomial.eval₂RingHom' HahnSeries.C (HahnSeries.single (-1 : ℤ) 1) (by
    intro r
    show HahnSeries.single 0 r * HahnSeries.single (-1 : ℤ) 1 =
      HahnSeries.single (-1 : ℤ) 1 * HahnSeries.single 0 r
    rw [HahnSeries.single_mul_single,HahnSeries.single_mul_single]
    simp)

private lemma infinityMonomial {D : Type} [Ring D] (n : ℕ) (r : D) :
    atInfinity D (Polynomial.monomial n r) = HahnSeries.single (-(n : ℤ)) r := by
  rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
  have e : atInfinity D (C r) = HahnSeries.single 0 r := Polynomial.eval₂_C _ _
  have t : atInfinity D X = HahnSeries.single (-1 : ℤ) 1 := Polynomial.eval₂_X _ _
  rw [e,t,HahnSeries.single_pow,HahnSeries.single_mul_single]
  simp

private noncomputable def expandAtInfinity (D : Type) [Ring D] :
    (k : ℕ) → CentralPolynomial D (k+1) →+* CentralPolynomial (LaurentSeries D) k
  | 0 => atInfinity D
  | k+1 => Polynomial.mapRingHom (expandAtInfinity D k)

end LoopBase

section Windows

-- Finite Laurent polynomials, together with the order filtration of their ambient ring.
private structure Window (R : Type) [Ring R] where
  fin : Subring R
  low : ℤ → R → Prop
  zero (k : ℤ) : low k 0
  one : low 0 1
  neg {k : ℤ} {a : R} : low k a → low k (-a)
  lower {k l : ℤ} {a : R} : k ≤ l → low l a → low k a
  add {k : ℤ} {a b : R} : low k a → low k b → low k (a+b)
  mul {k l : ℤ} {a b : R} : low k a → low l b → low (k+l) (a*b)
  bound (a : R) : ∃ k, low k a
  approx (a : R) (k : ℤ) : ∃ b ∈ fin, low k (a-b)

variable {D R : Type} [Ring D] [Ring R]

private def shortSeries (D : Type) [Ring D] : Subring (LaurentSeries D) where
  carrier := {x | ∃ n : ℤ, ∀ i : ℤ, n ≤ i → x.coeff i = 0}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := by
    refine ⟨1,?_⟩
    intro i hi
    rw [HahnSeries.coeff_one,if_neg (by omega)]
  neg_mem' := by
    rintro x ⟨n,u⟩
    exact ⟨n,fun i hi => by rw [HahnSeries.coeff_neg,u i hi,neg_zero]⟩
  add_mem' := by
    rintro x y ⟨n,u⟩ ⟨m,v⟩
    exact ⟨max n m,fun i hi => by rw [HahnSeries.coeff_add,u i (by omega),v i (by omega),add_zero]⟩
  mul_mem' := by
    rintro x y ⟨n,u⟩ ⟨m,v⟩
    refine ⟨n+m,?_⟩
    intro i hi
    by_contra e
    obtain ⟨j,hj,k,hk,rfl⟩ := HahnSeries.support_mul_subset
      (show i ∈ (x*y).support from e)
    dsimp only at hi
    by_cases l : n ≤ j
    · exact hj (u j l)
    · exact hk (v k (by omega))

private def seriesWindow (D : Type) [Ring D] : Window (LaurentSeries D) where
  fin := shortSeries D
  low k x := ∀ i : ℤ, i < k → x.coeff i = 0
  zero := by simp
  one := by
    intro i h
    rw [HahnSeries.coeff_one,if_neg (by omega)]
  neg := by
    intro n a h i hi
    rw [HahnSeries.coeff_neg,h i hi,neg_zero]
  lower := by
    intro k l a h e i hi
    exact e i (hi.trans_le h)
  add := by
    intro k a b h e i hi
    rw [HahnSeries.coeff_add,h i hi,e i hi,add_zero]
  mul := by
    intro n m x y u v i hi
    by_contra e
    obtain ⟨j,hj,k,hk,rfl⟩ := HahnSeries.support_mul_subset
      (show i ∈ (x*y).support from e)
    dsimp only at hi
    by_cases l : j < n
    · exact hj (u j l)
    · exact hk (v k (by omega))
  bound x := ⟨x.order,fun _ h => by
    by_contra e
    exact h.not_ge (HahnSeries.order_le_of_coeff_ne_zero e)⟩
  approx x k := ⟨HahnSeries.truncLT k x,⟨k,fun _ h => HahnSeries.coeff_truncLT_of_le h x⟩,
    fun i hi => by rw [HahnSeries.coeff_sub,HahnSeries.coeff_truncLT_of_lt hi,sub_self]⟩

private lemma windowSum (W : Window R) (n : ℤ) {I : Type} (s : Finset I)
    (f : I → R) (h : ∀ i ∈ s, W.low n (f i)) : W.low n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact W.zero n
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact W.add (h _ (Finset.mem_insert_self ..))
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

private def finitePoly (S : Subring R) : Subring (Polynomial R) where
  carrier := {p | ∀ n, p.coeff n ∈ S}
  zero_mem' := by intro n; simp
  one_mem' := by intro n; rw [Polynomial.coeff_one]; split <;> simp
  neg_mem' := by intro p hp n; rw [coeff_neg]; exact S.neg_mem (hp _)
  add_mem' := by intro p q hp hq n; rw [coeff_add]; exact S.add_mem (hp _) (hq _)
  mul_mem' := by
    intro p q hp hq n
    rw [coeff_mul]
    exact S.sum_mem (fun _ _ => S.mul_mem (hp _) (hq _))

private lemma polyBound (W : Window R) (p : Polynomial R) :
    ∃ k : ℤ, ∀ n, W.low k (p.coeff n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨k,u⟩ := hp
    obtain ⟨l,v⟩ := hq
    exact ⟨min k l,fun n => by
      rw [coeff_add]
      exact W.add (W.lower (min_le_left ..) (u n)) (W.lower (min_le_right ..) (v n))⟩
  | monomial n a =>
    obtain ⟨k,u⟩ := W.bound a
    refine ⟨k,?_⟩
    intro i
    rw [coeff_monomial]
    split
    · exact u
    · exact W.zero _

private lemma polyApprox (W : Window R) (p : Polynomial R) (k : ℤ) :
    ∃ q ∈ finitePoly W.fin, ∀ n, W.low k ((p-q).coeff n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r,u,h⟩ := hp
    obtain ⟨s,v,g⟩ := hq
    refine ⟨_,(finitePoly W.fin).add_mem u v,?_⟩
    intro i
    rw [add_sub_add_comm,coeff_add]
    exact W.add (h i) (g i)
  | monomial n a =>
    obtain ⟨b,u,h⟩ := W.approx a k
    refine ⟨Polynomial.monomial n b,?_,?_⟩
    · intro i
      rw [coeff_monomial]
      split
      · exact u
      · exact W.fin.zero_mem
    · intro i
      rw [← map_sub,coeff_monomial]
      split
      · exact h
      · exact W.zero _

private def polyWindow (W : Window R) : Window (Polynomial R) where
  fin := finitePoly W.fin
  low k p := ∀ n, W.low k (p.coeff n)
  zero k n := by rw [coeff_zero]; exact W.zero _
  one := by
    intro n
    rw [Polynomial.coeff_one]
    split
    · exact W.one
    · exact W.zero _
  neg := by intro k p u n; rw [coeff_neg]; exact W.neg (u n)
  lower := by intro k l p u v n; exact W.lower u (v n)
  add := by intro k p q u v n; rw [coeff_add]; exact W.add (u n) (v n)
  mul := by
    intro k l p q u v n
    rw [coeff_mul]
    exact windowSum _ _ _ _ (fun _ _ => W.mul (u _) (v _))
  bound := polyBound W
  approx := polyApprox W

private noncomputable def towerWindow (D : Type) [Ring D] :
    (k : ℕ) → Window (CentralPolynomial (LaurentSeries D) k)
  | 0 => seriesWindow D
  | k+1 => polyWindow (towerWindow D k)

end Windows

section MatWindows
variable {R I : Type} [Ring R] [Fintype I] [DecidableEq I]
  {W : Window R} {k l : ℤ} {A B : Matrix I I R}

private def Low (W : Window R) (k : ℤ) (M : Matrix I I R) : Prop :=
  ∀ i j, W.low k (M i j)

private lemma lowZero (W : Window R) (k : ℤ) : Low W k (0 : Matrix I I R) :=
  fun _ _ => W.zero _

private lemma lowId (W : Window R) : Low W 0 (1 : Matrix I I R) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact W.one
  · exact W.zero _

private lemma lowLower (h : Low W l A) (u : k ≤ l) : Low W k A :=
  fun i j => W.lower u (h i j)

private lemma lowNeg (h : Low W l A) : Low W l (-A) :=
  fun i j => W.neg (h i j)

private lemma lowAdd (a : Low W k A) (b : Low W k B) : Low W k (A+B) :=
  fun i j => W.add (a i j) (b i j)

private lemma lowMul (a : Low W k A) (b : Low W l B) : Low W (k+l) (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact windowSum _ _ _ _ (fun x _ => W.mul (a i x) (b x j))

private lemma lowBound (W : Window R) (A : Matrix I I R) : ∃ k, Low W k A := by
  choose n h using fun p : I × I => W.bound (A p.1 p.2)
  obtain ⟨k,u⟩ := (Set.finite_range n).bddBelow
  exact ⟨k,fun i j => W.lower (u (Set.mem_range_self (i,j))) (h (i,j))⟩

private def Approx (W : Window R) (M : Matrix I I R) : Prop :=
  ∀ k, ∃ T : Matrix I I W.fin, E T ∧ Low W k (M - W.fin.subtype.mapMatrix T)

private lemma approxMul (a : Approx W A) (b : Approx W B) : Approx W (A*B) := by
  intro n
  obtain ⟨l,u⟩ := lowBound W B
  obtain ⟨T,t,v⟩ := a (n-l)
  obtain ⟨r,w⟩ := lowBound W (W.fin.subtype.mapMatrix T)
  obtain ⟨S,s,z⟩ := b (n-r)
  refine ⟨_,emul t s,?_⟩
  rw [map_mul]
  have e := lowAdd (lowLower (lowMul v u) (show n ≤ _ by omega))
    (lowLower (lowMul w z) (by omega))
  rwa [sub_mul,mul_sub,sub_add_sub_cancel] at e

private lemma approxShear (W : Window R) {i j : I} (ne : i ≠ j) (c : R) :
    Approx W (1 + Matrix.single i j c) := by
  intro k
  obtain ⟨d,h,v⟩ := W.approx c k
  refine ⟨_,shear ne (⟨d,h⟩ : W.fin),?_⟩
  rw [map_add,map_one,add_sub_add_left_eq_sub]
  intro a b
  change W.low k (Matrix.single i j c a b -
    ↑(Matrix.single i j (⟨d,h⟩ : W.fin) a b))
  simp only [Matrix.single,Matrix.of_apply]
  split
  · exact v
  · change W.low k ((0:R) - 0)
    rw [sub_zero]
    exact W.zero _

private lemma approxElementary (W : Window R) (h : E A) : Approx W A := by
  refine eind (P := Approx W) h ?_ ?_
  · intro k
    exact ⟨_,eid,by rw [map_one,sub_self]; exact lowZero W k⟩
  · exact fun _ _ c n _ b => approxMul (approxShear W n c) b

private lemma lowInverse (u : B * A = 1) (h : Low W k (1 - A)) (hk : 0 < k) :
    Low W k (1 - B) := by
  have dt : B * (1 - A) = B - 1 := by rw [mul_sub,mul_one,u]
  have gain (l : ℤ) (b : Low W l B) : Low W (l+k) (B-1) := dt ▸ lowMul b h
  obtain ⟨n,z⟩ := lowBound W B
  have bound (d : ℕ) : Low W (min 0 (n + d)) B := by
    induction d with
    | zero => exact lowLower z (by omega)
    | succ d ih =>
      have e := lowAdd (lowLower (gain _ ih) (show min 0 (n + (d.succ : ℤ)) ≤ _ by omega))
        (lowLower (lowId W) (by omega))
      rwa [sub_add_cancel] at e
  have a : Low W 0 B := lowLower (bound (-n).toNat) (by omega)
  have g := lowNeg (gain 0 a)
  rwa [zero_add,neg_sub] at g

private def FiniteEntries (W : Window R) (A : Matrix I I R) : Prop :=
  ∀ i j, A i j ∈ W.fin

private lemma finiteMul (a : FiniteEntries W A) (b : FiniteEntries W B) :
    FiniteEntries W (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact W.fin.sum_mem (fun k _ => W.fin.mul_mem (a i k) (b k j))

private lemma finiteImage (W : Window R) (T : Matrix I I W.fin) :
    FiniteEntries W (W.fin.subtype.mapMatrix T) := fun i j => (T i j).property

-- An exact Laurent polynomial elementary word with a positive correction.
private def Overlap (W : Window R) (M : Matrix I I R) : Prop :=
  ∀ k : ℤ, 0 < k → ∃ U V : Matrix I I R, FiniteEntries W U ∧ FiniteEntries W V ∧
    U * V = 1 ∧ V * U = 1 ∧ Low W k (1-U) ∧ Low W k (1-V) ∧
    ∃ T : Matrix I I W.fin, E T ∧ M * U = W.fin.subtype.mapMatrix T

private lemma overlapOfElementary (a : E A) (fa : FiniteEntries W A) (fb : FiniteEntries W B)
    (u : A * B = 1) (v : B * A = 1) : Overlap W A := by
  intro k hk
  obtain ⟨l,h⟩ := lowBound W B
  obtain ⟨T,t,e⟩ := approxElementary W a (k-l)
  obtain ⟨S,s,q,r⟩ := einv t
  let F := W.fin.subtype.mapMatrix (m := I)
  let U := B * F T
  let V := F S * A
  have uv : U * V = 1 := by
    unfold U V
    rw [mul_assoc,← mul_assoc (F T),← map_mul,q,map_one,one_mul,v]
  have vu : V * U = 1 := by
    unfold U V
    rw [mul_assoc,← mul_assoc A,u,one_mul,← map_mul,r,map_one]
  have lo : Low W k (1-U) := by
    have z := lowMul h e
    rw [mul_sub,v,show l+(k-l) = k by omega] at z
    exact z
  refine ⟨U,V,finiteMul fb (finiteImage W T),finiteMul (finiteImage W S) fa,uv,vu,
    lo,lowInverse vu lo hk,T,t,?_⟩
  unfold U
  rw [← mul_assoc,u,one_mul]

end MatWindows

section FiniteLoops
variable {D : Type} [Ring D]

private noncomputable def powersSeries (D : Type) [Ring D] :
    Multiplicative ℤ →* LaurentSeries D where
  toFun n := HahnSeries.single n.toAdd 1
  map_one' := rfl
  map_mul' := by
    intro a b
    rw [HahnSeries.single_mul_single,one_mul]
    rfl

private noncomputable def includeSeries (D : Type) [Ring D] :
    LaurentPolynomial D →+* LaurentSeries D :=
  AddMonoidAlgebra.liftNCRingHom HahnSeries.C (powersSeries D) (by
    intro r n
    show HahnSeries.single 0 r * HahnSeries.single n.toAdd 1 =
      HahnSeries.single n.toAdd 1 * HahnSeries.single 0 r
    rw [HahnSeries.single_mul_single,HahnSeries.single_mul_single]
    simp)

private lemma includeSingle (r : D) (n : ℤ) :
    includeSeries D (LaurentPolynomial.C r * LaurentPolynomial.T n) = HahnSeries.single n r := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  unfold includeSeries
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  change HahnSeries.single 0 r * HahnSeries.single n 1 = _
  rw [HahnSeries.single_mul_single,zero_add,mul_one]

private lemma includeCoeff (p : LaurentPolynomial D) (j : ℤ) :
    (includeSeries D p).coeff j = p.coeff j := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q u v => rw [map_add,HahnSeries.coeff_add,u,v]; rfl
  | C_mul_T n r =>
    rw [includeSingle,HahnSeries.coeff_single,← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,eq_comm]
    by_cases h : j = n <;> simp [h]

private noncomputable def loopIncl (D : Type) [Ring D] :
    (k : ℕ) → CentralPolynomial (LaurentPolynomial D) k →+* CentralPolynomial (LaurentSeries D) k
  | 0 => includeSeries D
  | k+1 => Polynomial.mapRingHom (loopIncl D k)

private noncomputable def putT (D : Type) [Ring D] (t : ℤ) :
    Polynomial D →+* LaurentPolynomial D :=
  Polynomial.eval₂RingHom' LaurentPolynomial.C (LaurentPolynomial.T t)
    (fun _ => (LaurentPolynomial.commute_T ..).symm)

/-- Substitute a power of the Laurent indeterminate for the first variable. -/
noncomputable def chart (D : Type) [Ring D] (t : ℤ) :
    (k : ℕ) → CentralPolynomial D (k+1) →+* CentralPolynomial (LaurentPolynomial D) k
  | 0 => putT D t
  | k+1 => Polynomial.mapRingHom (chart D t k)

private noncomputable def onChart (D : Type) [Ring D] (t : ℤ) :
    (k : ℕ) → CentralPolynomial D (k+1) →+* CentralPolynomial (LaurentSeries D) k
  | 0 => (includeSeries D).comp (putT D t)
  | k+1 => Polynomial.mapRingHom (onChart D t k)

private lemma onChartTerm (n : ℕ) (r : D) (t : ℤ) :
    onChart D t 0 (Polynomial.monomial n r) = HahnSeries.single ((n:ℤ)*t) r := by
  change includeSeries D (putT D t (Polynomial.monomial n r)) = _
  have u : putT D t (C r) = LaurentPolynomial.C r := Polynomial.eval₂_C _ _
  have v : putT D t X = LaurentPolynomial.T t := Polynomial.eval₂_X _ _
  rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,u,v,LaurentPolynomial.T_pow,includeSingle]

private lemma onChartCoeff (p : Polynomial D) (j : ℕ) :
    HahnSeries.coeff (onChart D 1 0 p) (j:ℤ) = p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q u v =>
    change HahnSeries.coeff (((includeSeries D).comp (putT D 1)) (p+q)) _ = _
    rw [map_add,HahnSeries.coeff_add,coeff_add]
    exact congrArg₂ (· + ·) u v
  | monomial n r =>
    refine (congrArg (fun x : LaurentSeries D => x.coeff (j:ℤ)) (onChartTerm n r 1)).trans ?_
    simp only [HahnSeries.coeff_single,coeff_monomial,mul_one,Int.natCast_inj,eq_comm]

private lemma chartIncl (D : Type) [Ring D] (t : ℤ) (k : ℕ) (x : CentralPolynomial D (k+1)) :
    loopIncl D k (chart D t k x) = onChart D t k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Polynomial (CentralPolynomial D (k+1)) at x
    change ((x.map (chart D t k)).map (loopIncl D k)) = x.map (onChart D t k)
    ext n
    rw [coeff_map,coeff_map,coeff_map,ih]

private lemma chartMinus (D : Type) [Ring D] (k : ℕ) (x : CentralPolynomial D (k+1)) :
    onChart D (-1) k x = expandAtInfinity D k x := by
  induction k with
  | zero =>
    change Polynomial D at x
    induction x using Polynomial.induction_on' with
    | add p q u v =>
      change ((includeSeries D).comp (putT D (-1))) (p+q) = atInfinity D (p+q)
      rw [map_add,map_add]
      exact congrArg₂ (· + ·) u v
    | monomial n r =>
      refine (onChartTerm n r (-1)).trans ?_
      change HahnSeries.single ((n:ℤ)*(-1)) r = atInfinity D (Polynomial.monomial n r)
      rw [infinityMonomial,mul_neg_one]
  | succ k ih =>
    change Polynomial (CentralPolynomial D (k+1)) at x
    change x.map (onChart D (-1) k) = x.map (expandAtInfinity D k)
    ext n
    rw [coeff_map,coeff_map,ih]

private lemma loopInj (D : Type) [Ring D] (k : ℕ) :
    Function.Injective (loopIncl D k) := by
  induction k with
  | zero =>
    change Function.Injective (includeSeries D)
    intro p q e
    exact LaurentPolynomial.ext fun j => by rw [← includeCoeff,← includeCoeff,e]
  | succ k ih => exact Polynomial.map_injective (loopIncl D k) ih

private lemma chartInj (D : Type) [Ring D] (k : ℕ) :
    Function.Injective (onChart D 1 k) := by
  induction k with
  | zero =>
    intro p q e
    change Polynomial D at p q
    apply Polynomial.ext
    intro j
    rw [← onChartCoeff,← onChartCoeff,e]
  | succ k ih => exact Polynomial.map_injective (onChart D 1 k) ih

private lemma loopRange (D : Type) [Ring D] (k : ℕ)
    (x : CentralPolynomial (LaurentSeries D) k) (h : x ∈ (towerWindow D k).fin) :
    x ∈ (loopIncl D k).range := by
  induction k with
  | zero =>
    change LaurentSeries D at x
    obtain ⟨m,u⟩ := h
    let s := Finset.Ico x.order m
    let f : ℤ → LaurentPolynomial D := fun n => LaurentPolynomial.C (x.coeff n) * LaurentPolynomial.T n
    refine ⟨∑ i ∈ s, f i,?_⟩
    change includeSeries D (∑ i ∈ s, f i) = x
    apply HahnSeries.ext
    funext j
    rw [map_sum,HahnSeries.coeff_sum]
    rw [Finset.sum_eq_single j]
    · simp only [f,includeSingle,HahnSeries.coeff_single_same]
    · intro i _ ne
      rw [show includeSeries D (f i) = HahnSeries.single i (x.coeff i) from includeSingle _ _]
      exact HahnSeries.coeff_single_of_ne (by omega)
    · intro hj
      rw [show includeSeries D (f j) = HahnSeries.single j (x.coeff j) from includeSingle _ _,
        HahnSeries.coeff_single_same]
      by_contra a
      exact hj (Finset.mem_Ico.mpr ⟨HahnSeries.order_le_of_coeff_ne_zero a,
        lt_of_not_ge (fun e => a (u j e))⟩)
  | succ k ih =>
    apply (Polynomial.mem_map_range (loopIncl D k)).mpr
    exact fun j => ih _ (h j)

private lemma positiveRange (D : Type) [Ring D] (k : ℕ)
    (x : CentralPolynomial (LaurentSeries D) k) (h : x ∈ (towerWindow D k).fin)
    (u : (towerWindow D k).low 0 x) : x ∈ (onChart D 1 k).range := by
  induction k with
  | zero =>
    change LaurentSeries D at x
    obtain ⟨m,v⟩ := h
    let f := fun n : ℕ => Polynomial.monomial n (x.coeff n)
    refine ⟨∑ i ∈ Finset.range m.toNat, f i,?_⟩
    change ((includeSeries D).comp (putT D 1)) (∑ i ∈ Finset.range m.toNat, f i) = x
    apply HahnSeries.ext
    funext j
    by_cases e : j < 0
    · rw [map_sum,HahnSeries.coeff_sum]
      have t : x.coeff j = 0 := u _ e
      rw [t]
      apply Finset.sum_eq_zero
      intro i _
      refine (congrArg (fun y : LaurentSeries D => y.coeff j) (onChartTerm i (x.coeff i) 1)).trans ?_
      exact HahnSeries.coeff_single_of_ne (by omega)
    · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt e)
      refine (onChartCoeff (∑ i ∈ Finset.range m.toNat, f i) j).trans ?_
      rw [finsetSum_coeff]
      simp only [f,coeff_monomial]
      rw [Finset.sum_ite_eq']
      split
      · rfl
      · rename_i ht
        simp only [Finset.mem_range] at ht
        exact (v _ (by omega)).symm
  | succ k ih =>
    apply (Polynomial.mem_map_range (onChart D 1 k)).mpr
    exact fun j => ih _ (h j) (u j)
end FiniteLoops

section Normalization
variable {R S I : Type} [Ring R] [Ring S] [Fintype I] [DecidableEq I]

private noncomputable def removeHead (D : Type) [Ring D] :
    (k : ℕ) → CentralPolynomial D (k+1) →+* CentralPolynomial D k
  | 0 => Polynomial.constantCoeff
  | k+1 => Polynomial.mapRingHom (removeHead D k)

private noncomputable def addHead (D : Type) [Ring D] :
    (k : ℕ) → CentralPolynomial D k →+* CentralPolynomial D (k+1)
  | 0 => Polynomial.C
  | k+1 => Polynomial.mapRingHom (addHead D k)

private lemma headSection (D : Type) [Ring D] (k : ℕ) (x : CentralPolynomial D k) :
    removeHead D k (addHead D k x) = x := by
  induction k with
  | zero => exact coeff_C_zero
  | succ k ih =>
    change Polynomial (CentralPolynomial D k) at x
    change (x.map (addHead D k)).map (removeHead D k) = x
    ext n
    rw [coeff_map,coeff_map,ih]

private lemma normalizeMatrix (p : R →+* S) (i : S →+* R) (sectionEq : ∀ x, p (i x) = x)
    (A : Matrix I I R) (e : E (p.mapMatrix A)) :
    ∃ K, E K ∧ p.mapMatrix (K*A) = 1 := by
  obtain ⟨N,n,_,v⟩ := einv e
  have z : p.mapMatrix (i.mapMatrix N) = N := Matrix.ext fun a b => sectionEq (N a b)
  exact ⟨_,emap i n,by rw [map_mul,z,v]⟩

private lemma cutPositive (D : Type) [Ring D] (k : ℕ) (p : CentralPolynomial D (k+1))
    (u : (towerWindow D k).low 1 (onChart D 1 k p)) : removeHead D k p = 0 := by
  induction k with
  | zero =>
    change Polynomial D at p
    change p.coeff 0 = 0
    exact (onChartCoeff p 0).symm.trans (u 0 (by decide))
  | succ k ih =>
    change Polynomial (CentralPolynomial D (k+1)) at p
    change ∀ n, (towerWindow D k).low 1 ((p.map (onChart D 1 k)).coeff n) at u
    change p.map (removeHead D k) = 0
    ext n
    rw [coeff_map,coeff_zero]
    apply ih
    simpa only [coeff_map] using u n

private lemma cutPositiveMatrix (D : Type) [Ring D] (k : ℕ)
    (B : Matrix I I (CentralPolynomial D (k+1)))
    (h : Low (towerWindow D k) 1 (1 - (onChart D 1 k).mapMatrix B)) :
    (removeHead D k).mapMatrix B = 1 := by
  have l : Low (towerWindow D k) 1 ((onChart D 1 k).mapMatrix (1-B)) := by
    rw [map_sub,map_one]
    exact h
  have z : (removeHead D k).mapMatrix (1-B) = 0 :=
    Matrix.ext fun i j => cutPositive D k ((1-B) i j) (l i j)
  rw [map_sub,map_one] at z
  exact (sub_eq_zero.mp z).symm

end Normalization

section Descent
variable {R S I : Type} [Ring R] [Ring S] [Fintype I] [DecidableEq I]

private lemma expandFinite (D : Type) [Ring D] (k : ℕ) (x : CentralPolynomial D (k+1)) :
    expandAtInfinity D k x ∈ (towerWindow D k).fin := by
  induction k with
  | zero =>
    change Polynomial D at x
    change atInfinity D x ∈ shortSeries D
    induction x using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact (shortSeries D).add_mem hp hq
    | monomial n r =>
      rw [infinityMonomial]
      refine ⟨1,?_⟩
      intro i l
      exact HahnSeries.coeff_single_of_ne (by omega)
  | succ k ih =>
    change Polynomial (CentralPolynomial D (k+1)) at x
    change Polynomial.map (expandAtInfinity D k) x ∈ finitePoly (towerWindow D k).fin
    intro i
    rw [coeff_map]
    exact ih _

private lemma mapBased {M : Matrix I I (Polynomial R)} (f : R →+* S) (b : Based M) :
    Based ((Polynomial.mapRingHom f).mapMatrix M) := by
  intro i j
  change ((M i j).map f).coeff 0 = _
  rw [coeff_map]
  change f (constantCoeff (M i j)) = _
  rw [b,Matrix.one_apply,Matrix.one_apply]
  split <;> simp

end Descent

section FiniteGlue
variable {R S V I : Type} [Ring R] [Ring S] [Ring V] [Fintype I] [DecidableEq I]

private lemma matrixInjection {f : R →+* S} (h : Function.Injective f) :
    Function.Injective (f.mapMatrix (m := I)) :=
  fun _ _ e => Matrix.ext fun i j => h (congrArg (fun T : Matrix I I S => T i j) e)

private lemma raiseE (f : R →+* S) (g : V →+* S) (lift : ∀ v, g v ∈ f.range)
    {T : Matrix I I V} (e : E T) : ∃ L, E L ∧ f.mapMatrix L = g.mapMatrix T := by
  refine eind (P := fun M => ∃ L, E L ∧ f.mapMatrix L = g.mapMatrix M) e
    ⟨_,eid,by rw [map_one,map_one]⟩ ?_
  rintro i j c ne M ⟨L,a,h⟩
  obtain ⟨x,u⟩ := lift c
  refine ⟨_,emul (shear ne x) a,?_⟩
  rw [map_mul,map_mul,h,map_add,map_add,map_one,map_one]
  congr 2
  apply Matrix.ext
  intro i' j'
  change f (Matrix.single i j x i' j') = g (Matrix.single i j c i' j')
  simp [Matrix.single,apply_ite f,apply_ite g,u]

private lemma liftMatrix (f : R →+* S) (T : Matrix I I S)
    (h : ∀ i j, T i j ∈ f.range) : ∃ U, f.mapMatrix U = T := by
  choose a ha using (show ∀ i j, ∃ x, f x = T i j from h)
  exact ⟨Matrix.of a,Matrix.ext ha⟩

private lemma positiveLift (D : Type) [Ring D] (k : ℕ)
    (T : Matrix I I (CentralPolynomial (LaurentSeries D) k))
    (h : FiniteEntries (towerWindow D k) T) (a : Low (towerWindow D k) 1 (1-T)) :
    ∃ U, (onChart D 1 k).mapMatrix U = T := by
  have l := lowAdd (lowId (I := I) (towerWindow D k)) (lowNeg (lowLower a (by decide : (0:ℤ) ≤ 1)))
  rw [← sub_eq_add_neg,sub_sub_cancel] at l
  exact liftMatrix _ _ (fun i j => positiveRange D k _ (h i j) (l i j))

private lemma matrixOnChart (D : Type) [Ring D] (k : ℕ) (t : ℤ)
    (A : Matrix I I (CentralPolynomial D (k+1))) :
    (loopIncl D k).mapMatrix ((chart D t k).mapMatrix A) = (onChart D t k).mapMatrix A :=
  Matrix.ext fun i j => chartIncl D t k (A i j)

private lemma finiteOverlap (D : Type) [Ring D] (k : ℕ)
    (A : Matrix I I (CentralPolynomial D (k+1)))
    (h : Overlap (towerWindow D k) ((expandAtInfinity D k).mapMatrix A)) :
    ∃ B, IsUnit B ∧ (removeHead D k).mapMatrix B = 1 ∧
      E ((chart D (-1) k).mapMatrix A * (chart D 1 k).mapMatrix B) := by
  obtain ⟨U,V,u,v,uv,vu,p,q,T,e,z⟩ := h 1 (by decide)
  obtain ⟨B,b⟩ := positiveLift D k U u p
  obtain ⟨C',c⟩ := positiveLift D k V v q
  have inj := matrixInjection (I := I) (chartInj D k)
  have t : IsUnit B := by
    refine isUnit_iff_exists.mpr ⟨C',inj ?_,inj ?_⟩
    · rw [map_mul,b,c,map_one,uv]
    · rw [map_mul,c,b,map_one,vu]
  obtain ⟨L,l,w⟩ := raiseE (loopIncl D k) (towerWindow D k).fin.subtype
    (fun x => loopRange D k x.val x.property) e
  have a : (onChart D (-1) k).mapMatrix A = (expandAtInfinity D k).mapMatrix A :=
    Matrix.ext fun i j => chartMinus D k (A i j)
  have eq : (chart D (-1) k).mapMatrix A * (chart D 1 k).mapMatrix B = L := by
    apply matrixInjection (loopInj D k)
    rw [map_mul,matrixOnChart,matrixOnChart,b,a,z,w]
  exact ⟨B,t,cutPositiveMatrix D k B (by rw [b]; exact p),eq.symm ▸ l⟩

end FiniteGlue

section Converse

private lemma towerNoZero (D : Type) [DivisionRing D] (n : ℕ) :
    NoZeroDivisors (CentralPolynomial D n) := by
  induction n with
  | zero => exact inferInstanceAs (NoZeroDivisors D)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (NoZeroDivisors (Polynomial (CentralPolynomial D n)))

private lemma eraseDiagonal {I R : Type} [Fintype I] [DecidableEq I] [Ring R]
    (f : R →+* R) (fix : ∀ x : R, IsUnit x → f x = x)
    (A : Matrix I I R) (e : GE A) (o : f.mapMatrix A = 1) : E A := by
  obtain ⟨d,M,a,rfl⟩ := e
  let Z := diagonal (fun i => (d i : R))
  have z : f.mapMatrix Z = Z := by
    apply Matrix.ext
    intro i j
    change f (Z i j) = Z i j
    simp [Z,diagonal_apply,apply_ite f,fix (d i : R) (d i).isUnit]
  change f.mapMatrix (Z * M) = 1 at o
  rw [map_mul,z] at o
  obtain ⟨N,n,h,_⟩ := einv (emap f a)
  have t : Z = N := by
    calc
      Z = Z * (f.mapMatrix M * N) := by rw [h,mul_one]
      _ = N := by rw [← mul_assoc,o,one_mul]
  change E (Z * M)
  rw [t]
  exact emul n a

end Converse

end Generation

open Generation

namespace Generation
section Outer
variable {I R S : Type} [Fintype I] [DecidableEq I] [Ring R] [Ring S]
private def tr (x y : I → R) := 1 + vecMulVec x y

private lemma tradd (x y z : I → R) (h : y ⬝ᵥ x = 0) :
    tr x y * tr x z = tr x (y + z) := by
  simp only [tr,mul_add,add_mul,mul_one,one_mul,vecMulVec_mul_vecMulVec,h,zero_smul,
    vecMulVec_zero,add_zero,vecMulVec_add,add_assoc]

private lemma trSum {K : Type} (s : Finset K) (x : I → R) (y : K → I → R)
    (a : ∀ k ∈ s, y k ⬝ᵥ x = 0) (b : ∀ k ∈ s, E (tr x (y k))) :
    E (tr x (∑ k ∈ s, y k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tr,eid]
  | @insert k s h ih =>
    rw [Finset.sum_insert h,← tradd _ _ _ (a k (by simp))]
    exact emul (b k (by simp)) (ih (fun j hj => a j (by simp [hj])) (fun j hj => b j (by simp [hj])))

private lemma trSingle (i j : I) (a b : R) :
    tr (Pi.single i a) (Pi.single j b) = 1 + Matrix.single i j (a*b) := by
  unfold tr
  congr 1
  ext x y
  by_cases a : i = x <;> by_cases b : j = y <;> simp [vecMulVec_apply,Pi.single_apply,Matrix.single,a,b,eq_comm]

private lemma trRow (i : I) (y : I → R) (z : y i = 0) :
    E (tr (Pi.single i 1) y) := by
  let f := fun j => Pi.single (M := fun _ : I => R) j (y j)
  have t : (∑ j, f j) = y := by ext j; simp [f,Finset.sum_apply,Pi.single_apply]
  rw [← t]
  apply trSum
  · intro j _
    simp [f,Pi.single_apply]
    rintro rfl; exact z
  · intro j _
    unfold f
    rw [trSingle]
    by_cases h : i = j
    · subst j; simp [z,eid]
    · exact shear h _

private lemma trCol (i : I) (x : I → R) (z : x i = 0) :
    E (tr x (Pi.single i 1)) := by
  classical
  let f := fun j => Pi.single (M := fun _ : I => R) j (x j)
  have t : (∑ j, f j) = x := by ext j; simp [f,Finset.sum_apply,Pi.single_apply]
  rw [← t]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp [tr,eid]
  | @insert j s h ih =>
    have e : E (tr (f j) (Pi.single i 1)) := by
      unfold f
      rw [trSingle]
      by_cases v : j = i
      · subst j; simp [z,eid]
      · exact shear v _
    have w : (Pi.single i (1:R)) ⬝ᵥ f j = 0 := by
      by_cases v : i = j <;> simp_all [f,Pi.single_apply]
    rw [Finset.sum_insert h]
    convert emul ih e using 1
    simp only [tr,mul_add,add_mul,one_mul,mul_one,vecMulVec_mul_vecMulVec,w,zero_smul,
      vecMulVec_zero,add_zero,add_vecMulVec]
    abel

private lemma trHole (x y : I → R) (h : y ⬝ᵥ x = 0) (i : I) (z : y i = 0) :
    E (tr x y) := by
  let a : I → R := Pi.single i 1
  let u := x - Pi.single i (x i)
  have b : u i = 0 := by simp [u]
  have c : y ⬝ᵥ u = 0 := by simp [u,dotProduct_sub,h,z]
  have d : a ⬝ᵥ a = 1 := by simp [a]
  have f : a ⬝ᵥ u = 0 := by simp [a,b]
  have g : y ⬝ᵥ a = 0 := by simp [a,z]
  have e : E (tr u y) := by
    have first : tr u a * tr a y = tr u y * (tr a y * tr u a) := by
      simp only [tr,mul_add,add_mul,one_mul,mul_one,vecMulVec_mul_vecMulVec,c,d,
        f,g,zero_smul,one_smul,vecMulVec_zero,zero_mul,add_zero]
      abel
    have v := trCol i u b
    have w := trRow i y z
    obtain ⟨K,k,p,_⟩ := einv (emul w v)
    have s := emul (emul v w) k
    change E (tr u a * tr a y * K) at s
    rwa [first,mul_assoc,p,mul_one] at s
  have r := trRow i ((x i) • y) (by simp [z])
  convert emul e r using 1
  have t : x = u + Pi.single i (x i) := (sub_add_cancel _ _).symm
  have k : vecMulVec (Pi.single i (1:R)) (x i • y) = vecMulVec (Pi.single i (x i)) y := by
    apply Matrix.ext
    intro l j
    by_cases hl : l = i <;> simp [vecMulVec_apply,Pi.single_apply,hl]
  unfold tr
  rw [k,mul_add,mul_one,add_mul,one_mul,vecMulVec_mul_vecMulVec,dotProduct_single,z,
    zero_mul,zero_smul,vecMulVec_zero,add_zero,add_assoc,← add_vecMulVec,← t]

end Outer

section Split
variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]

private lemma spare (n : 3 ≤ Fintype.card I) (i j : I) :
    ∃ k, k ≠ i ∧ k ≠ j := by
  by_contra! h
  have a : Finset.univ ⊆ ({i,j} : Finset I) := by
    intro k _
    simp
    exact or_iff_not_imp_left.mpr (h k)
  have b := Finset.card_le_card a
  have c := Finset.card_insert_le i ({j} : Finset I)
  rw [Finset.card_univ] at b
  rw [Finset.card_singleton] at c
  omega

private lemma trPivot (n : 3 ≤ Fintype.card I) (x y : I → R)
    (k : I) (p : I → R) (a : ∀ j, y j * x j = p j * x k)
    (b : ∑ j, p j = 0) : E (tr x y) := by
  let f : I → I → R := fun j => Pi.single j (y j) - Pi.single k (p j)
  have r : (∑ j, f j) = y := by
    ext j
    simp only [f,Finset.sum_apply,Pi.sub_apply,Pi.single_apply,Finset.sum_sub_distrib]
    by_cases w : j = k <;> simp [w,b]
  have h (j) : f j ⬝ᵥ x = 0 := by
    unfold f
    rw [sub_dotProduct,single_dotProduct,single_dotProduct,a,sub_self]
  rw [← r]
  refine trSum _ _ _ (fun j _ => h j) ?_
  intro j _
  obtain ⟨l,lj,lk⟩ := spare n j k
  exact trHole x (f j) (h j) l (by simp [f,Pi.single_apply,lj,lk])

private def Pivot (R I : Type) [Ring R] [Fintype I] : Prop :=
  ∀ (x y : I → R), y ⬝ᵥ x = 1 → ∀ k, ∃ w : I → R, w k = 0 ∧ IsUnit (x k + w ⬝ᵥ x)

private lemma trUndo (x y : I → R) (k : I) (w : I → R) (hw : w k = 0)
    (h : E (tr (x + Pi.single k (w ⬝ᵥ x)) (y - y k • w))) : E (tr x y) := by
  let e : I → R := Pi.single k 1
  have a : tr e w * tr x y * tr e (-w) =
      tr (x + Pi.single k (w ⬝ᵥ x)) (y - y k • w) := by
    have u : tr e w * tr e (-w) = 1 := by
      rw [tradd _ _ _ (by simp [e,hw]),add_neg_cancel]; simp [tr]
    have v : tr e w *ᵥ x = x + Pi.single k (w ⬝ᵥ x) := by
      rw [tr,add_mulVec,one_mulVec,vecMulVec_mulVec]
      congr 1
      ext j
      by_cases hj : j = k <;> simp [e,Pi.single_apply,hj]
    have b : y ᵥ* tr e (-w) = y - y k • w := by
      rw [tr,vecMul_add,vecMul_one,vecMul_vecMulVec]
      simp [e,sub_eq_add_neg]
    rw [show tr x y = 1 + vecMulVec x y from rfl,mul_add,mul_one,add_mul,u,
      mul_vecMulVec,vecMulVec_mul,v,b]
    rfl
  have u : tr e (-w) * tr e w = 1 := by
    rw [tradd _ _ _ (by simp [e,hw]),neg_add_cancel]; simp [tr]
  rw [← a] at h
  have t := emul (emul (trRow k (-w) (by simp [hw])) h) (trRow k w hw)
  change E (tr e (-w) * (tr e w * tr x y * tr e (-w)) * tr e w) at t
  rwa [← mul_assoc _ _ (tr e (-w)),← mul_assoc,u,one_mul,mul_assoc,u,mul_one] at t

end Split

section Weighted
variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]

private lemma weightAdd (x w l r : I → R) (t : R) (k : I) (a : l k = t)
    (b : ∀ i, r i * l i = t) (c : ∀ z, t * z = z * t) :
    (fun i => l i * x i) + Pi.single k ((fun i => w i * r i) ⬝ᵥ (fun i => l i * x i)) =
      fun i => l i * (x + Pi.single k (w ⬝ᵥ x) : I → R) i := by
  have h : (fun i => w i * r i) ⬝ᵥ (fun i => l i * x i) = t * (w ⬝ᵥ x) := by
    simp only [dotProduct,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc,← mul_assoc (r j),b,← mul_assoc,← c,mul_assoc]
  ext i
  by_cases e : i = k <;> simp [h,e,mul_add,a]

private lemma trWeighted (n : 3 ≤ Fintype.card I) (x y l r : I → R)
    (t : R) (k : I) (a : l k = t) (a' : r k = 1)
    (b : ∀ j, r j * l j = t) (c : ∀ z, t * z = z * t)
    (z : y ⬝ᵥ x = 0) (w : I → R) (hw : w k = 0)
    (u : IsUnit (x k + w ⬝ᵥ x)) :
    E (tr (fun j => l j * x j) (fun j => y j * r j)) := by
  apply trUndo _ _ k (fun j => w j * r j) (by simp [hw])
  rw [weightAdd x w l r t k a b c]
  let v : I → R := x + Pi.single k (w ⬝ᵥ x)
  let q := y - y k • w
  have e : (fun j => y j * r j) - (y k * r k) • (fun j => w j * r j) =
      (fun i => q i * r i) := by
    ext i
    simp [q,a',sub_mul,mul_assoc]
  rw [e]
  have h : q ⬝ᵥ v = 0 := by
    simp [q,v,sub_dotProduct,dotProduct_add,smul_dotProduct,hw,z]
  have vk : v k = x k + w ⬝ᵥ x := by simp [v]
  let d := (↑u.unit⁻¹ : R)
  have du : d * v k = 1 := by rw [vk]; exact u.unit.inv_val
  apply trPivot n _ _ k (fun j => (q j * v j) * d)
  · intro j
    change q j * r j * (l j * v j) = q j * v j * d * (l k * v k)
    rw [mul_assoc,← mul_assoc (r j),b,a,c (v j),c (v k)]
    rw [mul_assoc (q j * v j) d,← mul_assoc d,du,one_mul,mul_assoc]
  · rw [← Finset.sum_mul,show ∑ j, q j * v j = 0 from h,zero_mul]

private lemma trMap {S : Type} [Ring S] (f : R →+* S) (x y : I → R) :
    f.mapMatrix (tr x y) = tr (fun i => f (x i)) (fun j => f (y j)) := by
  rw [tr,map_add,map_one,tr]
  congr 1
  apply Matrix.ext
  intro i j
  exact map_mul f _ _

private lemma dotMap {S : Type} [Ring S] (f : R →+* S) (x y : I → R) :
    (fun i => f (x i)) ⬝ᵥ (fun j => f (y j)) = f (x ⬝ᵥ y) := by
  simp [dotProduct]

private lemma trScaled {S : Type} [Ring S] (n : 3 ≤ Fintype.card I)
    (pv : Pivot R I) (x y z : I → R) (xz : z ⬝ᵥ x = 1) (xy : y ⬝ᵥ x = 0)
    (f : R →+* S) (d : S) (l r : I → S) (t : S) (k : I)
    (a : l k = t) (a' : r k = 1) (b : ∀ j, r j * l j = t)
    (c : ∀ v, t * v = v * t) :
    E (tr (fun j => l j * f (x j)) (fun j => d * f (y j) * r j)) := by
  obtain ⟨w,hw,u⟩ := pv x z xz k
  apply trWeighted n _ (fun j => d * f (y j)) _ _ t k a a' b c _ (fun j => f (w j))
  · simp [hw]
  · rw [dotMap,← map_add]
    exact u.map f
  · change (d • (fun j => f (y j))) ⬝ᵥ _ = 0
    rw [smul_dotProduct,dotMap,xy,map_zero,smul_zero]

end Weighted

section Relative
variable {I R S : Type} [Fintype I] [DecidableEq I] [Ring R] [Ring S]

private lemma singleImage (f : R →+* S) (i j : I) (c : R) :
    f.mapMatrix (Matrix.single i j c) = Matrix.single i j (f c) := by
  apply Matrix.ext
  intro a b
  change f (Matrix.single i j c a b) = _
  simp [Matrix.single,apply_ite f]

private lemma splitShear {i j : I} (ij : i ≠ j) (x y : R) :
    (1 + Matrix.single i j x) * (1 + Matrix.single i j y) =
      (1 + Matrix.single i j (x+y)) := by
  simp [add_mul,mul_add,ij.symm,Matrix.single_add,add_assoc,add_comm,add_left_comm]

private lemma trConj (A B : Matrix I I R) (ab : A * B = 1)
    (i j : I) (c : S) (f : R →+* S) :
    f.mapMatrix A * (1 + Matrix.single i j c) * f.mapMatrix B =
      tr (fun a => f (A a i)) (fun b => c * f (B j b)) := by
  rw [mul_add,mul_one,add_mul,← map_mul,ab,map_one,tr]
  congr 1
  apply Matrix.ext
  intro a b
  simp [Matrix.mul_apply,Matrix.single,vecMulVec_apply,ite_and,ite_mul,mul_ite,
    RingHom.mapMatrix_apply,mul_assoc,Matrix.map_apply]

private lemma relativeWordAux (P : Matrix I I (Polynomial R) → Prop) (one : P 1)
    (mul : ∀ A B, P A → P B → P (A*B))
    (trans : ∀ x y z : I → R, z ⬝ᵥ x = 1 → y ⬝ᵥ x = 0 → ∀ d : Polynomial R,
      P (tr (fun i => C (x i)) (fun j => X * d * C (y j))))
    {M : Matrix I I (Polynomial R)} (h : E M) :
    ∀ A : Matrix I I R, E A →
      ∃ N B, P N ∧ E B ∧ C.mapMatrix A * M = N * C.mapMatrix B ∧
        B = A * constantCoeff.mapMatrix M := by
  refine eind (P := fun M => ∀ A : Matrix I I R, E A →
    ∃ N B, P N ∧ E B ∧ C.mapMatrix A * M = N * C.mapMatrix B ∧
      B = A * constantCoeff.mapMatrix M) h ?_ ?_
  · intro A a
    exact ⟨1,A,one,a,by simp,by simp⟩
  intro i j c ne M ih A a
  let b := constantCoeff c
  let T := 1 + Matrix.single i j b
  obtain ⟨N,U,n,g,v,u⟩ := ih (A*T) (emul a (shear ne b))
  obtain ⟨B,_,ab,ba⟩ := einv a
  let d := c.divX
  let V := (C : R →+* Polynomial R).mapMatrix A * (1 + Matrix.single i j (X*d)) * C.mapMatrix B
  have t : P V := by
    unfold V
    rw [trConj A B ab]
    apply trans _ (B j) (B i)
    · have e := congrArg (fun L : Matrix I I R => L i i) ba
      simpa [Matrix.mul_apply,dotProduct] using e
    · have e := congrArg (fun L : Matrix I I R => L j i) ba
      simpa [Matrix.mul_apply,dotProduct,Matrix.one_apply,ne.symm] using e
  have m : (1 + Matrix.single i j c) =
      (1 + Matrix.single i j (X*d)) * C.mapMatrix T := by
    unfold T
    rw [map_add,map_one,singleImage,splitShear ne]
    exact congrArg (fun p => 1 + Matrix.single i j p) (X_mul_divX_add c).symm
  refine ⟨V*N,U,mul _ _ t n,g,?_,?_⟩
  · rw [m,mul_assoc V N,← v]
    unfold V
    simp only [map_mul,mul_assoc,← mul_assoc (C.mapMatrix B) (C.mapMatrix A),
      ← map_mul C.mapMatrix B A,ba,map_one,one_mul]
  · rw [u,map_mul,map_add,map_one,singleImage,mul_assoc]

private lemma relativeWord (P : Matrix I I (Polynomial R) → Prop) (one : P 1)
    (mul : ∀ A B, P A → P B → P (A*B))
    (trans : ∀ x y z : I → R, z ⬝ᵥ x = 1 → y ⬝ᵥ x = 0 → ∀ d : Polynomial R,
      P (tr (fun i => C (x i)) (fun j => X * d * C (y j))))
    {M : Matrix I I (Polynomial R)} (h : E M) (based : constantCoeff.mapMatrix M = 1) :
    P M := by
  obtain ⟨N,B,n,_,v,rfl⟩ := relativeWordAux P one mul trans h 1 eid
  simp [based] at v
  exact v.symm ▸ n

end Relative

section Shift
variable {I R L : Type} [Fintype I] [DecidableEq I] [Ring R] [Ring L]

private def shifted (s : I → Bool) (a : L) (j : I) := if s j then a else 1

private def sh (s : I → Bool) (a b : L) (M : Matrix I I L) :=
  diagonal (shifted s a) * M * diagonal (shifted s b)

private lemma shApply (s : I → Bool) (a b : L) (M : Matrix I I L) (i j : I) :
    sh s a b M i j = shifted s a i * M i j * shifted s b j := by
  rw [sh,mul_diagonal,diagonal_mul]

private lemma shiftDiag (s : I → Bool) {a b : L} (h : a * b = 1) :
    diagonal (shifted s a) * diagonal (shifted s b) = 1 := by
  rw [diagonal_mul_diagonal]
  have e : (fun i => shifted s a i * shifted s b i) = fun _ => (1:L) := by
    funext i
    unfold shifted
    split <;> simp [h]
  rw [e,diagonal_one]

private lemma shOne (s : I → Bool) {a b : L} (h : a * b = 1) :
    sh s a b 1 = 1 := by rw [sh,mul_one,shiftDiag _ h]

private lemma shMul (s : I → Bool) {a b : L} (h : b * a = 1) (A B : Matrix I I L) :
    sh s a b (A*B) = sh s a b A * sh s a b B := by
  unfold sh
  rw [mul_assoc _ (diagonal (shifted s b)),← mul_assoc (diagonal (shifted s b)),
    ← mul_assoc (diagonal (shifted s b)),shiftDiag s h,one_mul]
  simp only [mul_assoc]

private lemma shInv (s : I → Bool) {a b : L} (h : b * a = 1) (M : Matrix I I L) :
    sh s b a (sh s a b M) = M := by
  unfold sh
  rw [← mul_assoc,← mul_assoc,shiftDiag _ h,one_mul,mul_assoc,shiftDiag _ h,mul_one]

private lemma shSwitch (s : I → Bool) {a b : L} (h : a * b = 1)
    (aC : ∀ z, a * z = z * a) (bC : ∀ z, b * z = z * b) (M : Matrix I I L) :
    sh s a b M = sh (fun i => !(s i)) b a M := by
  apply Matrix.ext
  intro i j
  rw [shApply,shApply]
  cases e : s i <;> cases f : s j <;>
    simp [shifted,e,f,aC (M i j),bC (M i j),mul_assoc,h,show b*a=1 from (aC b).symm.trans h]

private lemma shTr (s : I → Bool) {a b : L} (h : a * b = 1) (x y : I → L) :
    sh s a b (tr x y) = tr (fun i => shifted s a i * x i) (fun j => y j * shifted s b j) := by
  rw [tr,sh,mul_add,mul_one,add_mul,shiftDiag s h,tr]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [mul_diagonal,diagonal_mul,vecMulVec_apply,mul_assoc]

private def Side (p : Polynomial R →+* L) (M : Matrix I I L) :=
  ∃ A, E A ∧ p.mapMatrix A = M

private lemma sideOne (p : Polynomial R →+* L) : Side p (1 : Matrix I I L) :=
  ⟨1,eid,map_one _⟩

private lemma sideMul {p : Polynomial R →+* L} {A B : Matrix I I L}
    (a : Side p A) (b : Side p B) : Side p (A*B) := by
  obtain ⟨V,v,rfl⟩ := a
  obtain ⟨W,w,rfl⟩ := b
  exact ⟨_,emul v w,map_mul ..⟩

private lemma shBased (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    (p : Polynomial R →+* L) (b : L) (h : p X * b = 1) (g : b * p X = 1)
    (s : I → Bool) (k : I) (sk : s k = true)
    {M : Matrix I I (Polynomial R)} (e : E M) (o : constantCoeff.mapMatrix M = 1) :
    Side p (sh s (p X) b (p.mapMatrix M)) := by
  refine relativeWord (fun A => Side p (sh s (p X) b (p.mapMatrix A))) ?_ ?_ ?_ e o
  · rw [map_one,shOne _ h]; exact sideOne _
  · intro A B v w
    rw [map_mul,shMul _ g]
    exact sideMul v w
  intro x y z xz xy d
  let r : I → Polynomial R := fun j => if s j then 1 else X
  have u := trScaled n pv x y z xz xy (C : R →+* Polynomial R) d (shifted s X) r X k
    (by simp [shifted,sk]) (by simp [r,sk]) (by intro j; simp [r,shifted]; split <;> simp)
    (fun _ => X_mul)
  refine ⟨_,u,?_⟩
  rw [trMap,trMap,shTr _ h]
  congr 1
  · funext i
    cases si : s i <;> simp only [shifted,si,ite_true,Bool.false_eq_true,ite_false,map_mul,map_one]
  · funext j
    have t : X * d * C (y j) = d * C (y j) * X := by rw [mul_assoc,X_mul]
    rw [t,map_mul,map_mul,map_mul,map_mul]
    cases sj : s j <;> simp [r,shifted,sj,mul_assoc,h]

end Shift

section Gauss
variable {I R L : Type} [Fintype I] [DecidableEq I] [Ring R] [Ring L]

private def rowStep (k : I) (v : I → R) := tr (Pi.single k 1) v
private def colStep (k : I) (v : I → R) := tr v (Pi.single k 1)

private lemma rowCancel (k : I) {v : I → R} (h : v k = 0) :
    rowStep k (-v) * rowStep k v = 1 := by
  rw [rowStep,rowStep,tradd _ _ _ (by simp [h]),neg_add_cancel]
  simp [tr]

private lemma colCancel (k : I) {v : I → R} (h : v k = 0) :
    colStep k (-v) * colStep k v = 1 := by
  simp only [colStep,tr,mul_add,add_mul,one_mul,mul_one,neg_mul,vecMulVec_mul_vecMulVec,
    single_dotProduct,h,mul_zero,zero_smul,vecMulVec_zero,add_zero,neg_vecMulVec]
  abel

private lemma rowEntry (k : I) (v : I → R) (M : Matrix I I R) (j : I) :
    (rowStep k v * M) k j = M k j + v ⬝ᵥ (fun i => M i j) := by
  rw [rowStep,tr,add_mul,one_mul,vecMulVec_mul]
  simp [vecMulVec_apply,vecMul,Matrix.col,Matrix.row,dotProduct]

private lemma colEntry (k : I) (v : I → R) (M : Matrix I I R) (i j : I) :
    (colStep k v * M) i j = M i j + v i * M k j := by
  rw [colStep,tr,add_mul,one_mul,vecMulVec_mul]
  simp [vecMulVec_apply,vecMul,Matrix.col,Matrix.row,dotProduct]

private def Up (k : I) (A : Matrix I I R) :=
  E A ∧ IsUnit (A k k) ∧ ∀ i, i ≠ k → A i k = 0

private lemma upRow (k : I) {v : I → R} (h : v k = 0) :
    Up k (rowStep k v) := by
  refine ⟨trRow _ _ h,?_,?_⟩
  · simp [rowStep,tr,vecMulVec_apply,h]
  · intro i hi
    simp [rowStep,tr,vecMulVec_apply,h,Matrix.one_apply,hi]

private lemma clearPivot (k : I) {A : Matrix I I R} (e : E A) (h : IsUnit (A k k)) :
    ∃ v : I → R, v k = 0 ∧ Up k (colStep k v * A) := by
  let v : I → R := fun i => if i = k then 0 else -(A i k * (↑h.unit⁻¹ : R))
  have z : v k = 0 := by simp [v]
  refine ⟨v,z,emul (trCol _ _ z) e,?_,?_⟩
  · rw [colEntry,z,zero_mul,add_zero]; exact h
  · intro i hi
    rw [colEntry]
    have t : (↑h.unit⁻¹ : R) * A k k = 1 := h.unit.inv_val
    simp [v,hi,mul_assoc,t]

private lemma gaussThree (pv : Pivot R I) (k : I) {A : Matrix I I R} (e : E A) :
    ∃ U v W, Up k U ∧ v k = (0:R) ∧ Up k W ∧ A = U * colStep k v * W := by
  obtain ⟨B,_,_,b⟩ := einv e
  obtain ⟨w,hw,h⟩ := pv (fun i => A i k) (B k) (by
    simpa [dotProduct,Matrix.mul_apply] using congrArg (fun T : Matrix I I R => T k k) b) k
  have g : IsUnit ((rowStep k w * A) k k) := by rwa [rowEntry]
  obtain ⟨v,hv,u⟩ := clearPivot (A := rowStep k w * A) k (emul (trRow k w hw) e) g
  refine ⟨_, -v,_,upRow k (show (-w) k = 0 by simp [hw]),by simp [hv],u,?_⟩
  rw [mul_assoc,← mul_assoc (colStep k (-v)),colCancel k hv,one_mul,← mul_assoc,rowCancel k hw,one_mul]

private lemma gaussTwo (k : I) {A : Matrix I I R} (e : E A)
    (B : Matrix I I R) (g : E B) (h : B * A = 1) (h' : A * B = 1) (u : IsUnit (B k k)) :
    ∃ U v, Up k U ∧ v k = (0:R) ∧ A = U * colStep k v := by
  obtain ⟨v,hv,t⟩ := clearPivot k g u
  let C' := A * colStep k (-v)
  have z : C' * (colStep k v * B) = 1 := by
    unfold C'
    rw [mul_assoc,← mul_assoc (colStep k (-v)),colCancel k hv,one_mul,h']
  have a (i : I) : C' i k * (colStep k v * B) k k = if i = k then 1 else 0 := by
    have r := congrArg (fun T : Matrix I I R => T i k) z
    rw [Matrix.mul_apply,Finset.sum_eq_single k,Matrix.one_apply] at r
    · exact r
    · intro j _ hj
      rw [t.2.2 j hj,mul_zero]
    · simp
  refine ⟨C',v,⟨emul e (trCol k (-v) (by simp [hv])),?_,?_⟩,hv,?_⟩
  · have r := a k
    rw [if_pos rfl] at r
    let d := t.2.1.unit
    have eq : C' k k = (↑d⁻¹ : R) := calc
      C' k k = C' k k * (d.val * (↑d⁻¹ : R)) := by rw [Units.mul_inv,mul_one]
      _ = _ := by rw [← mul_assoc,show C' k k * d.val = 1 from r,one_mul]
    rw [eq]
    exact Units.isUnit _
  · intro i ne
    apply t.2.1.mul_right_cancel
    rw [a,if_neg ne,zero_mul]
  · unfold C'
    rw [mul_assoc,colCancel k hv,mul_one]

end Gauss

section Boundaries
variable {I R L : Type} [Fintype I] [DecidableEq I] [Ring R] [Ring L]
  {p q : Polynomial R →+* L} {A B : Matrix I I L} {a b : Matrix I I R}

private def AtEnd (p : Polynomial R →+* L) (A : Matrix I I L) (a : Matrix I I R) :=
  ∃ V, E V ∧ p.mapMatrix V = A ∧ constantCoeff.mapMatrix V = a

private lemma atSide (h : AtEnd p A a) : Side p A := by
  obtain ⟨V,e,v,_⟩ := h
  exact ⟨V,e,v⟩

private lemma atE (h : AtEnd p A a) : E a := by
  obtain ⟨V,e,_,rfl⟩ := h
  exact emap _ e

private lemma atExists (h : Side p A) : ∃ a, AtEnd p A a := by
  obtain ⟨V,e,rfl⟩ := h
  exact ⟨_,V,e,rfl,rfl⟩

private lemma atMul (x : AtEnd p A a) (y : AtEnd p B b) : AtEnd p (A*B) (a*b) := by
  obtain ⟨V,v,rfl,rfl⟩ := x
  obtain ⟨W,w,rfl,rfl⟩ := y
  exact ⟨_,emul v w,map_mul ..,map_mul ..⟩

private lemma atConst (p : Polynomial R →+* L) (e : E a) : AtEnd p ((p.comp C).mapMatrix a) a :=
  ⟨_,emap C e,rfl,Matrix.ext fun i j => coeff_C_zero⟩

private lemma atSwap (eq : p.comp C = q.comp C) (x : AtEnd p A a) (y : AtEnd q B b)
    {u v : Matrix I I R} (h : a*b = u*v) (e : E u) :
    ∃ M N, AtEnd p M u ∧ AtEnd q N v ∧ A*B = M*N := by
  obtain ⟨a',ea,aa,aa'⟩ := einv (atE x)
  obtain ⟨u',eu,uu,uu'⟩ := einv e
  have c := atMul x (atConst p (emul ea e))
  have d := atMul (atConst q (emul eu (atE x))) y
  rw [← mul_assoc,aa,one_mul] at c
  rw [mul_assoc,h,← mul_assoc,uu',one_mul] at d
  refine ⟨_,_,c,d,?_⟩
  rw [eq,mul_assoc,← mul_assoc ((q.comp C).mapMatrix _),← map_mul,
    mul_assoc a',← mul_assoc u,uu,one_mul,aa',map_one,one_mul]

private lemma sideInv (x : Side p A) : ∃ B, Side p B ∧ A * B = 1 ∧ B * A = 1 := by
  obtain ⟨V,v,rfl⟩ := x
  obtain ⟨W,w,g,h⟩ := einv v
  exact ⟨_,⟨_,w,rfl⟩,by rw [← map_mul,g,map_one],by rw [← map_mul,h,map_one]⟩

private lemma atExtract (x : AtEnd p A a) :
    ∃ M, AtEnd p M 1 ∧ A = (p.comp C).mapMatrix a * M := by
  obtain ⟨b,v,l,r⟩ := einv (atE x)
  refine ⟨_,r ▸ atMul (atConst p v) x,?_⟩
  rw [← mul_assoc,← map_mul,l,map_one,one_mul]

private lemma shSide (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    (t : L) (h : p X * t = 1) (g : t * p X = 1)
    (s : I → Bool) (k : I) (sk : s k = true)
    (x : AtEnd p A a) (d : Side p (sh s (p X) t ((p.comp C).mapMatrix a))) :
    Side p (sh s (p X) t A) := by
  obtain ⟨N,⟨M,e,rfl,o⟩,rfl⟩ := atExtract x
  rw [shMul _ g]
  exact sideMul d (shBased n pv p t h g s k sk e o)

private def pick (k : I) (j : I) := decide (j = k)

private lemma shUp {k : I} (x : Up k a) (p : Polynomial R →+* L)
    (t : L) (h : p X * t = 1) :
    Side p (sh (pick k) (p X) t ((p.comp C).mapMatrix a)) := by
  let d := (↑x.2.1.unit⁻¹ : R)
  have u : a k k * d = 1 := x.2.1.unit.val_inv
  let v := fun j => if j = k then 0 else C d * (X*C (a k j) - C (a k j))
  have f : v k = 0 := by simp [v]
  refine ⟨_,emul (emap C x.1) (trRow k v f),?_⟩
  rw [map_mul,trMap]
  change (p.comp C).mapMatrix a * tr _ _ = _
  rw [tr,mul_add,mul_one,mul_vecMulVec]
  have e : (fun i => p ((Pi.single k 1 : I → Polynomial R) i)) = Pi.single k 1 := by
    ext i
    by_cases w : i = k <;> simp [w]
  rw [e,mulVec_single_one]
  apply Matrix.ext
  intro i j
  rw [shApply,Matrix.add_apply,vecMulVec_apply]
  change p (C (a i j)) + p (C (a i k)) * p (v j) =
    _ * p (C (a i j)) * _
  by_cases hi : i = k
  · subst i
    by_cases hj : j = k
    · subst j
      have e : p X * p (C (a k k)) = p (C (a k k)) * p X := by
        rw [← map_mul,← map_mul,X_mul]
      simp only [shifted,pick,decide_true,ite_true,f,map_zero,mul_zero,add_zero,e,mul_assoc,h,mul_one]
    · have t' : p (C (a k k)) * p (C d) = 1 := by rw [← map_mul,← map_mul,u,map_one,map_one]
      simp only [v,if_neg hj,shifted,pick,decide_true,ite_true,decide_eq_true_eq,
        map_mul,map_sub,← mul_assoc,t',one_mul,mul_one]
      abel
  · by_cases hj : j = k <;> simp [x.2.2 i hi,hi,hj,shifted,pick]

private lemma shCol {k : I} {v : I → R} (z : v k = 0) (q : Polynomial R →+* L)
    (t : L) (h : t * q X = 1) :
    Side q (sh (pick k) t (q X) ((q.comp C).mapMatrix (colStep k v))) := by
  let w := fun i => C (v i) * X
  have g : w k = 0 := by simp [w,z]
  refine ⟨_,trCol k w g,?_⟩
  rw [colStep,trMap,trMap,shTr _ h]
  apply Matrix.ext
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [tr,vecMulVec_apply,shifted,pick,w,hi,hj,z,RingHom.comp_apply]

end Boundaries

section Tri
variable {I R L : Type} [Fintype I] [DecidableEq I] [Ring R] [Ring L]
  {p q : Polynomial R →+* L} {A B : Matrix I I L} {a : Matrix I I R}

private structure Frame (p q : Polynomial R →+* L) : Prop where
  same : p.comp C = q.comp C
  inv : p X * q X = 1
  inv' : q X * p X = 1
  cen : ∀ z, p X * z = z * p X
  cen' : ∀ z, q X * z = z * q X
  den : ∀ x : L, ∃ n : ℕ, ∃ y : Polynomial R, x * p X ^ n = p y

private def Triple (p q : Polynomial R →+* L) (M : Matrix I I L) : Prop :=
  ∃ A B D, Side p A ∧ Side q B ∧ Side p D ∧ M = A * B * D

private lemma tripleLeft (x : Side p A) (b : Triple p q B) : Triple p q (A * B) := by
  obtain ⟨U,V,W,u,v,w,rfl⟩ := b
  exact ⟨_,_,_,sideMul x u,v,w,by simp only [mul_assoc]⟩

private lemma shAtUp (s : Frame p q) (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    (k : I) (a' : AtEnd p A a) (u : Up k a) :
    Side p (sh (pick k) (p X) (q X) A) :=
  shSide n pv (q X) s.inv s.inv' (pick k) k (by simp [pick]) a' (shUp u p (q X) s.inv)

private lemma shAtCol (s : Frame p q) (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    (k : I) {v : I → R} (a' : AtEnd q A (colStep k v)) (z : v k = 0) :
    Side q (sh (pick k) (p X) (q X) A) := by
  obtain ⟨j,hj,_⟩ := spare n k k
  rw [shSwitch _ s.inv s.cen s.cen']
  apply shSide n pv (p X) s.inv' s.inv _ j (by simp [pick,hj]) a'
  rw [← shSwitch _ s.inv s.cen s.cen']
  exact shCol z q (p X) s.inv

private lemma tripleShift (s : Frame p q) (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    (k : I) (e : Triple p q A) :
    Triple p q (sh (pick k) (p X) (q X) A) := by
  obtain ⟨U,V,W,u,v,w,rfl⟩ := e
  obtain ⟨a,ha⟩ := atExists u
  obtain ⟨b,hb⟩ := atExists v
  obtain ⟨c,hc⟩ := atExists w
  obtain ⟨d,t,f,hd,ht,hf,abc⟩ := gaussThree pv k (emul (emul (atE ha) (atE hb)) (atE hc))
  obtain ⟨a',a'e,aa,aa'⟩ := einv hd.1
  have aux : a * b = d * (a' * (a * b)) := by rw [← mul_assoc,aa,one_mul]
  obtain ⟨U',V',u',v',r⟩ := atSwap s.same ha hb aux hd.1
  have aux' : a' * (a * b) * c = colStep k t * f := by
    rw [mul_assoc a',abc,← mul_assoc,← mul_assoc,aa',one_mul]
  obtain ⟨V'',W',v'',w',y⟩ := atSwap s.same.symm v' hc aux' (trCol _ _ ht)
  rw [r,mul_assoc,y,← mul_assoc,shMul _ s.inv',shMul _ s.inv']
  exact ⟨_,_,_,shAtUp s n pv k u' hd,shAtCol s n pv k v'' ht,shAtUp s n pv k w' hf,rfl⟩

private lemma shSingle (s : I → Bool) {a b : L} (h : a*b = 1) (i j : I) (c : L) :
    sh s a b (1+Matrix.single i j c) =
      1 + Matrix.single i j (shifted s a i * c * shifted s b j) := by
  unfold sh
  rw [mul_add,mul_one,add_mul,shiftDiag _ h]
  congr 1
  apply Matrix.ext
  intro x y
  rw [mul_diagonal,diagonal_mul]
  by_cases hi : i = x <;> by_cases hj : j = y <;> simp [Matrix.single,hi,hj]

private structure PreservesShears (F : Matrix I I L → Matrix I I L) : Prop where
  one : F 1 = 1
  mul : ∀ A B, F (A*B) = F A * F B
  onShear : ∀ i j : I, ∀ c : L, ∃ d : L, F (1+Matrix.single i j c) = 1+Matrix.single i j d

private lemma presId : PreservesShears (id : Matrix I I L → Matrix I I L) :=
  ⟨rfl,fun _ _ => rfl,fun i j c => ⟨c,rfl⟩⟩

private lemma presComp {F G : Matrix I I L → Matrix I I L}
    (f : PreservesShears F) (g : PreservesShears G) : PreservesShears (F ∘ G) := by
  refine ⟨by simp [g.one,f.one],fun A B => by simp [g.mul,f.mul],?_⟩
  intro i j c
  obtain ⟨a,h⟩ := g.onShear i j c
  simp only [Function.comp_apply,h]
  exact f.onShear i j a

private def Universal (p q : Polynomial R →+* L) (M : Matrix I I L) : Prop :=
  ∀ F : Matrix I I L → Matrix I I L, PreservesShears F → Triple p q (F M)

private lemma tripleInsert (s : Frame p q) (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    {i j : I} (ne : i ≠ j) (m : ℕ) (c : L) (d : Polynomial R) (h : c * p X ^ m = p d)
    (B : Matrix I I L) (b : Universal p q B) : Triple p q ((1+Matrix.single i j c)*B) := by
  induction m generalizing c B with
  | zero =>
    simp only [pow_zero,mul_one] at h
    apply tripleLeft _ (b id presId)
    exact ⟨_,shear ne d,by rw [map_add,map_one,singleImage,h]⟩
  | succ m ih =>
    let F := sh (pick j) (q X) (p X)
    have g : PreservesShears F :=
      ⟨shOne _ s.inv',shMul _ s.inv,fun i k x => ⟨_,shSingle _ s.inv' i k x⟩⟩
    have u : Universal p q (F B) := fun G a => b _ (presComp a g)
    have w := ih (c * p X) (by rw [mul_assoc,← pow_succ',h]) (F B) u
    have t := tripleShift s n pv j w
    unfold F at t
    rw [shMul _ s.inv',shSingle _ s.inv,shInv _ s.inv] at t
    simpa [shifted,pick,ne,mul_assoc,s.inv] using t

private lemma tripleOfE (s : Frame p q) (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    (a : E A) : Triple p q A := by
  have e : Universal p q A := by
    refine eind a ?_ ?_
    · intro F g
      exact ⟨1,1,1,sideOne _,sideOne _,sideOne _,by rw [g.one,one_mul,one_mul]⟩
    intro i j c ne B b F f
    obtain ⟨d,h⟩ := f.onShear i j c
    rw [f.mul,h]
    obtain ⟨k,u,t⟩ := s.den d
    exact tripleInsert s n pv ne k d u t _ (fun G g => b _ (presComp g f))
  exact e id presId

end Tri

section Residue
variable {I R L K : Type} [Fintype I] [DecidableEq I] [Ring R] [Ring L] [Ring K]
  {p q : Polynomial R →+* L} {f : L →+* K} {A B : Matrix I I L} {a b : Matrix I I R}

private def Separate (p q : Polynomial R →+* L) (f : L →+* K) :=
  ∀ x y : Polynomial R, f (p x) = f (q y) → f (q y) = f (q (C (constantCoeff y))) ∧
    f (p x) = f (p (C (constantCoeff x)))

private structure Reduction (p q : Polynomial R →+* L) (f : L →+* K) : Prop where
  frame : Frame p q
  cut : Separate p q f
  unit : ∀ r : R, f (p (C r)) = 1 → IsUnit r

private lemma sepMat (s : Separate p q f) (x : AtEnd p A a) (y : AtEnd q B b)
    (e : f.mapMatrix A = f.mapMatrix B) :
    f.mapMatrix B = f.mapMatrix ((q.comp C).mapMatrix b) ∧
    f.mapMatrix A = f.mapMatrix ((p.comp C).mapMatrix a) := by
  obtain ⟨U,u,rfl,rfl⟩ := x
  obtain ⟨V,v,rfl,rfl⟩ := y
  have w (i j) := s (U i j) (V i j) (congrArg (fun T : Matrix I I K => T i j) e)
  exact ⟨Matrix.ext fun i j => (w i j).1,Matrix.ext fun i j => (w i j).2⟩

private lemma atUnit (p : Polynomial R →+* L) :
    AtEnd p (1 : Matrix I I L) 1 := ⟨1,eid,map_one _,map_one _⟩

private lemma atResidue (s : Separate p q f) (x : AtEnd p A a)
    (y : AtEnd q B b) (e : f.mapMatrix (A*B) = 1) :
    f.mapMatrix A = f.mapMatrix ((p.comp C).mapMatrix a) ∧
    f.mapMatrix B = f.mapMatrix ((q.comp C).mapMatrix b) := by
  rw [map_mul] at e
  obtain ⟨V,v,l,r⟩ := sideInv (atSide y)
  obtain ⟨d,hd⟩ := atExists v
  have eq : f.mapMatrix A = f.mapMatrix V := by
    calc
      _ = f.mapMatrix A * f.mapMatrix (B*V) := by rw [l,map_one,mul_one]
      _ = _ := by rw [map_mul,← mul_assoc,e,one_mul]
  obtain ⟨t,u⟩ := sepMat s x hd eq
  obtain ⟨U,u',g,h⟩ := sideInv (atSide x)
  obtain ⟨c,hc⟩ := atExists u'
  have eq' : f.mapMatrix U = f.mapMatrix B := by
    calc
      _ = f.mapMatrix U * (f.mapMatrix A * f.mapMatrix B) := by rw [e,mul_one]
      _ = _ := by rw [← mul_assoc,← map_mul,h,map_one,one_mul]
  exact ⟨u,(sepMat s hc y eq').1⟩

private def PairWord (p q : Polynomial R →+* L) (f : L →+* K) (M : Matrix I I L) :=
  ∃ A B, Side p A ∧ Side q B ∧ f.mapMatrix B = 1 ∧ M = A * B

private lemma pairLeft (x : Side p A) (y : PairWord p q f B) :
    PairWord p q f (A*B) := by
  obtain ⟨U,V,u,v,e,rfl⟩ := y
  exact ⟨_,_,sideMul x u,v,e,(mul_assoc ..).symm⟩

private lemma pairNear (s : Reduction p q f) (x : Side p A) (y : Side q B)
    (e : f.mapMatrix (A*B) = 1) : PairWord p q f (A*B) := by
  obtain ⟨a,ha⟩ := atExists x
  obtain ⟨b,hb⟩ := atExists y
  have h := (atResidue s.cut ha hb e).2
  obtain ⟨V,hv,rfl⟩ := atExtract hb
  have g : f.mapMatrix V = 1 := by
    rw [map_mul] at h
    apply ((eunit (atE hb)).map (q.comp C).mapMatrix |>.map f.mapMatrix).mul_left_cancel
    rwa [mul_one]

  have d : Side p ((q.comp C).mapMatrix b) := by
    rw [← s.frame.same]
    exact atSide (atConst _ (atE hb))
  exact ⟨_,_,sideMul x d,atSide hv,g,(mul_assoc ..).symm⟩

private lemma shMap (s : I → Bool) (a b : L) (f : L →+* K) (A : Matrix I I L) :
    f.mapMatrix (sh s a b A) = sh s (f a) (f b) (f.mapMatrix A) := by
  apply Matrix.ext
  intro i j
  change f (sh s a b A i j) = _
  rw [shApply,shApply,map_mul,map_mul]
  simp only [shifted,apply_ite f,map_one,RingHom.mapMatrix_apply,Matrix.map_apply]

private lemma nearShift (s : Reduction p q f) (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    (k : I) (x : Side p A) (y : Side q B) (e : f.mapMatrix (A*B) = 1) :
    PairWord p q f (sh (pick k) (p X) (q X) (A * B)) := by
  obtain ⟨a,ha⟩ := atExists x
  obtain ⟨b,hb⟩ := atExists y
  obtain ⟨r,t⟩ := atResidue s.cut ha hb e
  have c : f.mapMatrix ((p.comp C).mapMatrix (a * b)) = 1 := by
    rw [map_mul,map_mul,← r,s.frame.same,← t,← map_mul,e]
  obtain ⟨W,w,l,h⟩ := einv (emul (atE ha) (atE hb))
  have hW : f.mapMatrix ((p.comp C).mapMatrix W) = 1 := by
    have z := congrArg (fun T => f.mapMatrix ((p.comp C).mapMatrix T)) h
    rwa [map_mul,map_mul,c,mul_one,map_one,map_one] at z
  have u : IsUnit (W k k) := s.unit _ (by
    have z := congrArg (fun T : Matrix I I K => T k k) hW
    simpa using z)
  obtain ⟨U,v,i,j,z⟩ := gaussTwo k (emul (atE ha) (atE hb)) W w h l u
  obtain ⟨M,N,m,d,eq⟩ := atSwap s.frame.same ha hb z i.1
  have near : f.mapMatrix (sh (pick k) (p X) (q X) (A*B)) = 1 := by
    rw [shMap,e,shOne _ (by rw [← map_mul,s.frame.inv,map_one])]
  rw [eq,shMul _ s.frame.inv'] at near ⊢
  exact pairNear s (shAtUp s.frame n pv k m i) (shAtCol s.frame n pv k d j) near

end Residue

section SplitWord
variable {I R L K : Type} [Fintype I] [DecidableEq I] [Ring R] [Ring L] [Ring K]
  {p q : Polynomial R →+* L} {f : L →+* K} {A B : Matrix I I L}

private lemma slideOne (s : Reduction p q f) (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    {i j : I} (ne : i ≠ j) (d : R) (m : ℕ)
    (B : Matrix I I L) (y : Side q B) (e : f.mapMatrix B = 1) :
    PairWord p q f (B * (1 + Matrix.single i j (p (X^m * C d)))) := by
  induction m generalizing B with
  | zero =>
    rw [pow_zero,one_mul]
    let H : Matrix I I R := 1 + Matrix.single i j d
    obtain ⟨W,w,l,r⟩ := einv (shear ne d)
    let V := (p.comp C).mapMatrix H
    let U := (p.comp C).mapMatrix W
    have h : Side p V := atSide (atConst _ (shear ne d))
    have k : Side q V := by unfold V; rw [s.frame.same]; exact atSide (atConst _ (shear ne d))
    have u : Side q U := by unfold U; rw [s.frame.same]; exact atSide (atConst _ w)
    have vu : V*U = 1 := by unfold V U H; rw [← map_mul,l,map_one]
    have uv : U*V = 1 := by unfold V U H; rw [← map_mul,r,map_one]
    have eq : V = 1 + Matrix.single i j (p (C d)) := by
      unfold V H
      rw [map_add,map_one,singleImage]
      all_goals rfl
    rw [← eq]
    exact ⟨_,_,h,sideMul (sideMul u y) k,
      by rw [map_mul,map_mul,e,mul_one,← map_mul,uv,map_one],
      by rw [← mul_assoc,← mul_assoc,vu,one_mul]⟩
  | succ m ih =>
    obtain ⟨b,hb⟩ := atExists y
    have cb : f.mapMatrix ((q.comp C).mapMatrix b) = 1 := by
      have t := (sepMat s.cut (atUnit p) hb (by rw [map_one,e])).1
      exact t.symm.trans e
    obtain ⟨B₀,h₀,rfl⟩ := atExtract hb
    have h : f.mapMatrix B₀ = 1 := by rwa [map_mul,cb,one_mul] at e
    let F := sh (pick i) (q X) (p X)
    have fy : Side q (F B₀) := by
      obtain ⟨M,g,rfl,o⟩ := h₀
      exact shBased n pv q (p X) s.frame.inv' s.frame.inv (pick i) i (by simp [pick]) g o
    have fe : f.mapMatrix (F B₀) = 1 := by
      unfold F
      rw [shMap,h,shOne _ (by rw [← map_mul,s.frame.inv',map_one])]
    let c := p (X^m * C d)
    let T := 1 + Matrix.single i j c
    obtain ⟨P,Q,u,v,q0,t⟩ := ih _ fy fe
    change F B₀ * T = P * Q at t
    have tp : Side p T := ⟨_,shear ne _,by rw [map_add,map_one,singleImage] <;> rfl⟩
    obtain ⟨Z,k,tz,zt⟩ := sideInv tp
    have l : Z * P * Q = Z * (F B₀ * T) := by rw [mul_assoc,t]
    have g : f.mapMatrix (Z * P * Q) = 1 := by
      rw [l,map_mul,map_mul,fe,one_mul,← map_mul,zt,map_one]
    have a := nearShift s n pv i (sideMul k u) v g
    let G := sh (pick i) (p X) (q X)
    have tg : G T = 1 + Matrix.single i j (p (X^(m+1) * C d)) := by
      unfold G T c
      rw [shSingle _ s.frame.inv,pow_succ',mul_assoc,map_mul]
      simp only [shifted,pick,decide_eq_true_eq,ite_true,if_neg ne.symm,mul_one,map_mul,mul_assoc]
    have b' : Side p (G T) := by
      rw [tg]
      exact ⟨_,shear ne _,by rw [map_add,map_one,singleImage]⟩
    have b'' := pairLeft b' a
    have e' : G T * G (Z * P * Q) = B₀ * G T := by
      unfold G
      rw [l,← shMul _ s.frame.inv',← mul_assoc T,tz,one_mul,shMul _ s.frame.inv']
      unfold F
      rw [shInv _ s.frame.inv]
    change PairWord p q f (G T * G (Z * P * Q)) at b''
    rw [e',tg] at b''
    rw [mul_assoc]
    apply pairLeft _ b''
    rw [← s.frame.same]
    exact atSide (atConst _ (atE hb))

private lemma slidePoly (s : Reduction p q f) (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    {i j : I} (ne : i ≠ j) (d : Polynomial R)
    (B : Matrix I I L) (y : Side q B) (e : f.mapMatrix B = 1) :
    PairWord p q f (B * (1 + Matrix.single i j (p d))) := by
  induction d using Polynomial.induction_on' generalizing B with
  | monomial m d =>
    rw [← C_mul_X_pow_eq_monomial,← X_pow_mul]
    exact slideOne s n pv ne d m B y e
  | add c d a b =>
    rw [map_add,← splitShear ne,← mul_assoc]
    obtain ⟨U,V,u,v,r,t⟩ := a B y e
    rw [t,mul_assoc]
    exact pairLeft u (b V v r)

private lemma slideWord (s : Reduction p q f) (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    (x : Side p A) (y : Side q B) (e : f.mapMatrix B = 1) :
    PairWord p q f (B * A) := by
  obtain ⟨M,v,rfl⟩ := x
  revert B
  refine eind (P := fun M => ∀ {B : Matrix I I L}, Side q B → f.mapMatrix B = 1 →
    PairWord p q f (B * p.mapMatrix M)) v ?_ ?_
  · intro B b g
    exact ⟨1,B,sideOne _,b,g,by rw [map_one,mul_one,one_mul]⟩
  intro i j c ne M ih B b g
  rw [map_mul,map_add,map_one,singleImage,← mul_assoc]
  obtain ⟨U,V,u,w,r,t⟩ := slidePoly s n pv ne c B b g
  rw [t,mul_assoc]
  exact pairLeft u (ih w r)

private lemma splitWord (s : Reduction p q f) (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    (a : E A) (e : f.mapMatrix A = 1) : PairWord p q f A := by
  obtain ⟨U,V,W,u,v,w,rfl⟩ := tripleOfE s.frame n pv a
  obtain ⟨U',u',_,l⟩ := sideInv u
  obtain ⟨W',w',r,_⟩ := sideInv w
  have t : U' * (U*V*W) * W' = V := by rw [← mul_assoc,← mul_assoc,l,one_mul,mul_assoc,r,mul_one]
  have eq : f.mapMatrix (U'*W') = f.mapMatrix V := by
    have h := congrArg f.mapMatrix t
    rwa [map_mul,map_mul,e,mul_one,← map_mul] at h
  obtain ⟨b,hb⟩ := atExists v
  obtain ⟨a,ha⟩ := atExists (sideMul u' w')
  have cut := (sepMat s.cut ha hb eq).1
  obtain ⟨V₀,hv,rfl⟩ := atExtract hb
  have near : f.mapMatrix V₀ = 1 := by
    rw [map_mul] at cut
    apply (((eunit (atE hb)).map (q.comp C).mapMatrix).map f.mapMatrix).mul_left_cancel
    rwa [mul_one]
  have c : Side p ((q.comp C).mapMatrix b) := by
    rw [← s.frame.same]
    exact atSide (atConst _ (atE hb))
  rw [← mul_assoc,mul_assoc]
  exact pairLeft (sideMul u c) (slideWord s n pv w (atSide hv) near)

end SplitWord

section Descend
variable {I R L K : Type} [Fintype I] [DecidableEq I] [Ring R] [Ring L] [Ring K]
  {p q : Polynomial R →+* L} {f : L →+* K} {A B : Matrix I I (Polynomial R)}

private lemma separatePoly (s : Separate p q (RingHom.id L)) (inj : Function.Injective p)
    (a : IsUnit A) (b : IsUnit B) (o : constantCoeff.mapMatrix A = 1)
    (g : PairWord p q f (p.mapMatrix A * q.mapMatrix B)) : E A := by
  obtain ⟨_,_,⟨U,u,rfl⟩,⟨V,v,rfl⟩,_,eq⟩ := g
  obtain ⟨W,w,l,r⟩ := einv u
  obtain ⟨N,t,m⟩ := isUnit_iff_exists.mp b
  have h : p.mapMatrix (W*A) = q.mapMatrix (V*N) := by
    have k := congrArg (fun X => p.mapMatrix W * X * q.mapMatrix N) eq
    rw [mul_assoc, mul_assoc (p.mapMatrix A),← map_mul,t,map_one,mul_one,
      ← mul_assoc (p.mapMatrix W),← map_mul p.mapMatrix W U,r,map_one,one_mul] at k
    rwa [map_mul,map_mul]
  have z : W*A = C.mapMatrix (constantCoeff.mapMatrix (W*A)) := by
    apply Matrix.ext
    intro i j
    apply inj
    exact (s _ _ (congrArg (fun Z : Matrix I I L => Z i j) h)).2
  rw [map_mul,o,mul_one] at z
  have e := emul u (emap C (emap constantCoeff w))
  rwa [← z,← mul_assoc,l,one_mul] at e

private lemma glueSimple (s : Reduction p q f)
    (cut : Separate p q (RingHom.id L)) (inj : Function.Injective p)
    (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    (a : IsUnit A) (b : IsUnit B) (o : constantCoeff.mapMatrix A = 1)
    (r : f.mapMatrix (p.mapMatrix A) = 1) (t : f.mapMatrix (q.mapMatrix B) = 1)
    (w : E (p.mapMatrix A * q.mapMatrix B)) : E A :=
  separatePoly cut inj a b o (splitWord s n pv w (by rw [map_mul,r,t,one_mul]))

private lemma glueLocal (s : Reduction p q f)
    (cut : Separate p q (RingHom.id L)) (inj : Function.Injective p)
    (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    (a : IsUnit A) (b : IsUnit B) (o : constantCoeff.mapMatrix A = 1)
    (u : ∃ U, E U ∧ constantCoeff.mapMatrix U = 1 ∧
      f.mapMatrix (p.mapMatrix (U*A)) = 1)
    (v : ∃ V, E V ∧ f.mapMatrix (q.mapMatrix (B*V)) = 1)
    (w : E (p.mapMatrix A * q.mapMatrix B)) : E A := by
  obtain ⟨U,eu,h,r⟩ := u
  obtain ⟨V,ev,t⟩ := v
  have w' : E (p.mapMatrix (U*A) * q.mapMatrix (B*V)) := by
    rw [map_mul,map_mul,mul_assoc,← mul_assoc (p.mapMatrix A)]
    exact emul (emap p eu) (emul w (emap q ev))
  have g := glueSimple s cut inj n pv ((eunit eu).mul a) (b.mul (eunit ev))
    (by rw [map_mul,h,o,one_mul]) r t w'
  obtain ⟨U',e',_,l⟩ := einv eu
  have z := emul e' g
  rwa [← mul_assoc,l,one_mul] at z

end Descend

section ChartLines
variable {R S : Type} [Ring R] [Ring S]

private lemma putConst (k : ℤ) (r : R) : putT R k (C r) = LaurentPolynomial.C r :=
  Polynomial.eval₂_C _ _

private lemma putX (k : ℤ) : putT R k X = LaurentPolynomial.T k :=
  Polynomial.eval₂_X _ _

private lemma putTerm (k : ℤ) (r : R) (n : ℕ) :
    putT R k (Polynomial.monomial n r) = AddMonoidAlgebra.single ((n:ℤ)*k) r := by
  rw [← C_mul_X_pow_eq_monomial,map_mul,putConst,map_pow,putX,LaurentPolynomial.T_pow,
    LaurentPolynomial.single_eq_C_mul_T]

private lemma putCoeff (p : Polynomial R) (k : ℤ) (h : k ≠ 0) (j : ℕ) :
    (putT R k p).coeff ((j:ℤ)*k) = p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add u v a b => rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_add,a,b]
  | monomial n r =>
    rw [putTerm,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,coeff_monomial]
    simp [mul_left_inj' h,eq_comm]

private lemma putNo (p : Polynomial R) (k : ℤ) (h : k ≠ 0) (j : ℕ) (a : j ≠ 0) :
    (putT R k p).coeff (-((j:ℤ)*k)) = 0 := by
  induction p using Polynomial.induction_on' with
  | add u v x y => rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,x,y,zero_add]
  | monomial n r =>
    rw [putTerm,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_neg]
    rw [← neg_mul,mul_left_inj' h]
    omega

private lemma putInjective (R : Type) [Ring R] (k : ℤ) (h : k ≠ 0) :
    Function.Injective (putT R k) := by
  intro x y a
  ext j
  rw [← putCoeff x k h,a,putCoeff y k h]

private lemma cutOne (x y : Polynomial R) (k : ℤ) (h : k ≠ 0)
    (e : putT R k x = putT R (-k) y) : x = C (constantCoeff x) := by
  ext j
  by_cases a : j = 0
  · subst j; exact (coeff_C_zero).symm
  rw [coeff_C_of_ne_zero a,← putCoeff x k h,e]
  simpa using putNo y (-k) (neg_ne_zero.mpr h) j a

private lemma putSeparate (R : Type) [Ring R] :
    Separate (putT R 1) (putT R (-1)) (RingHom.id _) := by
  intro x y e
  change putT R 1 x = putT R (-1) y at e
  exact ⟨congrArg (putT R (-1)) (cutOne y x (-1) (by decide) (by simpa using e.symm)),
    congrArg (putT R 1) (cutOne x y 1 (by decide) e)⟩

private noncomputable def loopMap (g : R →+* S) :
    LaurentPolynomial R →+* LaurentPolynomial S := AddMonoidAlgebra.mapRingHom ℤ g

private lemma loopConst (g : R →+* S) (r : R) :
    loopMap g (LaurentPolynomial.C r) = LaurentPolynomial.C (g r) := by
  apply LaurentPolynomial.ext
  intro j
  simp [loopMap,apply_ite g]

private lemma loopT (g : R →+* S) (k : ℤ) :
    loopMap g (LaurentPolynomial.T k) = LaurentPolynomial.T k := by
  apply LaurentPolynomial.ext
  intro j
  simp [loopMap,apply_ite g]

private lemma putMap (g : R →+* S) (k : ℤ) (p : Polynomial R) :
    loopMap g (putT R k p) = putT S k (p.map g) := by
  induction p using Polynomial.induction_on' with
  | add u v a b => rw [map_add,map_add,a,b,Polynomial.map_add,map_add]
  | monomial n r =>
    rw [Polynomial.map_monomial,putTerm,putTerm]
    exact AddMonoidAlgebra.mapRingHom_single _ _ _

private lemma putFrame (R : Type) [Ring R] : Frame (putT R 1) (putT R (-1)) := by
  constructor
  · exact RingHom.ext fun r => (putConst 1 r).trans (putConst (-1) r).symm
  · rw [putX,putX,← LaurentPolynomial.T_add]; simp
  · rw [putX,putX,← LaurentPolynomial.T_add]; simp
  · intro z; rw [putX,LaurentPolynomial.T_mul]
  · intro z; rw [putX,LaurentPolynomial.T_mul]
  · intro x
    obtain ⟨n,p,e⟩ := LaurentPolynomial.exists_T_pow x
    refine ⟨n,p,?_⟩
    rw [putX,LaurentPolynomial.T_pow,mul_one,← e]
    clear e
    induction p using Polynomial.induction_on' with
    | add u v a b => rw [map_add,map_add,a,b]
    | monomial n r =>
      rw [putTerm,mul_one,Polynomial.toLaurent_C_mul_T,LaurentPolynomial.single_eq_C_mul_T]

private lemma putReduction (g : R →+* S) (lift : ∀ r, g r = 1 → IsUnit r) :
    Reduction (putT R 1) (putT R (-1)) (loopMap g) := by
  refine ⟨putFrame _,?_,?_⟩
  · intro x y e
    rw [putMap,putMap] at e
    obtain ⟨h,k⟩ := putSeparate S (x.map g) (y.map g) e
    simp only [RingHom.id_apply] at h k
    have v (z : Polynomial R) : g (constantCoeff z) = constantCoeff (z.map g) := (coeff_map ..).symm
    simp only [putMap,Polynomial.map_C,v]
    exact ⟨h,k⟩
  · intro r h
    rw [putConst,loopConst] at h
    apply lift
    have e := congrArg (fun x : LaurentPolynomial S => x.coeff 0) h
    simpa using e

end ChartLines

section LocalRing
variable {R S I : Type} [Ring R] [Ring S] [Fintype I] [DecidableEq I]

private lemma ccMap (g : R →+* S) (M : Matrix I I (Polynomial R)) :
    constantCoeff.mapMatrix ((Polynomial.mapRingHom g).mapMatrix M) =
      g.mapMatrix (constantCoeff.mapMatrix M) := Matrix.ext fun i j => coeff_map .. 

private lemma cmMap (g : R →+* S) (M : Matrix I I R) :
    (Polynomial.mapRingHom g).mapMatrix (C.mapMatrix M) = C.mapMatrix (g.mapMatrix M) :=
  Matrix.ext fun i j => Polynomial.map_C ..

private lemma lpNatural (g : R →+* S) (k : ℤ) (M : Matrix I I (Polynomial R)) :
    (loopMap g).mapMatrix ((putT R k).mapMatrix M) =
      (putT S k).mapMatrix ((Polynomial.mapRingHom g).mapMatrix M) :=
  Matrix.ext fun i j => putMap g k (M i j)

private lemma residueLift (g : R →+* S) (surj : Function.Surjective g)
    (A : Matrix I I (Polynomial R)) (a : E ((Polynomial.mapRingHom g).mapMatrix A))
    (o : constantCoeff.mapMatrix A = 1) :
    ∃ U, E U ∧ constantCoeff.mapMatrix U = 1 ∧
      (Polynomial.mapRingHom g).mapMatrix (U*A) = 1 ∧
      (Polynomial.mapRingHom g).mapMatrix (A*U) = 1 := by
  let f := Polynomial.mapRingHom g
  obtain ⟨W,e,u,v⟩ := einv a
  obtain ⟨V,b,z⟩ := raiseE f (RingHom.id _) (fun x => Polynomial.map_surjective g surj x) e
  change f.mapMatrix V = W at z
  obtain ⟨D,d,l,r⟩ := einv (emap constantCoeff b)
  have k : g.mapMatrix (constantCoeff.mapMatrix V) = 1 := by
    have t := congrArg constantCoeff.mapMatrix v
    rw [map_mul,ccMap,o,map_one,mul_one,map_one] at t
    rw [← ccMap]
    exact (congrArg constantCoeff.mapMatrix z).trans t
  have h : f.mapMatrix (C.mapMatrix D) = 1 := by
    have w := congrArg g.mapMatrix l
    rw [map_mul,k,one_mul,map_one] at w
    unfold f
    rw [cmMap,w,map_one]
  refine ⟨_,emul (emap C d) b,?_,?_,?_⟩
  · rw [map_mul,show constantCoeff.mapMatrix (C.mapMatrix D) = D from
      Matrix.ext fun i j => coeff_C_zero,r]
  · change f.mapMatrix _ = _
    rw [map_mul,map_mul,h,one_mul,z]
    exact v
  · change f.mapMatrix _ = _
    rw [map_mul,map_mul,h,one_mul,z]
    exact u

private def BasedE (R I : Type) [Ring R] [Fintype I] [DecidableEq I] :=
  ∀ M : Matrix I I (Polynomial R), IsUnit M → constantCoeff.mapMatrix M = 1 → E M

private lemma localIntersection (n : 3 ≤ Fintype.card I) (pv : Pivot R I)
    (g : R →+* S) (surj : Function.Surjective g) (lift : ∀ r, g r = 1 → IsUnit r)
    (basic : BasedE S I)
    (A B : Matrix I I (Polynomial R)) (a : IsUnit A) (b : IsUnit B)
    (o : constantCoeff.mapMatrix A = 1) (t : constantCoeff.mapMatrix B = 1)
    (w : E ((putT R 1).mapMatrix A * (putT R (-1)).mapMatrix B)) : E A := by
  have h (M : Matrix I I (Polynomial R)) (u : IsUnit M) (z : constantCoeff.mapMatrix M = 1) :
      E ((Polynomial.mapRingHom g).mapMatrix M) :=
    basic _ (u.map _) (by rw [ccMap,z,map_one])
  obtain ⟨U,eu,ou,ua,_⟩ := residueLift g surj A (h _ a o) o
  obtain ⟨V,ev,_,_,bv⟩ := residueLift g surj B (h _ b t) t
  exact glueLocal (putReduction g lift) (putSeparate _) (putInjective _ 1 (by decide)) n pv
    a b o ⟨_,eu,ou,by rw [lpNatural,ua,map_one]⟩ ⟨_,ev,by rw [lpNatural,bv,map_one]⟩ w

end LocalRing

section LocalResult
variable {R F : Type} [Ring R] [DivisionRing F]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c0cfa41d60611970fae0745a00494164f989a57/reductions/mo-258124.R1.H2.R1.lean#L227-L438 (via LTS Wiki)
private lemma fieldBasedE (F : Type) [DivisionRing F] (m : ℕ) : BasedE F (Fin m) := by
  intro M u o
  let f : Polynomial F →+* Polynomial F := C.comp constantCoeff
  apply eraseDiagonal f _ M (univariate m M u)
  · change C.mapMatrix (constantCoeff.mapMatrix M) = 1
    rw [o,map_one]
  · intro a h
    exact (eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit (p := a) h)).symm

end LocalResult

section Dilation
variable {I R S : Type} [Fintype I] [DecidableEq I] [Ring R] [Ring S]

private def ts (i j : I) (a : R) := 1 + Matrix.single i j a

private lemma tsSame {i j : I} (ne : i ≠ j) (a b : R) :
    ts i j a * ts i j b = ts i j (a+b) := splitShear ne _ _

private lemma tsInv {i j : I} (ne : i ≠ j) (a : R) :
    ts i j a * ts i j (-a) = 1 := by rw [tsSame ne]; simp [ts]

private lemma bridgeProduct {i j k : I} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (a b : R) :
    ts i j a * ts j k b = (ts i k (a*b) * ts j k b) * ts i j a := by
  simp [ts,mul_add,add_mul,ij.symm,jk.symm,ik.symm]
  <;> abel

private lemma crossProduct {i j k : I} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (a b : R) :
    ts j k b * ts i j a = (ts i k (-(a*b)) * ts i j a) * ts j k b := by
  rw [mul_assoc,bridgeProduct ij jk ik,← mul_assoc,← mul_assoc,tsSame ik,neg_add_cancel]
  simp [ts]

private lemma tsComm {i j k l : I} (jk : j ≠ k) (li : l ≠ i) (a b : R) :
    ts i j a * ts k l b = ts k l b * ts i j a := by
  simp [ts,mul_add,add_mul,jk,li,add_assoc,add_comm,add_left_comm]

private inductive Small (f : R →+* S) (s : R) : Matrix I I S → Prop
  | one : Small f s 1
  | step {i j : I} (ne : i ≠ j) (x : R) : Small f s (ts i j (f (s*x)))
  | mul {A B} : Small f s A → Small f s B → Small f s (A*B)

private def Moves (f : R →+* S) (s : R) (M A : Matrix I I S) :=
  ∃ B, Small f s B ∧ M*A = B*M

private lemma moveMul {f : R →+* S} {s : R} {M A B : Matrix I I S}
    (u : Moves f s M A) (v : Moves f s M B) : Moves f s M (A*B) := by
  obtain ⟨C,c,h⟩ := u
  obtain ⟨D,d,g⟩ := v
  exact ⟨_,.mul c d,by rw [← mul_assoc,h,mul_assoc,g,mul_assoc]⟩

private lemma smallNeg {f : R →+* S} {s : R} {i j : I} {x : S}
    (ne : i ≠ j) (v : ∃ y, x = f (s*y)) : Small f s (ts i j (-x)) := by
  obtain ⟨y,rfl⟩ := v
  simpa only [mul_neg,map_neg] using (Small.step (f := f) (s := s) ne (-y))

private lemma moveDirect {f : R →+* S} {s d : R} (c : ∀ x, f s * x = x * f s)
    (r : ∀ x, f d * x = x * f d) {a : S} {b : R} (e : a * f d = f b)
    {i j k l : I} (ij : i ≠ j) (kl : k ≠ l) (u : j ≠ k ∨ l ≠ i) (x : R) :
    Moves f s (ts i j a) (ts k l (f (s*d*x))) := by
  have g : Small f s (ts k l (f (s*d*x))) := by rw [mul_assoc]; exact .step kl _
  by_cases eq : j = k
  · subst k
    have li := u.resolve_left (not_not.mpr rfl)
    have h : a * f (s*d*x) = f (s*(b*x)) := by
      rw [mul_assoc,map_mul,← mul_assoc,← c,mul_assoc,map_mul,← mul_assoc a,e,← map_mul,← map_mul]
    refine ⟨_,.mul (.step (Ne.symm li) (b*x)) g,?_⟩
    rw [bridgeProduct ij kl (Ne.symm li),h]
  by_cases q : l = i
  · subst l
    have h : f (s*d*x) * a = f (s*(x*b)) := by
      rw [mul_assoc,map_mul,map_mul,r, mul_assoc, mul_assoc,r a,e,← map_mul,← map_mul]
    refine ⟨_,.mul (smallNeg (Ne.symm eq) ⟨_,h⟩) g,?_⟩
    exact crossProduct kl ij (Ne.symm eq) _ _
  exact ⟨_,g,tsComm eq q a _⟩

private lemma moveSmall {f : R →+* S} {s d : R} (c : ∀ x, f s * x = x * f s)
    (r : ∀ x, f d * x = x * f d) {a : S} {b : R} (e : a * f d = f b)
    (n : 3 ≤ Fintype.card I) {i j : I} (ij : i ≠ j) {M : Matrix I I S}
    (g : Small f (s*d*(s*d)) M) : Moves f s (ts i j a) M := by
  induction g with
  | one => exact ⟨1,.one,by simp⟩
  | mul _ _ u v => exact moveMul u v
  | @step k l kl x =>
    by_cases q : j ≠ k ∨ l ≠ i
    · rw [mul_assoc (s*d)]
      exact moveDirect c r e ij kl q _
    push Not at q
    obtain ⟨qk,ql⟩ := q
    subst k
    subst l
    obtain ⟨u,ui,uj⟩ := spare n i j
    let v := f (s*d)
    let w := f (s*d*x)
    have h : ts j u v * ts u i w * ts j u (-v) * ts u i (-w) =
        ts j i (f (s*d*(s*d)*x)) := by
      rw [bridgeProduct uj.symm ui kl,mul_assoc _ (ts j u v) (ts j u (-v)),tsInv uj.symm,mul_one,mul_assoc,tsInv ui,mul_one]
      unfold v w
      rw [← map_mul,← mul_assoc]
    rw [← h]
    apply moveMul
    · apply moveMul
      · apply moveMul
        · simpa only [mul_one] using moveDirect c r e ij uj.symm (Or.inr ui) 1
        · exact moveDirect c r e ij ui (Or.inl uj.symm) x
      · simpa only [mul_neg,mul_one,map_neg] using moveDirect c r e ij uj.symm (Or.inr ui) (-1)
    · simpa only [mul_neg,map_neg] using moveDirect c r e ij ui (Or.inl uj.symm) (-x)

private lemma liftSmall {f : R →+* S} {s : R} {M : Matrix I I S} (a : Small f s M) :
    ∃ B, E B ∧ f.mapMatrix B = M := by
  induction a with
  | one => exact ⟨_,eid,map_one _⟩
  | step h x => exact ⟨_,shear h (s*x),by rw [map_add,map_one,singleImage] <;> rfl⟩
  | mul _ _ u v =>
    obtain ⟨A,t,rfl⟩ := u
    obtain ⟨B,h,rfl⟩ := v
    exact ⟨_,emul t h,map_mul ..⟩

end Dilation

section Scales
variable {Z R S I : Type} [CommRing Z] [Ring R] [Ring S] [Fintype I] [DecidableEq I]
  [Algebra Z R] [Algebra Z S]

private noncomputable def cz (R : Type) [Ring R] [Algebra Z R] : Z →+* Polynomial R :=
  C.comp (algebraMap Z R)

private lemma czCentral (a : Z) (x : Polynomial R) : cz R a * x = x * cz R a := by
  induction x using Polynomial.induction_on' with
  | add p q h k => rw [mul_add,add_mul,h,k]
  | monomial n v =>
    have e : cz R a * C v = C v * cz R a := by
      change C (algebraMap Z R a) * C v = C v * C (algebraMap Z R a)
      rw [← map_mul,← map_mul,(Algebra.commutes a v)]
    rw [← C_mul_X_pow_eq_monomial,← mul_assoc,e]
    rw [mul_assoc,mul_assoc,← X_pow_mul]

private noncomputable def stretch (R : Type) [Ring R] [Algebra Z R] (a : Z) :
    Polynomial R →+* Polynomial R :=
  Polynomial.eval₂RingHom' C (cz R a * X) (fun x =>
    (show Commute (C x) (cz R a) from (czCentral a _).symm).mul_right (commute_X _).symm)

private lemma stretchC (a : Z) (r : R) : stretch R a (C r) = C r := Polynomial.eval₂_C _ _

private lemma stretchX (a : Z) : stretch R a X = cz R a * X := Polynomial.eval₂_X _ _

private lemma stretchOne (x : Polynomial R) : stretch R (1 : Z) x = x := by
  induction x using Polynomial.induction_on' with
  | add u v a b => rw [map_add,a,b]
  | monomial n r => rw [← C_mul_X_pow_eq_monomial,map_mul,stretchC,map_pow,stretchX,map_one,one_mul]

private lemma stretchZero (x : Polynomial R) :
    stretch R (0 : Z) x = C (constantCoeff x) := by
  induction x using Polynomial.induction_on' with
  | add u v a b => rw [map_add,map_add,map_add,a,b]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,stretchC,map_pow,stretchX,map_zero,zero_mul,
      map_mul,map_pow, show constantCoeff (X : Polynomial R) = 0 from coeff_X_zero,show constantCoeff (C r) = r from coeff_C_zero,map_mul,map_pow,map_zero]

private lemma stretchDiff (a b d : Z) (h : d ∣ a-b) (x : Polynomial R) :
    ∃ u, stretch R a x - stretch R b x = cz R d * u := by
  induction x using Polynomial.induction_on' with
  | add u v l r =>
    obtain ⟨y,hy⟩ := l
    obtain ⟨z,hz⟩ := r
    exact ⟨y+z,by rw [map_add,map_add,mul_add,← hy,← hz]; abel⟩
  | monomial n r =>
    have g : ∀ j : ℕ, ∃ v, (cz R a * X)^j - (cz R b * X)^j = cz R d * v := by
      intro j
      induction j with
      | zero => exact ⟨0,by simp⟩
      | succ j ih =>
        obtain ⟨v,hv⟩ := ih
        obtain ⟨w,hw⟩ := h
        have e : cz R a * X - cz R b * X = cz R d * (cz R w * X) := by
          rw [← sub_mul,← map_sub,hw,map_mul,mul_assoc]
        refine ⟨v*(cz R a * X)+(cz R b * X)^j*(cz R w * X),?_⟩
        rw [pow_succ,pow_succ,mul_add,← mul_assoc (cz R d) v,← hv,← mul_assoc (cz R d),
          czCentral d ((cz R b * X)^j),mul_assoc _ (cz R d),← e,sub_mul,mul_sub]
        abel
    obtain ⟨v,e⟩ := g n
    refine ⟨C r * v,?_⟩
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,stretchC,stretchC,map_pow,map_pow,
      stretchX,stretchX,← mul_sub,e,← mul_assoc,← czCentral,mul_assoc]

variable (f : R →+* S) (c : ∀ z : Z, f (algebraMap Z R z) = algebraMap Z S z)

private lemma mapCZ (a : Z) (c : ∀ z : Z, f (algebraMap Z R z) = algebraMap Z S z) :
    Polynomial.mapRingHom f (cz R a) = cz S a := by
  change (C (algebraMap Z R a)).map f = C (algebraMap Z S a)
  rw [Polynomial.map_C,c]

private lemma stretchMap (a : Z) (x : Polynomial R)
    (c : ∀ z : Z, f (algebraMap Z R z) = algebraMap Z S z) :
    stretch S a (Polynomial.mapRingHom f x) = Polynomial.mapRingHom f (stretch R a x) := by
  induction x using Polynomial.induction_on' with
  | add u v p q => rw [map_add,map_add,map_add,map_add,p,q]
  | monomial n r =>
    have u : Polynomial.mapRingHom f (C r) = C (f r) := Polynomial.map_C ..
    have v : Polynomial.mapRingHom f X = X := Polynomial.map_X ..
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,u,v,map_mul,stretchC,map_pow,
      stretchX,map_mul (stretch R a),stretchC,map_pow,stretchX,map_mul,u,map_pow,
      map_mul,mapCZ f a c,v]

private lemma polyDen (U : Submonoid Z)
    (den : ∀ x : S, ∃ d ∈ U, ∃ b, x * algebraMap Z S d = f b)
    (c : ∀ z : Z, f (algebraMap Z R z) = algebraMap Z S z)
    (x : Polynomial S) : ∃ d ∈ U, ∃ b, x * cz S d = Polynomial.mapRingHom f b := by
  let q := Polynomial.mapRingHom f
  induction x using Polynomial.induction_on' with
  | add u v l r =>
    obtain ⟨a,ha,t,ht⟩ := l
    obtain ⟨b,hb,w,hw⟩ := r
    refine ⟨a*b,U.mul_mem ha hb,t*cz R b + w*cz R a,?_⟩
    rw [add_mul,map_add,map_mul (Polynomial.mapRingHom f) t,map_mul (Polynomial.mapRingHom f) w,mapCZ f a c,mapCZ f b c,← ht,← hw]
    rw [map_mul,mul_assoc u,mul_assoc v,czCentral b (cz S a)]
  | monomial n r =>
    obtain ⟨d,hd,b,hb⟩ := den r
    refine ⟨d,hd,Polynomial.monomial n b,?_⟩
    change Polynomial.monomial n r * C (algebraMap Z S d) = (Polynomial.monomial n b).map f
    rw [Polynomial.map_monomial,← hb,Polynomial.monomial_mul_C]

end Scales

section Variation
variable {Z R S I : Type} [CommRing Z] [Ring R] [Ring S] [Fintype I] [DecidableEq I]
  [Algebra Z R] [Algebra Z S] {f : R →+* S} {U : Submonoid Z}

private structure PatchData (U : Submonoid Z) (f : R →+* S) [Algebra Z R] [Algebra Z S] : Prop where
  compat : ∀ z : Z, f (algebraMap Z R z) = algebraMap Z S z
  clear : ∀ x : S, ∃ d ∈ U, ∃ b, x * algebraMap Z S d = f b
  units : ∀ d ∈ U, IsUnit (algebraMap Z S d)
  mono : Function.Injective f

private lemma carryDen (ctx : PatchData U f) {d : Z}
    {x : Polynomial S} {y : Polynomial R} (e : x * cz S d = Polynomial.mapRingHom f y)
    (a : Z) :
    stretch S a x * Polynomial.mapRingHom f (cz R d) = Polynomial.mapRingHom f (stretch R a y) := by
  rw [mapCZ f d ctx.compat,← stretchMap f a y ctx.compat,← e,map_mul]
  change _ = _ * stretch S a (C (algebraMap Z S d))
  rw [stretchC]
  rfl

private lemma changeDen (ctx : PatchData U f) {d : Z} (hd : d ∈ U)
    {x : Polynomial S} {y : Polynomial R} (e : x * cz S d = Polynomial.mapRingHom f y)
    (a b t : Z) (h : t*d ∣ a-b) :
    ∃ v, stretch S a x - stretch S b x = Polynomial.mapRingHom f (cz R t * v) := by
  obtain ⟨v,w⟩ := stretchDiff a b (t*d) h y
  refine ⟨v,?_⟩
  have u : IsUnit (Polynomial.mapRingHom f (cz R d)) := by
    rw [mapCZ f d ctx.compat]
    exact (ctx.units _ hd).map C
  apply u.mul_right_cancel
  rw [sub_mul,carryDen ctx e,carryDen ctx e,← map_sub,w,← map_mul,map_mul (cz R),
    mul_assoc,czCentral d v,mul_assoc]

private lemma varyWord (ctx : PatchData U f) (n : 3 ≤ Fintype.card I)
    {M : Matrix I I (Polynomial S)} (m : E M) :
    ∀ t ∈ U, ∃ k ∈ U, ∀ a b : Z, k ∣ a-b →
      ∃ V, Small (Polynomial.mapRingHom f) (cz R t) V ∧
        (stretch S a).mapMatrix M = V * (stretch S b).mapMatrix M := by
  refine eind (P := fun M => ∀ t ∈ U, ∃ k ∈ U, ∀ a b : Z, k ∣ a-b →
      ∃ V, Small (Polynomial.mapRingHom f) (cz R t) V ∧
        (stretch S a).mapMatrix M = V * (stretch S b).mapMatrix M) m ?_ ?_
  · intro t ht
    exact ⟨1,U.one_mem,fun a b _ => ⟨1,.one,by rw [map_one,map_one,mul_one]⟩⟩
  intro i j x ne M ih t ht
  obtain ⟨d,hd,y,e⟩ := polyDen f U ctx.clear ctx.compat x
  have td := U.mul_mem ht hd
  obtain ⟨k,hk,v⟩ := ih (t*d*(t*d)) (U.mul_mem td td)
  refine ⟨k*(t*d),U.mul_mem hk td,?_⟩
  intro a b hab
  obtain ⟨L,l,h⟩ := v a b (dvd_trans (dvd_mul_right ..) hab)
  rw [map_mul (cz R),map_mul (cz R)] at l
  have z (r : Z) (s : Polynomial S) :
      Polynomial.mapRingHom f (cz R r) * s = s * Polynomial.mapRingHom f (cz R r) := by
    rw [mapCZ f r ctx.compat,czCentral]
  obtain ⟨K,q,eq⟩ := moveSmall (z t) (z d) (carryDen ctx e a) n ne l
  obtain ⟨p,r⟩ := changeDen ctx hd e a b t (dvd_trans (dvd_mul_left ..) hab)
  refine ⟨_,.mul q (.step ne p),?_⟩
  rw [map_mul (stretch S a).mapMatrix,map_mul (stretch S b).mapMatrix,map_add,map_one,singleImage,map_add,map_one,singleImage,h]
  change ts i j (stretch S a x) * (L * _) = K * ts i j _ * (ts i j (stretch S b x) * _)
  rw [← mul_assoc,eq]
  conv_rhs => rw [← mul_assoc,mul_assoc K,tsSame ne,← r,sub_add_cancel]

private lemma stretchMatMap (ctx : PatchData U f) (r : Z) (A : Matrix I I (Polynomial R)) :
    (stretch S r).mapMatrix ((Polynomial.mapRingHom f).mapMatrix A) =
      (Polynomial.mapRingHom f).mapMatrix ((stretch R r).mapMatrix A) :=
  Matrix.ext fun i j => stretchMap f r (A i j) ctx.compat

private lemma patchWitness (ctx : PatchData U f) (n : 3 ≤ Fintype.card I)
    (A : Matrix I I (Polynomial R)) (m : E ((Polynomial.mapRingHom f).mapMatrix A)) :
    ∃ k ∈ U, ∀ a b : Z, k ∣ a-b →
      ∃ V, E V ∧ (stretch R a).mapMatrix A = V * (stretch R b).mapMatrix A := by
  obtain ⟨k,h,t⟩ := varyWord ctx n m 1 U.one_mem
  refine ⟨k,h,?_⟩
  intro a b v
  obtain ⟨W,e,r⟩ := t a b v
  obtain ⟨V,g,rfl⟩ := liftSmall e
  refine ⟨V,g,?_⟩
  rw [stretchMatMap ctx,stretchMatMap ctx,← map_mul] at r
  apply Matrix.ext
  intro i j
  exact Polynomial.map_injective f ctx.mono (congrArg (fun M : Matrix I I (Polynomial S) => M i j) r)

end Variation

section Patching
variable {Z R S I : Type} [CommRing Z] [Ring R] [Ring S] [Fintype I] [DecidableEq I]
  [Algebra Z R] [Algebra Z S]

private def dilations (Z : Type) [CommRing Z] [Algebra Z R]
    (A : Matrix I I (Polynomial R)) : Ideal Z where
  carrier := {k | ∀ a b : Z, k ∣ a-b →
      ∃ V, E V ∧ (stretch R a).mapMatrix A = V * (stretch R b).mapMatrix A}
  zero_mem' := by
    intro a b h
    obtain rfl := sub_eq_zero.mp (zero_dvd_iff.mp h)
    exact ⟨1,eid,(one_mul _).symm⟩
  add_mem' := by
    rintro x y u v a b ⟨c,h⟩
    obtain ⟨P,p,t⟩ := u a (b+y*c) ⟨c,by rw [← sub_sub, h,add_mul,add_sub_cancel_right]⟩
    obtain ⟨Q,q,g⟩ := v (b+y*c) b ⟨c,by abel⟩
    exact ⟨_,emul p q,by rw [t,g,mul_assoc]⟩
  smul_mem' := by
    intro x y h a b u
    exact h a b (dvd_trans (dvd_mul_left ..) u)

private lemma patchAll (Z : Type) [CommRing Z] [Algebra Z R]
    (A : Matrix I I (Polynomial R)) (o : constantCoeff.mapMatrix A = 1)
    (h : ∀ (M : Ideal Z) (_ : M.IsMaximal), ∃ k ∉ M, k ∈ dilations Z A) : E A := by
  have all : dilations Z A = ⊤ := by
    by_contra bad
    obtain ⟨M,p,v⟩ := Ideal.exists_le_maximal _ bad
    obtain ⟨k,x,t⟩ := h M p
    exact x (v t)
  have t : (1 : Z) ∈ dilations Z A := by rw [all]; trivial
  obtain ⟨V,g,e⟩ := t 1 0 (one_dvd _)
  have v : (stretch R (1 : Z)).mapMatrix A = A :=
    Matrix.ext fun i j => stretchOne (Z := Z) (A i j)
  have w : (stretch R (0 : Z)).mapMatrix A = C.mapMatrix (constantCoeff.mapMatrix A) :=
    Matrix.ext fun i j => stretchZero (Z := Z) (A i j)
  rw [v,w,o,map_one,mul_one] at e
  exact e.symm ▸ g

private lemma patchOutside {M : Ideal Z} [M.IsPrime] {f : R →+* S}
    (ctx : PatchData M.primeCompl f) (n : 3 ≤ Fintype.card I)
    (A : Matrix I I (Polynomial R)) (m : E ((Polynomial.mapRingHom f).mapMatrix A)) :
    ∃ k ∉ M, k ∈ dilations Z A := patchWitness ctx n A m

end Patching

section Bring
variable {D R : Type} [Ring D] [Ring R]

private lemma centralC {a : R} (h : ∀ z, a * z = z * a) (p : Polynomial R) :
    C a * p = p * C a := by
  induction p using Polynomial.induction_on' with
  | add x y u v => rw [mul_add,add_mul,u,v]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,← mul_assoc,← map_mul,h,map_mul,mul_assoc,mul_assoc,
      X_pow_mul]

private noncomputable def innerX (D : Type) [Ring D] :
    (k : ℕ) → CentralPolynomial D (k+1)
  | 0 => Polynomial.X
  | k+1 => Polynomial.C (innerX D k)

private lemma innerCentral (D : Type) [Ring D] (k : ℕ) (x : CentralPolynomial D (k+1)) :
    innerX D k * x = x * innerX D k := by
  induction k with
  | zero => exact Polynomial.X_mul
  | succ k ih => exact centralC ih x

private lemma innerNe (D : Type) [Ring D] [Nontrivial D] (k : ℕ) : innerX D k ≠ 0 := by
  induction k with
  | zero => exact Polynomial.X_ne_zero (R := D)
  | succ k ih => exact Polynomial.C_ne_zero.mpr ih

private noncomputable def bring (D : Type) [Ring D] (k : ℕ) :
    Polynomial (CentralPolynomial D k) →+* CentralPolynomial D (k+1) :=
  Polynomial.eval₂RingHom' (addHead D k) (innerX D k) (fun a => (innerCentral D k _).symm)

private lemma bringC (k : ℕ) (r : CentralPolynomial D k) :
    bring D k (C r) = addHead D k r := Polynomial.eval₂_C .. 

private lemma bringX (D : Type) [Ring D] (k : ℕ) :
    bring D k X = innerX D k := Polynomial.eval₂_X ..

private lemma headZero (D : Type) [Ring D] (k : ℕ) : removeHead D k (innerX D k) = 0 := by
  induction k with
  | zero => exact coeff_X_zero
  | succ k ih =>
    change (C (innerX D k)).map (removeHead D k) = 0
    rw [Polynomial.map_C,ih,map_zero]

private lemma bringOrigin (k : ℕ) (p : Polynomial (CentralPolynomial D k)) :
    removeHead D k (bring D k p) = constantCoeff p := by
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add,map_add,map_add,a,b]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,bringC,map_pow,bringX,map_mul,headSection,
      map_pow,headZero,map_mul,show constantCoeff (C r) = r from coeff_C_zero,map_pow]
    rw [show constantCoeff (X : Polynomial (CentralPolynomial D k)) = 0 from coeff_X_zero]

private lemma bringStep (k : ℕ) (p : Polynomial (CentralPolynomial D k)) :
    bring D (k+1) (p.map C) = C (bring D k p) := by
  induction p using Polynomial.induction_on' with
  | add u v a b => erw [Polynomial.map_add,map_add,map_add,map_add,a,b] <;> rfl
  | monomial n r =>
    erw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_X,map_mul,bringC,map_pow,bringX,map_mul,bringC,map_pow,bringX,map_mul,map_pow]
    change (C r).map (addHead D k) * C (innerX D k) ^ n = _
    erw [Polynomial.map_C]

private lemma bringOnto (D : Type) [Ring D] (k : ℕ) : Function.Surjective (bring D k) := by
  induction k with
  | zero =>
    intro x
    change Polynomial D at x
    refine ⟨x,?_⟩
    induction x using Polynomial.induction_on' with
    | add p q a b =>
      change bring D 0 (p+q) = _
      erw [map_add,a,b] <;> rfl
    | monomial n r =>
      change bring D 0 (Polynomial.monomial n r) = _
      erw [← C_mul_X_pow_eq_monomial,map_mul,bringC,map_pow,bringX]
      rfl
  | succ k ih =>
    intro x
    change Polynomial (CentralPolynomial D (k+1)) at x
    induction x using Polynomial.induction_on' with
    | add p q a b =>
      obtain ⟨u,rfl⟩ := a
      obtain ⟨v,rfl⟩ := b
      exact ⟨u+v,map_add ..⟩
    | monomial n r =>
      obtain ⟨p,rfl⟩ := ih r
      have h : bring D (k+1) (C (X : Polynomial (CentralPolynomial D k))) =
          (X : Polynomial (CentralPolynomial D (k+1))) := by
        erw [bringC]
        exact Polynomial.map_X _
      refine ⟨p.map C * (C (X : Polynomial (CentralPolynomial D k))) ^ n,?_⟩
      erw [map_mul,map_pow,h,bringStep,C_mul_X_pow_eq_monomial]

private lemma bringInjective (D : Type) [DivisionRing D] (k : ℕ) :
    Function.Injective (bring D k) := by
  letI := towerNoZero D (k+1)
  suffices aux : ∀ p, bring D k p = 0 → p = 0 by
    intro x y h
    exact sub_eq_zero.mp (aux (x-y) (by rw [map_sub,h,sub_self]))
  intro p
  induction p using Polynomial.degree_lt_wf.induction with
  | h p ih =>
    intro e
    by_contra nz
    have o : constantCoeff p = 0 := by rw [← bringOrigin k p,e,map_zero]
    obtain ⟨v,h⟩ := Polynomial.X_dvd_iff.mpr (show p.coeff 0 = 0 from o)
    have nv : v ≠ 0 := by intro a; rw [h,a,mul_zero] at nz; contradiction
    have lt : v.degree < p.degree := by
      rw [h,X_mul]
      exact degree_lt_degree_mul_X nv
    rw [h,map_mul,bringX] at e
    exact nv (ih v lt ((mul_eq_zero.mp e).resolve_left (innerNe D k)))

end Bring

section Collect
variable {D R : Type} [Ring D] [Ring R]

private noncomputable def revLP (D : Type) [Ring D] :
    LaurentPolynomial D →+* LaurentPolynomial D :=
  AddMonoidAlgebra.mapDomainRingHom D (AddEquiv.neg ℤ).toAddMonoidHom

private lemma revC (r : D) : revLP D (LaurentPolynomial.C r) = LaurentPolynomial.C r :=
  AddMonoidAlgebra.mapDomain_single ..

private lemma revT (t : ℤ) :
    revLP D (LaurentPolynomial.T t) = LaurentPolynomial.T (-t) :=
  AddMonoidAlgebra.mapDomain_single ..

private lemma loopXCentral (z : LaurentPolynomial (Polynomial R)) :
    LaurentPolynomial.C X * z = z * LaurentPolynomial.C X := by
  induction z using LaurentPolynomial.induction_on' with
  | add x y u v => rw [mul_add,add_mul,u,v]
  | C_mul_T n r =>
    rw [← mul_assoc,← map_mul,X_mul,map_mul,mul_assoc,mul_assoc,LaurentPolynomial.T_mul]

private noncomputable def collect (D : Type) [Ring D] :
    (k : ℕ) → CentralPolynomial (LaurentPolynomial D) k →+* LaurentPolynomial (CentralPolynomial D k)
  | 0 => revLP D
  | k+1 => Polynomial.eval₂RingHom' ((loopMap Polynomial.C).comp (collect D k))
    (LaurentPolynomial.C (X : Polynomial (CentralPolynomial D k))) (fun _ => (loopXCentral _).symm)

private lemma collectC (k : ℕ) (r : CentralPolynomial (LaurentPolynomial D) k) :
    collect D (k+1) (C r) = loopMap C (collect D k r) :=
  Polynomial.eval₂_C _ _

private lemma collectX (D : Type) [Ring D] (k : ℕ) :
    collect D (k+1) X = LaurentPolynomial.C (X : Polynomial (CentralPolynomial D k)) :=
  Polynomial.eval₂_X _ _

private lemma collectBase (D : Type) [Ring D] (t : ℤ) (k : ℕ) (r : CentralPolynomial D k) :
    collect D k (chart D t k (addHead D k r)) = LaurentPolynomial.C r := by
  induction k with
  | zero => exact (congrArg (revLP D) (putConst t (R := D) r)).trans (revC r)
  | succ k ih =>
    change Polynomial (CentralPolynomial D k) at r
    change collect D (k+1) ((r.map (addHead D k)).map (chart D t k)) = LaurentPolynomial.C r
    induction r using Polynomial.induction_on' with
    | add p q a b =>
      erw [Polynomial.map_add,Polynomial.map_add,map_add,a,b,map_add] <;> rfl
    | monomial n r =>
      erw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
        Polynomial.map_X,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
        map_mul,collectC,map_pow,collectX,ih,loopConst,map_mul,map_pow] <;> rfl

private lemma collectInner (D : Type) [Ring D] (t : ℤ) (k : ℕ) :
    collect D k (chart D t k (innerX D k)) = LaurentPolynomial.T (-t) := by
  induction k with
  | zero => exact (congrArg (revLP D) (putX (R := D) t)).trans (revT t)
  | succ k ih =>
    change collect D (k+1) ((C (innerX D k)).map (chart D t k)) = _
    erw [Polynomial.map_C,collectC,ih,loopT] <;> rfl

private lemma collectBring (D : Type) [Ring D] (t : ℤ) (k : ℕ)
    (p : Polynomial (CentralPolynomial D k)) :
    collect D k (chart D t k (bring D k p)) = putT _ (-t) p := by
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add,map_add,map_add,a,b,map_add]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,bringC,map_pow,bringX,map_mul,map_pow,map_mul,
      map_pow,collectBase,collectInner,map_mul,putConst,map_pow,putX]

end Collect

section HeadLaw
variable {D R S I : Type} [DivisionRing D] [Ring R] [Ring S] [Fintype I] [DecidableEq I]

def PolynomialSeparation (R : Type) [Ring R] (m : ℕ) : Prop :=
  ∀ A B : Matrix (Fin m) (Fin m) (Polynomial R), IsUnit A → IsUnit B →
    constantCoeff.mapMatrix A = 1 → constantCoeff.mapMatrix B = 1 →
    E ((putT R 1).mapMatrix A * (putT R (-1)).mapMatrix B) → E A

private lemma liftUnitMat (f : R →+* S) (h : Function.Bijective f)
    (A : Matrix I I R) (a : IsUnit (f.mapMatrix A)) : IsUnit A := by
  obtain ⟨B,b,c⟩ := isUnit_iff_exists.mp a
  obtain ⟨K,rfl⟩ := liftMatrix f B (fun i j => h.2 _)
  exact isUnit_iff_exists.mpr ⟨K,matrixInjection h.1 (by rw [map_mul,b,map_one]),
    matrixInjection h.1 (by rw [map_mul,c,map_one])⟩

private lemma collectMat (D : Type) [Ring D] (t : ℤ) (k : ℕ)
    (A : Matrix I I (Polynomial (CentralPolynomial D k))) :
    (collect D k).mapMatrix ((chart D t k).mapMatrix ((bring D k).mapMatrix A)) =
      (putT _ (-t)).mapMatrix A := Matrix.ext fun i j => collectBring D t k (A i j)

private lemma originMat (D : Type) [Ring D] (k : ℕ)
    (A : Matrix I I (Polynomial (CentralPolynomial D k))) :
    (removeHead D k).mapMatrix ((bring D k).mapMatrix A) = constantCoeff.mapMatrix A :=
  Matrix.ext fun i j => bringOrigin k (A i j)

private lemma headLaw (D : Type) [DivisionRing D] (k m : ℕ)
    (s : PolynomialSeparation (CentralPolynomial D k) m)
    (A B : Matrix (Fin m) (Fin m) (CentralPolynomial D (k+1))) (a : IsUnit A) (b : IsUnit B)
    (o : (removeHead D k).mapMatrix A = 1) (t : (removeHead D k).mapMatrix B = 1)
    (w : E ((chart D (-1) k).mapMatrix A * (chart D 1 k).mapMatrix B)) : E A := by
  obtain ⟨P,rfl⟩ := liftMatrix (bring D k) A (fun i j => bringOnto D k _)
  obtain ⟨Q,rfl⟩ := liftMatrix (bring D k) B (fun i j => bringOnto D k _)
  have e := emap (collect D k) w
  rw [map_mul,collectMat,collectMat,neg_neg] at e
  rw [originMat] at o t
  have h : Function.Bijective (bring D k) := ⟨bringInjective D k,bringOnto D k⟩
  exact emap (bring D k) (s P Q (liftUnitMat _ h _ a) (liftUnitMat _ h _ b) o t e)

private lemma useLaw (D : Type) [DivisionRing D] (k m : ℕ)
    (s : PolynomialSeparation (CentralPolynomial D k) m)
    (A : Matrix (Fin m) (Fin m) (CentralPolynomial D (k+1))) (a : IsUnit A)
    (o : E ((removeHead D k).mapMatrix A))
    (v : Overlap (towerWindow D k) ((expandAtInfinity D k).mapMatrix A)) : E A := by
  obtain ⟨B,b,t,w⟩ := finiteOverlap D k A v
  obtain ⟨K,y,u⟩ := normalizeMatrix (removeHead D k) (addHead D k) (headSection D k) A o
  have n : E ((chart D (-1) k).mapMatrix (K*A) * (chart D 1 k).mapMatrix B) := by
    rw [map_mul,mul_assoc]
    exact emul (emap _ y) w
  have h := headLaw D k m s (K*A) B ((eunit y).mul a) b u t n
  obtain ⟨L,l,_,z⟩ := einv y
  have r := emul l h
  rwa [← mul_assoc,z,one_mul] at r

end HeadLaw

section Stability

private lemma overlapExtended (D : Type) [DivisionRing D] (k m : ℕ)
    (M : Matrix (Fin m) (Fin m) (Polynomial (CentralPolynomial D (k+1))))
    (u : IsUnit M) (b : Based M)
    (ih : ∀ N : Matrix (Fin m) (Fin m) (Polynomial (CentralPolynomial (LaurentSeries D) k)),
      IsUnit N → Based N → E N) :
    Overlap (towerWindow D (k+1)) ((expandAtInfinity D (k+1)).mapMatrix M) := by
  let f := Polynomial.mapRingHom (expandAtInfinity D k)
  change Overlap (towerWindow D (k+1)) (f.mapMatrix M)
  have a := ih _ (u.map f.mapMatrix) (mapBased (expandAtInfinity D k) b)
  obtain ⟨V,v,w⟩ := isUnit_iff_exists.mp u
  apply overlapOfElementary (B := f.mapMatrix V) a
  · exact fun i j => expandFinite D (k+1) (M i j)
  · exact fun i j => expandFinite D (k+1) (V i j)
  · rw [← map_mul,v,map_one]
  · rw [← map_mul,w,map_one]

variable (P : ∀ D : Type, [DivisionRing D] → Prop)

private noncomputable def overSeries (D : Type) [DivisionRing D] : DivisionRing (LaurentSeries D) :=
  divisionFromUnits _ (laurentUnits D)

private lemma basedFamily
    (closed : ∀ (D : Type) [DivisionRing D], P D → @P (LaurentSeries D) (overSeries D))
    (m : ℕ)
    (law : ∀ (D : Type) [DivisionRing D], P D →
       ∀ k : ℕ, PolynomialSeparation (CentralPolynomial D (k+1)) m)
    (k : ℕ) (D : Type) [DivisionRing D] (h : P D) :
    ∀ M : Matrix (Fin m) (Fin m) (Polynomial (CentralPolynomial D k)),
      IsUnit M → Based M → E M := by
  induction k generalizing D with
  | zero =>
    intro M u b
    exact fieldBasedE D m M u (basedEq.mp b)
  | succ k ih =>
    intro M u b
    apply useLaw D (k+1) m (law D h k) M u
    · exact ih D h _ (u.map (Polynomial.mapRingHom (removeHead D k)).mapMatrix)
        (mapBased (removeHead D k) b)
    · letI := overSeries D
      exact overlapExtended D k m M u b (ih (LaurentSeries D) (closed D h))

theorem generationFamily
    (closed : ∀ (D : Type) [DivisionRing D], P D → @P (LaurentSeries D) (overSeries D))
    (m : ℕ)
    (law : ∀ (D : Type) [DivisionRing D], P D →
       ∀ k : ℕ, PolynomialSeparation (CentralPolynomial D (k+1)) m)
    (D : Type) [DivisionRing D] (h : P D) (n : ℕ)
    (X : (Matrix (Fin m) (Fin m) (CentralPolynomial D n))ˣ) :
    ∃ (d : Fin m → (CentralPolynomial D n)ˣ)
      (factors : List (Matrix (Fin m) (Fin m) (CentralPolynomial D n))),
      (∀ T ∈ factors, ∃ (i j : Fin m) (c : CentralPolynomial D n),
        i ≠ j ∧ T = 1 + Matrix.of (fun a b => if a = i ∧ b = j then c else 0)) ∧
      (X : Matrix (Fin m) (Fin m) (CentralPolynomial D n)) =
        Matrix.diagonal (fun i => (d i : CentralPolynomial D n)) * factors.prod := by
  have gen : ∀ A : Matrix (Fin m) (Fin m) (CentralPolynomial D n), IsUnit A → GE A := by
    clear X
    induction n with
    | zero => exact divisionGE D m
    | succ n ih =>
      intro A u
      change Matrix (Fin m) (Fin m) (Polynomial (CentralPolynomial D n)) at A
      exact liftGE A u (ih _ (u.map constantCoeff.mapMatrix)) (basedFamily P closed m law n D h)
  obtain ⟨d,B,⟨L,a,rfl⟩,t⟩ := gen X X.isUnit
  refine ⟨d,L,?_,t⟩
  intro T ht
  obtain ⟨i,j,c,ne,rfl⟩ := a T ht
  refine ⟨i,j,c,ne,?_⟩
  apply congrArg (fun M : Matrix (Fin m) (Fin m) (CentralPolynomial D n) => 1 + M)
  apply Matrix.ext
  intro x y
  simp only [Matrix.single,Matrix.of_apply,eq_comm]

end Stability

section Artinian
variable {D R S I : Type} [DivisionRing D] [Ring R] [Ring S] [Fintype I] [DecidableEq I]

private lemma artinianLevel (R : Type) [Ring R] [IsArtinianRing R] :
    Level 1 (⊥ : Ideal R) ⊤ := by
  intro f anti _ _
  obtain ⟨n,u⟩ := IsArtinian.monotone_stabilizes (R := R) (M := R)
    ⟨fun i => OrderDual.toDual (f i),anti⟩
  refine ⟨n,fun i hi => ?_⟩
  have w : f n = f i := u _ hi
  have v : f n = f (i+1) := u _ (by omega)
  exact w.ge.trans v.le

private lemma artinianPair [IsArtinianRing S] [IsNoetherianRing S] (cen : ByCenter S)
    (a b c : S) (e : c*a + b = 1) : ∃ t, IsUnit (a + t*b) := by
  have h : push ⊥ a ⊤ ⊔ push ⊥ b ⊤ = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← e]
    exact Submodule.mem_sup.mpr ⟨_,pushMul a (show c ∈ (⊤ : Ideal S) from trivial),
      _,pushGen ⊥ b,rfl⟩
  obtain ⟨y,v,u⟩ := bassStep cen (artinianLevel S) a h
  obtain ⟨d,hd,t,_,rfl⟩ := (pushMem b y).mp v
  have o : d = 0 := hd
  rw [o,zero_add] at u
  have one : (1:S) ∈ push ⊥ (a+t*b) ⊤ := (show (⊤ : Ideal S) ≤ _ from u) trivial
  obtain ⟨z,hz,r,_,hr⟩ := (pushMem _ _).mp one
  rw [show z = 0 from hz,zero_add] at hr
  exact ⟨t,⟨⟨_,r,mul_eq_one_comm.mp hr,hr⟩,rfl⟩⟩

private lemma artinianPivot [IsArtinianRing S] [IsNoetherianRing S] (cen : ByCenter S)
    (g : R →+* S) (surj : Function.Surjective g) (detect : ∀ x, IsUnit (g x) → IsUnit x) :
    Pivot R I := by
  intro x y e k
  let v := y - Pi.single k (y k)
  have u : y k * x k + v ⬝ᵥ x = 1 := by
    simp [v,sub_dotProduct,e]
  obtain ⟨t,h⟩ := artinianPair cen (g (x k)) (g (v ⬝ᵥ x)) (g (y k))
    (by rw [← map_mul,← map_add,u,map_one])
  obtain ⟨r,rfl⟩ := surj t
  exact ⟨r • v,by simp [v],detect _ (by rw [smul_dotProduct,smul_eq_mul,map_add,map_mul]; exact h)⟩

private lemma semisplit [IsSemisimpleRing R] {M : Type} [AddCommGroup M] [Module R M]
    (W : Submodule R M) : Depth R 0 W := by
  obtain ⟨V,h⟩ := exists_isCompl W
  change Splits W
  exact ⟨W.projection V h,Submodule.projection_apply_mem h,
    fun _ hx => Submodule.projection_apply_of_mem_left h hx⟩

private lemma semisimpleNil [IsNoetherianRing R] [IsSemisimpleRing R]
    (A : Matrix I I R) (a : IsNilpotent A) : SE (1 - lin A) := by
  obtain ⟨n,z⟩ := a
  let W := fun i : ℕ => LinearMap.ker (A ^ i).vecMulLinear
  have step (i : ℕ) : W i ≤ W (i+1) := by
    intro x hx
    change x ᵥ* (A ^ i) = 0 at hx
    change x ᵥ* (A ^ (i+1)) = 0
    rw [pow_succ,← vecMul_vecMul,hx,zero_vecMul]
  have zero : W 0 = ⊥ := by
    ext x
    simp [W]
  apply filteredStable 0 I W (monotone_nat_of_le_succ step) zero n
    (fun i _ => semisplit _) A
  constructor
  · intro x
    change (x ᵥ* A) ᵥ* (A ^ n) = 0
    rw [z,vecMul_zero]
  · intro i _ x hx
    change x ᵥ* (A ^ (i+1)) = 0 at hx
    change x ᵥ* A ᵥ* (A ^ i) = 0
    rw [vecMul_vecMul,← pow_succ']
    exact hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb976d29054ec2049e1394a8af95c381b0a34e/reductions/mo-258124.R1.H2.R1.lean#L876-L901 (via LTS Wiki)
private lemma semisimpleStable [IsNoetherianRing R] [IsSemisimpleRing R] [Nontrivial R] (n : ℕ) :
    ∀ (J : Type) [Fintype J] [DecidableEq J],
      ∀ M : Matrix J J (Polynomial R),
        weight M = n → IsUnit M → Based M → SE M := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J _ _ M eq u b
    by_cases small : ∀ i j, (M i j).natDegree ≤ 1
    · obtain ⟨A,t⟩ := linearForm M b small
      rw [t] at u ⊢
      exact semisimpleNil A (inverseNil A u)
    push Not at small
    obtain ⟨i,j,d⟩ := small
    let U := Matrix.single i (0 : Fin 1) (headTerm (M i j))
    let V := Matrix.single (0 : Fin 1) j (X : Polynomial R)
    obtain ⟨P,Q,p,q,t⟩ := higEq M U V
    have v : IsUnit (hig M U V) := by
      rw [t]
      exact ((eunit p).mul (padUnit _ u)).mul (eunit q)
    have lt : weight (hig M U V) < n := by
      rw [← eq]
      exact higDrop M i j d
    have a := ih _ lt (J ⊕ Fin 1) _ rfl v (higBased M b i j d)
    rw [t] at a
    exact seDrop (seUndo p q a)

private lemma semisimpleBased [IsArtinianRing S] [IsNoetherianRing S] [IsSemisimpleRing S]
    {g : D →+* S} (span : CentralSpan g) (m : ℕ) (hm : 3 ≤ m) : BasedE S (Fin m) := by
  intro M u b
  rcases subsingleton_or_nontrivial S with small|large
  · rw [Subsingleton.elim M 1]; exact eid
  have sz : Level 2 (⊥ : Ideal (Polynomial S)) ⊤ :=
    polyLevel (fun _ => levelUp (levelSub (artinianLevel S) bot_le le_top))
      (levelSub (artinianLevel S) bot_le le_top)
  have sr : InRange (Polynomial S) m := by
    intro j hj
    letI := polyNoetherian (R := S)
    exact shorten (spanCenter (polyCentralSpan span)) (levelGrow sz (by omega))
  exact rangeDrop sr (by omega) (by simp) M
    (semisimpleStable (weight M) (Fin m) _ rfl u (basedEq.mpr b))

private lemma semisimpleLocal [IsArtinianRing S] [IsNoetherianRing S] [IsSemisimpleRing S]
    {g : D →+* S} (span : CentralSpan g) (m : ℕ) (hm : 3 ≤ m)
    (f : R →+* S) (surj : Function.Surjective f) (detect : ∀ x, IsUnit (f x) → IsUnit x) :
    PolynomialSeparation R m :=
  localIntersection (by simpa using hm) (artinianPivot (spanCenter span) f surj detect)
    f surj (fun x e => detect x (by rw [e]; exact isUnit_one)) (semisimpleBased span m hm)

end Artinian

section Jacobson
variable {D R S Z : Type} [DivisionRing D] [Ring R] [Ring S] [CommRing Z]

private lemma spanOnto {f : D →+* R} (h : CentralSpan f)
    (g : R →+* S) (surj : Function.Surjective g) : CentralSpan (g.comp f) := by
  intro y
  obtain ⟨r,rfl⟩ := surj y
  obtain ⟨I,i,a,z,u,rfl⟩ := h r
  refine ⟨I,i,a,fun j => g (z j),?_,?_⟩
  · intro j x
    obtain ⟨v,rfl⟩ := surj x
    exact (u j v).map g
  · simp only [map_sum,map_mul,RingHom.comp_apply]

private lemma unitLiftOnto (g : R →+* S) (surj : Function.Surjective g)
    (one : ∀ x, g x = 1 → ∃ y, y*x=1) (x : R) (h : IsUnit (g x)) : IsUnit x := by
  obtain ⟨z,u,v⟩ := isUnit_iff_exists.mp h
  obtain ⟨y,rfl⟩ := surj z
  obtain ⟨r,t⟩ := one (y*x) (by rw [map_mul,v])
  have l : r*y*x = 1 := by rwa [mul_assoc]
  have a : g (r*y) = g y := by
    apply h.mul_right_cancel
    rw [← map_mul,l,map_one,v]
  obtain ⟨s,e⟩ := one (x*(r*y)) (by rw [map_mul,a,u])
  have yx := congrArg (fun v => v*x) e
  change s * (x * (r*y)) * x = 1*x at yx
  rw [mul_assoc,mul_assoc,l,mul_one,one_mul] at yx
  rw [← mul_assoc,yx] at e
  exact ⟨⟨_,_,e,l⟩,rfl⟩

private lemma jacDetect (R : Type) [Ring R] (x : R)
    (h : IsUnit (Ideal.Quotient.mk (Ring.jacobson R) x)) : IsUnit x := by
  refine unitLiftOnto _ Ideal.Quotient.mk_surjective ?_ x h
  intro y e
  have v : y-1 ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,e,map_one,sub_self]
  have l : Ring.jacobson R ≤ Ideal.jacobson (⊥ : Ideal R) := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact le_sInf fun I hI => sInf_le hI.2
  obtain ⟨s,w⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson y (l v)
  exact ⟨s,sub_eq_zero.mp w⟩

private lemma localInRad (Z S : Type) [CommRing Z] [IsLocalRing Z] [Ring S]
    [Algebra Z S] [Module.Finite Z S] {z : Z} (hz : z ∈ IsLocalRing.maximalIdeal Z) :
    algebraMap Z S z ∈ Ring.jacobson S := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  apply Ideal.mem_sInf.mpr
  intro I hi
  change I.IsMaximal at hi
  by_contra bad
  have e : I ⊔ push ⊥ (algebraMap Z S z) ⊤ = ⊤ :=
    hi.1.2 _ (lt_of_le_of_ne le_sup_left (by
      intro h
      exact bad (h.ge (Submodule.mem_sup_right (pushGen _ _)))))
  have f : (⊤ : Submodule Z S) ≤ I.restrictScalars Z ⊔
      IsLocalRing.maximalIdeal Z • (⊤ : Submodule Z S) := by
    intro x _
    obtain ⟨a,ha,y,hy,rfl⟩ := Submodule.mem_sup.mp (e.ge (show x ∈ (⊤ : Ideal S) from trivial))
    obtain ⟨o,ho,r,_,rfl⟩ := (pushMem _ _).mp hy
    rw [show o = 0 from ho,zero_add,← Algebra.commutes,← Algebra.smul_def]
    exact Submodule.mem_sup.mpr ⟨a,ha,_,Submodule.smul_mem_smul hz (show r ∈ (⊤ : Submodule Z S) from trivial),rfl⟩
  have t := Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson _) f
  exact bad (t (show algebraMap Z S z ∈ (⊤ : Submodule Z S) from trivial))

end Jacobson

section FiniteLocal
variable {D R S Z : Type} [DivisionRing D] [Ring R] [Ring S] [CommRing Z]

private lemma finiteLocalLaw (Z : Type) [CommRing Z] [IsLocalRing Z]
    [Algebra Z S] [Module.Finite Z S] {g : D →+* S} (span : CentralSpan g)
    (m : ℕ) (hm : 3 ≤ m) : PolynomialSeparation S m := by
  let J := Ring.jacobson S
  let M := IsLocalRing.maximalIdeal Z
  letI : Field (Z ⧸ M) := Ideal.Quotient.field M
  let q := Ideal.Quotient.mk J
  have le : M ≤ J.comap (algebraMap Z S) := fun _ hz => localInRad Z S hz
  letI : Algebra (Z ⧸ M) (S ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap le
  letI : IsScalarTower Z (Z ⧸ M) (S ⧸ J) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.Finite Z (S ⧸ J) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ Z J).toLinearMap
    Ideal.Quotient.mk_surjective
  letI : Module.Finite (Z ⧸ M) (S ⧸ J) := Module.Finite.of_restrictScalars_finite Z _ _
  letI : IsArtinianRing (S ⧸ J) := IsArtinianRing.of_finite (Z ⧸ M) _
  letI : IsNoetherianRing (S ⧸ J) := IsNoetherianRing.of_finite (Z ⧸ M) _
  letI : IsSemisimpleRing (S ⧸ J) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson S)
  exact semisimpleLocal (spanOnto span q Ideal.Quotient.mk_surjective) m hm q
    Ideal.Quotient.mk_surjective (jacDetect S)

private lemma commuteLocal [Algebra Z R] [Algebra Z S] {f : R →+* S} {U : Submonoid Z}
    (ctx : PatchData U f) (r : R) (h : ∀ x, Commute r x) (x : S) : Commute (f r) x := by
  obtain ⟨d,hd,b,e⟩ := ctx.clear x
  show f r * x = x * f r
  apply (ctx.units d hd).mul_right_cancel
  rw [mul_assoc,e,mul_assoc,← Algebra.commutes,← mul_assoc x,e,← map_mul,← map_mul,(h b).eq]

private lemma spanPatch [Algebra Z R] [Algebra Z S] {f : R →+* S} {U : Submonoid Z}
    (ctx : PatchData U f) {g : D →+* R} (span : CentralSpan g) :
    CentralSpan (f.comp g) := by
  intro x
  obtain ⟨d,hd,b,e⟩ := ctx.clear x
  let a := (ctx.units d hd).unit
  obtain ⟨I,i,c,z,u,rfl⟩ := span b
  refine ⟨I,i,c,fun j => f (z j) * (↑a⁻¹ : S),?_,?_⟩
  · intro j y
    apply Commute.mul_left (commuteLocal ctx _ (u j) _)
    exact (show Commute (a:S) y from Algebra.commutes d y).units_inv_left
  · simp only [RingHom.comp_apply,← mul_assoc,← Finset.sum_mul,← map_mul,← map_sum,← e]
    change x * (a:S) * (↑a⁻¹ : S) = x
    rw [mul_assoc,Units.mul_inv,mul_one]

private lemma lawThroughPatch [Algebra Z R] (m : ℕ) (hm : 3 ≤ m)
    (cover : ∀ (M : Ideal Z) [M.IsMaximal], ∃ (S : Type) (_ : Ring S) (_ : Algebra Z S)
       (f : R →+* S), PatchData M.primeCompl f ∧ PolynomialSeparation S m) :
    PolynomialSeparation R m := by
  intro A B a b o t w
  apply patchAll Z A o
  intro M maximal
  obtain ⟨S,s,r,f,ctx,law⟩ := cover M
  let F := Polynomial.mapRingHom f
  have e := emap (loopMap f) w
  rw [map_mul,lpNatural,lpNatural] at e
  apply patchOutside ctx (by simpa using hm)
  apply law (F.mapMatrix A) (F.mapMatrix B) (a.map _) (b.map _) _ _ e
  · unfold F
    rw [ccMap,o,map_one]
  · unfold F
    rw [ccMap,t,map_one]

end FiniteLocal

section Tensor
open scoped TensorProduct
variable {Z D R : Type} [CommRing Z] [DivisionRing D] [Ring R] [Algebra Z R]
  [NoZeroDivisors R]

private lemma tensorData (M : Ideal Z) [M.IsPrime] (inj : Function.Injective (algebraMap Z R)) :
    PatchData M.primeCompl
      (Algebra.TensorProduct.includeRight : R →ₐ[Z] Localization.AtPrime M ⊗[Z] R).toRingHom := by
  let B := Localization.AtPrime M
  let S := B ⊗[Z] R
  let f := (Algebra.TensorProduct.includeRight : R →ₐ[Z] S)
  let L := TensorProduct.mk Z B R 1
  have e (x : R) : L x = f x := rfl
  have c (d : Z) (hd : d ∈ M.primeCompl) : IsUnit (algebraMap Z S d) := by
    rw [IsScalarTower.algebraMap_apply Z B S]
    exact (IsLocalization.map_units B (⟨d,hd⟩ : M.primeCompl)).map _
  refine ⟨f.commutes,?_,c,?_⟩
  · intro x
    obtain ⟨⟨b,d⟩,h⟩ := IsLocalizedModule.surj M.primeCompl L x
    refine ⟨d.val,d.property,b,?_⟩
    change x * algebraMap Z S d.val = L b
    rw [← Algebra.commutes,← Algebra.smul_def]
    exact h
  · intro x y h
    have v : L x = L y := h
    obtain ⟨d,g⟩ := (IsLocalizedModule.eq_iff_exists M.primeCompl L).mp v
    change d.val • x = d.val • y at g
    rw [Algebra.smul_def,Algebra.smul_def] at g
    have nz : algebraMap Z R d.val ≠ 0 := by
      intro h
      have t := inj (h.trans (map_zero (algebraMap Z R)).symm)
      exact d.property (t.symm ▸ M.zero_mem)
    exact mul_left_cancel₀ nz g

private lemma moduleLaw (Z : Type) [CommRing Z] [Algebra Z R] [Module.Finite Z R]
    (inj : Function.Injective (algebraMap Z R)) {g : D →+* R} (h : CentralSpan g)
    (m : ℕ) (hm : 3 ≤ m) : PolynomialSeparation R m := by
  apply lawThroughPatch (Z := Z) m hm
  intro M maximal
  letI : M.IsPrime := maximal.isPrime
  let B := Localization.AtPrime M
  let S := B ⊗[Z] R
  let f := (Algebra.TensorProduct.includeRight : R →ₐ[Z] S).toRingHom
  have ctx : PatchData M.primeCompl f := tensorData M inj
  refine ⟨S,inferInstance,inferInstance,f,ctx,?_⟩
  exact finiteLocalLaw B (spanPatch ctx h) m hm

end Tensor

section CentralFinite
variable {D R : Type} [DivisionRing D] [Ring R]

private def FiniteCentral (R : Type) [Ring R] : Prop :=
  ∃ (n : ℕ) (v : Fin n → R), ∀ x : R, ∃ z : Fin n → R,
    (∀ i r, Commute (z i) r) ∧ ∑ i, z i * v i = x

private lemma finiteCentralOfModule (Z : Type) [CommRing Z] [Algebra Z R] [Module.Finite Z R] :
    FiniteCentral R := by
  obtain ⟨n,v,h⟩ := Module.Finite.exists_fin (R := Z) (M := R)
  refine ⟨n,v,fun x => ?_⟩
  obtain ⟨c,e⟩ := (Submodule.top_le_span_range_iff_forall_exists_fun Z).mp h.ge x
  exact ⟨fun i => algebraMap Z R (c i),fun i r => Algebra.commutes _ _,
    by simpa only [Algebra.smul_def] using e⟩

private lemma moduleOfFiniteCentral (h : FiniteCentral R) : Module.Finite (Subring.center R) R := by
  obtain ⟨n,v,h⟩ := h
  refine ⟨Submodule.fg_iff_exists_fin_generating_family.mpr ⟨n,v,top_unique ?_⟩⟩
  apply (Submodule.top_le_span_range_iff_forall_exists_fun _).mpr
  intro x
  obtain ⟨z,u,e⟩ := h x
  exact ⟨fun i => ⟨z i,Subring.mem_center_iff.mpr (fun r => (u i r).symm.eq)⟩,e⟩

private lemma centralPoly (h : FiniteCentral R) : FiniteCentral (Polynomial R) := by
  obtain ⟨n,v,h⟩ := h
  refine ⟨n,fun j => C (v j),?_⟩
  intro p
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    obtain ⟨z,u,rfl⟩ := a
    obtain ⟨w,g,rfl⟩ := b
    exact ⟨fun i => z i + w i,fun i x => (u i x).add_left (g i x),
      by simp only [add_mul,Finset.sum_add_distrib]⟩
  | monomial d r =>
    obtain ⟨z,u,rfl⟩ := h r
    refine ⟨fun i => C (z i) * X ^ d,fun i x => Commute.mul_left
      (centralC (fun y => (u i y).eq) x) (commute_X_pow x d),?_⟩
    rw [← C_mul_X_pow_eq_monomial,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc,X_pow_mul,← mul_assoc,← map_mul]

private lemma centralTower (D : Type) [DivisionRing D] (h : FiniteCentral D) (n : ℕ) :
    FiniteCentral (CentralPolynomial D n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact centralPoly ih

private lemma seriesCommute (x : LaurentSeries D)
    (h : ∀ i y, Commute (x.coeff i) y) (y : LaurentSeries D) : Commute x y := by
  show x*y = y*x
  apply HahnSeries.ext
  funext k
  rw [HahnSeries.coeff_mul,HahnSeries.coeff_mul]
  exact Finset.sum_equiv (Equiv.prodComm _ _) (fun _ => Finset.swap_mem_antidiagonal.symm)
    (fun p _ => (h _ _).eq)

private def CentralFamily (D : Type) [DivisionRing D] : Prop := FiniteCentral D

private lemma finiteSeries (D : Type) [DivisionRing D] (h : FiniteCentral D) :
    FiniteCentral (LaurentSeries D) := by
  classical
  obtain ⟨n,v,u⟩ := h
  have g (x : D) : ∃ z : Fin n → D, (∀ i r, Commute (z i) r) ∧
      (∑ i, z i * v i = x) ∧ (x = 0 → ∀ i, z i = 0) := by
    by_cases e : x = 0
    · exact ⟨0,by simp [e]⟩
    obtain ⟨z,c,b⟩ := u x
    exact ⟨z,c,b,fun a => (e a).elim⟩
  choose z b c d using g
  let l (j : Fin n) : ZeroHom D D := ⟨fun x => z x j,d 0 rfl j⟩
  refine ⟨n,fun j => HahnSeries.single 0 (v j),fun x => ⟨fun j => x.map (l j),?_,?_⟩⟩
  · intro j
    exact seriesCommute _ (fun i => b (x.coeff i) j)
  · apply HahnSeries.ext
    funext k
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_mul_single_zero]
    exact c (x.coeff k)

private lemma finiteLaw (D : Type) [DivisionRing D] (h : FiniteCentral D)
    (k m : ℕ) (hm : 3 ≤ m) : PolynomialSeparation (CentralPolynomial D k) m := by
  let R := CentralPolynomial D k
  letI := towerNoZero D k
  letI := moduleOfFiniteCentral (centralTower D h k)
  obtain ⟨g,v⟩ := towerSpans D k
  exact moduleLaw (Subring.center R) (fun _ _ a => Subtype.ext a) v m hm

/-- Unstable elementary generation for division rings finite over a central subring. -/
theorem finiteCentralGeneration (D : Type) [DivisionRing D] (Z : Type) [CommRing Z]
    [Algebra Z D] [Module.Finite Z D] (n m : ℕ) (hm : 3 ≤ m)
    (X : (Matrix (Fin m) (Fin m) (CentralPolynomial D n))ˣ) :
    ∃ (d : Fin m → (CentralPolynomial D n)ˣ)
      (factors : List (Matrix (Fin m) (Fin m) (CentralPolynomial D n))),
      (∀ T ∈ factors, ∃ (i j : Fin m) (c : CentralPolynomial D n),
        i ≠ j ∧ T = 1 + Matrix.of (fun a b => if a = i ∧ b = j then c else 0)) ∧
      (X : Matrix (Fin m) (Fin m) (CentralPolynomial D n)) =
        Matrix.diagonal (fun i => (d i : CentralPolynomial D n)) * factors.prod :=
  generationFamily CentralFamily finiteSeries m
    (fun F _ f k => finiteLaw F f (k+1) m hm) D (finiteCentralOfModule Z) n X

end CentralFinite

section Restrict
variable {D R S I : Type} [DivisionRing D] [Ring R] [Ring S] [Fintype I] [DecidableEq I]

private noncomputable def towerMap (f : R →+* S) :
    (k : ℕ) → CentralPolynomial R k →+* CentralPolynomial S k
  | 0 => f
  | k+1 => Polynomial.mapRingHom (towerMap f k)

private lemma towerMono {f : R →+* S} (h : Function.Injective f) (k : ℕ) :
    Function.Injective (towerMap f k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact Polynomial.map_injective _ ih

private lemma captureEntry (D : Type) [DivisionRing D] (k : ℕ) (x : CentralPolynomial D k) :
    ∃ s : Finset D, ∀ (F : Type) [DivisionRing F] (f : F →+* D),
      (∀ d ∈ s, d ∈ f.range) → x ∈ (towerMap f k).range := by
  classical
  induction k with
  | zero => exact ⟨{x},fun _ _ _ h => h x (Finset.mem_singleton_self _)⟩
  | succ k ih =>
    change Polynomial (CentralPolynomial D k) at x
    induction x using Polynomial.induction_on' with
    | add u v l r =>
      obtain ⟨s,a⟩ := l
      obtain ⟨t,b⟩ := r
      refine ⟨s ∪ t,fun F _ f h => ?_⟩
      exact (towerMap f (k+1)).range.add_mem
        (a F f (fun x hx => h x (Finset.mem_union_left t hx)))
        (b F f (fun x hx => h x (Finset.mem_union_right s hx)))
    | monomial j r =>
      obtain ⟨s,a⟩ := ih r
      refine ⟨s,fun F _ f h => ?_⟩
      obtain ⟨w,rfl⟩ := a F f h
      exact ⟨Polynomial.monomial j w,Polynomial.map_monomial (towerMap f k)⟩

private lemma captureMat (D : Type) [DivisionRing D] (k : ℕ)
    (A : Matrix I I (CentralPolynomial D k)) :
    ∃ s : Finset D, ∀ (F : Type) [DivisionRing F] (f : F →+* D),
      (∀ d ∈ s, d ∈ f.range) → ∃ P, (towerMap f k).mapMatrix P = A := by
  classical
  choose s a using fun i j => captureEntry D k (A i j)
  refine ⟨Finset.univ.biUnion (fun i => Finset.univ.biUnion (s i)),fun F _ f h => ?_⟩
  apply liftMatrix
  exact fun i j => a i j F f (fun d hd => h d (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hd⟩⟩))

private def GoodRank (D : Type) [DivisionRing D] (n m : ℕ) : Prop :=
  ∀ A : Matrix (Fin m) (Fin m) (CentralPolynomial D n), IsUnit A → GE A

private lemma restrictRank (D : Type) [DivisionRing D] (n m : ℕ)
    (h : ∀ s : Finset D, ∃ (F : Type) (_ : DivisionRing F) (f : F →+* D),
      (∀ d ∈ s, d ∈ f.range) ∧ GoodRank F n m) : GoodRank D n m := by
  classical
  intro A a
  obtain ⟨B,b,c⟩ := isUnit_iff_exists.mp a
  obtain ⟨s,u⟩ := captureMat D n A
  obtain ⟨t,v⟩ := captureMat D n B
  obtain ⟨F,r,f,w,g⟩ := h (s ∪ t)
  obtain ⟨P,rfl⟩ := u F f (fun x hx => w x (Finset.mem_union_left t hx))
  obtain ⟨Q,rfl⟩ := v F f (fun x hx => w x (Finset.mem_union_right s hx))
  have inj := matrixInjection (I := Fin m) (towerMono f.injective n)
  exact gemap _ (g P (isUnit_iff_exists.mpr ⟨Q,inj (by rw [map_mul,b,map_one]),
    inj (by rw [map_mul,c,map_one])⟩))

private lemma rankResult (D : Type) [DivisionRing D] (n m : ℕ) (g : GoodRank D n m)
    (X : (Matrix (Fin m) (Fin m) (CentralPolynomial D n))ˣ) :
    ∃ (d : Fin m → (CentralPolynomial D n)ˣ)
      (factors : List (Matrix (Fin m) (Fin m) (CentralPolynomial D n))),
      (∀ T ∈ factors, ∃ (i j : Fin m) (c : CentralPolynomial D n),
        i ≠ j ∧ T = 1 + Matrix.of (fun a b => if a = i ∧ b = j then c else 0)) ∧
      (X : Matrix (Fin m) (Fin m) (CentralPolynomial D n)) =
        Matrix.diagonal (fun i => (d i : CentralPolynomial D n)) * factors.prod := by
  obtain ⟨d,B,⟨L,a,rfl⟩,t⟩ := g X X.isUnit
  refine ⟨d,L,?_,t⟩
  intro T ht
  obtain ⟨i,j,c,ne,rfl⟩ := a T ht
  refine ⟨i,j,c,ne,?_⟩
  apply congrArg (fun M : Matrix (Fin m) (Fin m) (CentralPolynomial D n) => 1 + M)
  apply Matrix.ext
  intro x y
  simp only [Matrix.single,Matrix.of_apply,eq_comm]

end Restrict

section Syzygy
variable {R : Type} [Ring R] {j : ℕ}

private lemma rowRelation [IsNoetherianRing R] [Nontrivial R] (hj : 2 ≤ j) (p : Fin j → R) :
    ∃ v : Fin j → R, v ≠ 0 ∧ ∑ i, v i * p i = 0 := by
  let f : (Fin j → R) →ₗ[R] (Fin 1 → R) :=
    { toFun := fun v _ => ∑ i, v i * p i
      map_add' := by intro v w; ext; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro a v; ext; simp [Finset.mul_sum,mul_assoc] }
  by_contra! bad
  have inj : Function.Injective f := by
    intro v w h
    by_contra ne
    have t := congrFun (show f (v-w) = 0 by rw [map_sub,h,sub_self]) 0
    exact bad _ (sub_ne_zero.mpr ne) t
  have := le_of_fin_injective R f inj
  omega

private def rightClosed (T : Ideal R) := ∀ t ∈ T, ∀ y, t*y ∈ T

private lemma rightPush {A : Ideal R} (a : rightClosed A) {z : R} (c : ∀ y, Commute z y) :
    rightClosed (push A z ⊤) := by
  intro r h y
  obtain ⟨u,hu,t,_,rfl⟩ := (pushMem _ _).mp h
  rw [add_mul,mul_assoc,(c y).eq,← mul_assoc]
  exact (pushMem _ _).mpr ⟨_,a u hu y,_,trivial,rfl⟩

private lemma rightPre {A : Ideal R} (a : rightClosed A) {z : R} (c : ∀ y, Commute z y) :
    rightClosed (pre A z) := by
  intro r h y
  change r*y*z ∈ A
  rw [mul_assoc,← (c y).eq,← mul_assoc]
  exact a _ h y

private lemma preInMax {A M J : Ideal R} {z s : R}
    (maxi : M.IsMaximal) (a : rightClosed A) (c : ∀ y, Commute z y)
    (v : annih A J ≤ M) (h : s ∈ annih (push A z ⊤) J) (n : s ∉ M) :
    pre A z ≤ M := by
  have top : M ⊔ push ⊥ s ⊤ = ⊤ :=
    maxi.1.2 _ (lt_of_le_of_ne le_sup_left (by
      intro e
      exact n (e.ge (Submodule.mem_sup_right (pushGen _ _)))))
  obtain ⟨b,bm,x,hx,t⟩ := Submodule.mem_sup.mp (top.ge (show (1:R) ∈ (⊤ : Ideal R) from trivial))
  obtain ⟨o,ho,l,_,rfl⟩ := (pushMem _ _).mp hx
  rw [show o = 0 from ho,zero_add] at t
  intro r hr
  have u : r*l*s ∈ annih A J := by
    intro y hy
    obtain ⟨d,hd,w,_,hw⟩ := (pushMem _ _).mp (h y hy)
    rw [mul_assoc,← hw,mul_add,← mul_assoc]
    exact A.add_mem (A.mul_mem_left _ hd) (rightPre a c _ (rightPre a c _ hr l) w)
  have k := M.add_mem (M.mul_mem_left r bm) (v u)
  rwa [mul_assoc,← mul_add,t,mul_one] at k

private lemma centralRow [IsNoetherianRing R] [Nontrivial R] [NoZeroDivisors R]
    (cen : ByCenter R) (hj : 2 ≤ j) (p : Fin j → R)
    (M : Ideal R) (maxi : M.IsMaximal) (pm : ∀ i, p i ∈ M)
    (diff : ∀ v : Fin j → R, (∀ y, Commute (∑ i, v i * p i) y) →
      ∀ i, v i ∈ annih (combine p) ⊤) : False := by
  let J := annih (combine p) ⊤
  obtain ⟨v,nz,e⟩ := rowRelation hj p
  obtain ⟨i,ne⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp nz
  have vi : v i ∈ J := diff v (by rw [e]; simp) i
  have low : annih ⊥ J ≤ M := by
    intro r hr
    have t : r*v i = 0 := hr _ vi
    rw [(mul_eq_zero.mp t).resolve_right ne]
    exact M.zero_mem
  obtain ⟨A,⟨a,g⟩,maxA⟩ := idealMax (fun T : Ideal R => rightClosed T ∧ annih T J ≤ M)
    ⟨⊥,by intro x hx y; rw [show x = 0 from hx,zero_mul]; exact Submodule.zero_mem _,low⟩
  have jA : J ≤ A := by
    apply cen _ _ (annihRight (combine p) ⊤)
    intro z hz c
    apply maxA (push A z ⊤) _ (pushBase ..) (pushGen _ _)
    refine ⟨rightPush a c,?_⟩
    intro s hs
    by_contra bad
    have l := preInMax maxi a c g hs bad
    have zp : z ∈ combine p := by
      simpa only [mul_one] using (show z*1 ∈ combine p from hz 1 trivial)
    obtain ⟨t,ht⟩ := zp
    have tj := diff t (by rw [ht]; exact c)
    choose b hb r hr eq using fun i => (pushMem z _).mp (hs (t i) (tj i))
    have y : s - ∑ i, r i * p i ∈ pre A z := by
      change (s - ∑ i, r i * p i) * z ∈ A
      have el : (s - ∑ i, r i * p i) * z = ∑ i, b i * p i := by
        rw [sub_mul,Finset.sum_mul,← show ∑ i, s * t i * p i = s * z by
          simp only [mul_assoc,← Finset.mul_sum,ht],← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← eq i,add_mul,mul_assoc (r i) z,(c _).eq,← mul_assoc,add_sub_cancel_right]
      rw [el]
      exact A.sum_mem fun i _ => a _ (hb i) _
    have q := M.add_mem (l y) (M.sum_mem (t := Finset.univ) fun i _ => M.mul_mem_left (r i) (pm i))
    exact bad (by simpa using q)
  exact maxi.1.1 ((Ideal.eq_top_iff_one _).mpr (g (by
    intro x hx
    rw [one_mul]
    exact jA hx)))

end Syzygy

section Differential
variable {R S : Type} [Ring R] [Ring S] {j : ℕ}

private def Leibniz (d : S →+ S) : Prop := ∀ x y, d (x*y) = d x * y + x * d y

private def FixesCenter (d : S →+ S) : Prop := ∀ z, (∀ y, Commute z y) → d z = 0

private lemma diffEquation (a : S) (p v : Fin j → S)
    (h : ∀ y, Commute (∑ i, v i * p i) y) (i : Fin j) (u : S)
    (d : S →+ S) (prod : Leibniz d) (fix : FixesCenter d)
    (e : ∀ k, d (p k) = if k = i then u*a else 0) : v i * u * a ∈ combine p := by
  have t := fix _ h
  unfold Leibniz at prod
  rw [map_sum] at t
  simp only [prod,e,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at t
  refine ⟨fun k => -d (v k),?_⟩
  simp only [neg_mul,Finset.sum_neg_distrib,mul_assoc]
  exact (congrArg Neg.neg (eq_neg_of_add_eq_zero_left t)).trans (neg_neg _)

private lemma vectorGenerates (a l : S) (p b : Fin j → S)
    (e : l*a + ∑ i, b i * p i = 1) (t : S) (ht : ∀ x, t*x*a ∈ combine p) :
    t ∈ annih (combine p) ⊤ := by
  intro x _
  have v := (combine p).add_mem (ht (x*l))
    ((combine p).sum_mem (t := Finset.univ) (fun i _ => (combine p).mul_mem_left (t*x*b i) (inCombine p i)))
  rw [← mul_assoc t, mul_assoc (t*x), show ∑ i, t*x*b i*p i =
      t*x*(∑ i, b i*p i) by simp [Finset.mul_sum,mul_assoc],← mul_add,e,mul_one] at v
  exact v

private lemma varyingGenerate [IsNoetherianRing S] [Nontrivial S] [NoZeroDivisors S]
    (cen : ByCenter S) (hj : 2 ≤ j) (a l : S) (p b : Fin j → S)
    (e : l*a + ∑ i, b i * p i = 1)
    (vary : ∀ (i : Fin j) (u : S), ∃ d : S →+ S, Leibniz d ∧ FixesCenter d ∧
      ∀ k, d (p k) = if k = i then u*a else 0) : (1 : S) ∈ combine p := by
  by_contra bad
  obtain ⟨M,maxi,le⟩ := Ideal.exists_le_maximal (combine p)
    (fun h => bad (h.ge trivial))
  refine centralRow cen hj p M maxi (fun i => le (inCombine p i)) ?_
  intro v h i
  apply vectorGenerates a l p b e
  intro x
  obtain ⟨d,m,f,g⟩ := vary i x
  exact diffEquation a p v h i x d m f g

private lemma genericGenerate [IsNoetherianRing S] [Nontrivial S] [NoZeroDivisors S]
    (cen : ByCenter S) (hj : 2 ≤ j) (f : R →+* S)
    (a l : R) (p b : Fin j → R) (e : l*a + ∑ i, b i * p i = 1)
    (w : Fin j → S)
    (vary : ∀ (i : Fin j) (u : S), ∃ d : S →+ S, Leibniz d ∧ FixesCenter d ∧
      (∀ x, d (f x) = 0) ∧ ∀ k, d (w k) = if k = i then u else 0) :
    (1 : S) ∈ combine (fun i => f (p i) + w i * f a) := by
  apply varyingGenerate cen hj (f a) (f l - ∑ i, f (b i) * w i) _ (fun i => f (b i))
  · rw [sub_mul,Finset.sum_mul]
    simp only [mul_add,Finset.sum_add_distrib,mul_assoc,← map_mul,← map_sum]
    have h := congrArg f e
    rw [map_add] at h
    rw [← map_one f,← h]
    abel
  · intro i u
    obtain ⟨d,m,q,h,z⟩ := vary i u
    unfold Leibniz at m
    refine ⟨d,m,q,fun k => ?_⟩
    simp only [map_add,m,h,z,zero_add,mul_zero,add_zero,ite_mul,zero_mul]

private def Specializes (f : R →+* S) (w : Fin j → S) : Prop :=
  ∀ (a : R) (p : Fin j → R),
    (1 : S) ∈ combine (fun i => f (p i) + w i * f a) →
    ∃ x : Fin j → R, (1 : R) ∈ combine (fun i => p i + x i * a)

private lemma genericShorten [IsNoetherianRing S] [Nontrivial S] [NoZeroDivisors S]
    (cen : ByCenter S) (hj : 2 ≤ j) (f : R →+* S) (w : Fin j → S)
    (vary : ∀ (i : Fin j) (u : S), ∃ d : S →+ S, Leibniz d ∧ FixesCenter d ∧
      (∀ x, d (f x) = 0) ∧ ∀ k, d (w k) = if k = i then u else 0)
    (spec : Specializes f w) : Shortens R (Fin 1) (Fin j) := by
  rintro a c ⟨l,z,v⟩
  let p : Fin j → R := fun i => c i 0
  have e := congrArg (fun M : Matrix (Fin 1) (Fin 1) R => M 0 0) v
  simp [Matrix.mul_apply] at e
  obtain ⟨x,b,t⟩ := spec (a 0 0) p
    (genericGenerate cen hj f (a 0 0) (l 0 0) p (fun i => z 0 i) e w vary)
  refine ⟨Matrix.of fun i _ => x i, Matrix.of fun _ i => b i,?_⟩
  ext i k
  fin_cases i
  fin_cases k
  simpa [Matrix.mul_apply,p] using t

end Differential

section DiffPoly
variable {R S : Type} [Ring R] [Ring S] {j : ℕ}

private def DifferentialTuple (f : R →+* S) (w : Fin j → S) :=
  ∀ (i : Fin j) (u : S), ∃ d : S →+ S, Leibniz d ∧ FixesCenter d ∧
    (∀ x, d (f x) = 0) ∧ ∀ k, d (w k) = if k = i then u else 0

private noncomputable def coeffsAdd (d : S →+ S) (p : Polynomial S) : Polynomial S :=
  ⟨AddMonoidAlgebra.map d p.toFinsupp⟩

private lemma coeffsAddAt (d : S →+ S) (p : Polynomial S) (i : ℕ) :
    (coeffsAdd d p).coeff i = d (p.coeff i) := by
  cases p
  rfl

private noncomputable def dPoly (d : S →+ S) : Polynomial S →+ Polynomial S where
  toFun := coeffsAdd d
  map_zero' := by ext; rw [coeffsAddAt,coeff_zero,map_zero]
  map_add' := by
    intro p q
    ext
    rw [coeffsAddAt,coeff_add,map_add,coeff_add,coeffsAddAt,coeffsAddAt]

private lemma dPolyAt (d : S →+ S) (p : Polynomial S) (i : ℕ) :
    (dPoly d p).coeff i = d (p.coeff i) := coeffsAddAt d p i

private lemma dPolyC (d : S →+ S) (r : S) : dPoly d (C r) = C (d r) := by
  ext k
  simp only [dPolyAt,coeff_C,apply_ite d,map_zero]

private lemma dPolyLeibniz {d : S →+ S} (h : Leibniz d) : Leibniz (dPoly d) := by
  unfold Leibniz at h
  intro x y
  ext n
  simp only [dPolyAt,coeff_mul,coeff_add,map_sum,h,Finset.sum_add_distrib]

private lemma dPolyCenter {d : S →+ S} (h : FixesCenter d) : FixesCenter (dPoly d) := by
  intro z c
  ext i
  rw [dPolyAt,coeff_zero]
  apply h
  intro y
  have u := congrArg (fun p : Polynomial S => p.coeff i) (c (C y)).eq
  rw [coeff_mul_C,coeff_C_mul] at u
  exact u

private lemma dPolyFixed (f : R →+* S) {d : S →+ S} (h : ∀ r, d (f r) = 0) (p : Polynomial R) :
    dPoly d (Polynomial.mapRingHom f p) = 0 := by
  ext i
  rw [dPolyAt,coeff_zero]
  change d ((p.map f).coeff i) = 0
  rw [coeff_map,h]

private lemma nextTuple {f : R →+* S} {w : Fin j → S} (v : DifferentialTuple f w) :
    DifferentialTuple (Polynomial.mapRingHom f) (fun k => C (w k)) := by
  intro i p
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    obtain ⟨d,m,c,g,t⟩ := a
    obtain ⟨e,l,h,r,y⟩ := b
    unfold Leibniz at m l
    refine ⟨d+e,?_,?_,?_,?_⟩
    · intro x y
      simp only [AddMonoidHom.add_apply,m,l,add_mul,mul_add]
      abel
    · intro z u
      rw [AddMonoidHom.add_apply,c z u,h z u,add_zero]
    · intro x
      rw [AddMonoidHom.add_apply,g,r,add_zero]
    · intro k
      rw [AddMonoidHom.add_apply,t,y]
      split <;> simp
  | monomial n r =>
    obtain ⟨d,m,c,g,t⟩ := v i r
    let L : Polynomial S →+ Polynomial S :=
      { toFun := fun x => x * X^n
        map_zero' := zero_mul _
        map_add' := fun _ _ => add_mul .. }
    refine ⟨L.comp (dPoly d),?_,?_,?_,?_⟩
    · intro x y
      change dPoly d (x*y) * X^n = dPoly d x * X^n * y + x * (dPoly d y * X^n)
      rw [dPolyLeibniz m,add_mul,mul_assoc,mul_assoc,mul_assoc,X_pow_mul]
    · intro z a
      rw [AddMonoidHom.comp_apply,dPolyCenter c z a,map_zero]
    · intro x
      rw [AddMonoidHom.comp_apply,dPolyFixed f g,map_zero]
    · intro k
      change dPoly d (C (w k)) * X^n = _
      rw [dPolyC,t]
      split <;> simp [C_mul_X_pow_eq_monomial]

private noncomputable def towerConst (S : Type) [Ring S] :
    (k : ℕ) → S →+* CentralPolynomial S k
  | 0 => RingHom.id _
  | k+1 => Polynomial.C.comp (towerConst S k)

private lemma towerTuple {f : R →+* S} {w : Fin j → S} (v : DifferentialTuple f w) (k : ℕ) :
    DifferentialTuple (towerMap f k) (fun i => towerConst S k (w i)) := by
  induction k with
  | zero => exact v
  | succ k ih => exact nextTuple ih

end DiffPoly

section Specialization
open Filter
variable {R S B A : Type} [Ring R] [Ring S] [Ring B] {j : ℕ} {L : Filter A}

private def constG (L : Filter A) (R : Type) [Ring R] : R →+* Germ L R where
  toFun r := Germ.ofFun (fun _ => r)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def mapG (L : Filter A) (f : R →+* S) : Germ L R →+* Germ L S where
  toFun := Germ.map f
  map_zero' := by
    change Germ.ofFun (fun _ : A => f 0) = Germ.ofFun (fun _ => 0)
    rw [map_zero]
  map_one' := by
    change Germ.ofFun (fun _ : A => f 1) = Germ.ofFun (fun _ => 1)
    rw [map_one]
  map_add' := by
    intro x y
    induction x using Germ.inductionOn with
    | h x =>
      induction y using Germ.inductionOn with
      | h y =>
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall (fun i => map_add f (x i) (y i))
  map_mul' := by
    intro x y
    induction x using Germ.inductionOn with
    | h x =>
      induction y using Germ.inductionOn with
      | h y =>
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall (fun i => map_mul f (x i) (y i))

private lemma centralG (b : B) (h : ∀ y, Commute b y) (x : Germ L B) :
    Commute (constG L _ b) x := by
  induction x using Germ.inductionOn with
  | h x =>
    show _ * _ = _ * _
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun i => h (x i)

private noncomputable def polyG (g : S →+* Germ L R) :
    Polynomial S →+* Germ L (Polynomial R) :=
  Polynomial.eval₂RingHom' ((mapG L Polynomial.C).comp g) (constG L _ Polynomial.X)
    (fun s => (centralG (X : Polynomial R) (fun y => show X*y = y*X from Polynomial.X_mul) _).symm)

private lemma polyGMap (g : S →+* Germ L R) (f : R →+* S)
    (e : ∀ x, g (f x) = constG L R x) (p : Polynomial R) :
    polyG g (Polynomial.mapRingHom f p) = constG L _ p := by
  change polyG g (p.map f) = _
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [Polynomial.map_add,map_add,a,b,map_add]
  | monomial n r =>
    have c : polyG g (C (f r)) = mapG L C (g (f r)) := Polynomial.eval₂_C _ _
    have x : polyG g X = constG L _ X := Polynomial.eval₂_X _ _
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_X,map_mul,c,e,map_pow,x,map_mul,map_pow]
    rfl

private lemma towerGMap (g : S →+* Germ L R) (f : R →+* S)
    (e : ∀ x, g (f x) = constG L R x) (k : ℕ) :
    ∃ h : CentralPolynomial S k →+* Germ L (CentralPolynomial R k),
      ∀ x, h (towerMap f k x) = constG L _ x := by
  induction k with
  | zero => exact ⟨g,e⟩
  | succ k ih =>
    obtain ⟨h,eq⟩ := ih
    exact ⟨polyG h,polyGMap h _ eq⟩

private lemma hasRep (x : Germ L R) : ∃ v : A → R, Germ.coeRingHom L v = x :=
  Germ.inductionOn x fun v => ⟨v,rfl⟩

private lemma germSpecializes [L.NeBot] (f : R →+* S) (w : Fin j → S)
    (g : S →+* Germ L R) (e : ∀ x, g (f x) = constG L R x) : Specializes f w := by
  rintro a p ⟨v,h⟩
  choose b hb using fun i => hasRep (g (v i))
  choose x hx using fun i => hasRep (g (w i))
  have t : Germ.coeRingHom L (∑ i, b i * ((fun _ => p i) + x i * (fun _ => a))) =
      Germ.coeRingHom L 1 := by
    rw [map_one,← map_one g,← h]
    simp only [map_sum,map_mul,map_add,hb,hx,e]
    rfl
  obtain ⟨r,hr⟩ := (Germ.coe_eq.mp t).exists
  refine ⟨fun i => x i r,fun i => b i r,?_⟩
  simpa only [Finset.sum_apply,Pi.mul_apply,Pi.add_apply,Pi.one_apply] using hr

/-- A tuple of independent variables in a division ring of functions.
The coefficient map to germs permits specialization of any finite relation. -/
def GenericDivision (D : Type) [DivisionRing D] : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∃ (K : Type) (_ : DivisionRing K) (f : D →+* K) (w : Fin j → K)
    (Ω : Type) (F : Filter Ω) (_ : F.NeBot) (g : K →+* Germ F D),
      (∀ x, g (f x) = constG F D x) ∧ DifferentialTuple f w

private lemma genericRange (D : Type) [DivisionRing D] (h : GenericDivision D)
    (n m : ℕ) (hm : 3 ≤ m) : InRange (CentralPolynomial D n) m := by
  intro j l
  obtain ⟨K,r,f,w,Ω,F,ne,g,e,v⟩ := h j (by omega)
  obtain ⟨u,t⟩ := towerGMap g f e n
  letI := towerNoetherian K n
  letI := towerNontrivial K n
  letI := towerNoZero K n
  exact genericShorten (towerCenter K n) (by omega) (towerMap f n) _ (towerTuple v n)
    (germSpecializes _ _ u t)

theorem genericGeneration (D : Type) [DivisionRing D] (h : GenericDivision D)
    (n m : ℕ) (hm : 3 ≤ m)
    (X : (Matrix (Fin m) (Fin m) (CentralPolynomial D n))ˣ) :
    ∃ (d : Fin m → (CentralPolynomial D n)ˣ)
      (factors : List (Matrix (Fin m) (Fin m) (CentralPolynomial D n))),
      (∀ T ∈ factors, ∃ (i j : Fin m) (c : CentralPolynomial D n),
        i ≠ j ∧ T = 1 + Matrix.of (fun a b => if a = i ∧ b = j then c else 0)) ∧
      (X : Matrix (Fin m) (Fin m) (CentralPolynomial D n)) =
        Matrix.diagonal (fun i => (d i : CentralPolynomial D n)) * factors.prod := by
  obtain ⟨d,L,g,t⟩ := inRangeGeneration D n m (by omega) (genericRange D h n m hm) X
  refine ⟨d,L,?_,t⟩
  intro T v
  obtain ⟨i,j,c,ne,rfl⟩ := g T v
  refine ⟨i,j,c,ne,?_⟩
  apply congrArg (fun P : Matrix (Fin m) (Fin m) (CentralPolynomial D n) => 1 + P)
  apply Matrix.ext
  intro x y
  simp only [Matrix.single,Matrix.of_apply,eq_comm]

end Specialization

section Lines
open Filter
variable {D : Type} [DivisionRing D]

private noncomputable def atCenter (t : Subring.center D) : Polynomial D →+* D :=
  Polynomial.eval₂RingHom' (RingHom.id D) t.val (fun x => Subring.mem_center_iff.mp t.property x)

private lemma atC (t : Subring.center D) (x : D) : atCenter t (C x) = x :=
  Polynomial.eval₂_C _ _

private lemma atX (t : Subring.center D) : atCenter t X = t.val := Polynomial.eval₂_X _ _

private lemma centralFactor (t : Subring.center D) (p : Polynomial D) :
    X - C t.val ∣ p - C (atCenter t p) := by
  induction p using Polynomial.induction_on with
  | C r => rw [atC,sub_self]; exact dvd_zero _
  | add p q a b =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add a b
  | monomial n r h =>
    rw [pow_succ,← mul_assoc,map_mul,atX,map_mul]
    obtain ⟨q,e⟩ := h
    let a := C r * X ^ n
    change a - C (atCenter t a) = _ at e
    refine ⟨q*X + C (atCenter t a),?_⟩
    rw [mul_add,← mul_assoc,← e,sub_mul,sub_mul,X_mul,← map_mul,← map_mul]
    have c := Subring.mem_center_iff.mp t.property (atCenter t a)
    rw [c]
    abel

private lemma centralCofinite (p : Polynomial D) (n : p ≠ 0) :
    ∀ᶠ t : Subring.center D in cofinite, atCenter t p ≠ 0 := by
  induction p using Polynomial.degree_lt_wf.induction with
  | h p ih =>
    by_cases a : ∃ t : Subring.center D, atCenter t p = 0
    · obtain ⟨s,e⟩ := a
      have d := centralFactor s p
      rw [e,map_zero,sub_zero] at d
      obtain ⟨q,rfl⟩ := d
      have nz : q ≠ 0 := right_ne_zero_of_mul n
      have lt : q.degree < ((X - C s.val)*q).degree := by
        rw [degree_mul,degree_X_sub_C,add_comm,← degree_mul_X]
        exact degree_lt_degree_mul_X nz
      filter_upwards [ih q lt nz,show ∀ᶠ t : Subring.center D in cofinite, t ≠ s from
        eventually_cofinite_ne s] with t nt ne
      rw [map_mul,map_sub,atX,atC]
      exact mul_ne_zero (sub_ne_zero.mpr fun e => ne (Subtype.ext e)) nt
    exact Eventually.of_forall (fun t e => a ⟨t,e⟩)

private lemma commonLeft (p q : Polynomial D) (n : q ≠ 0) :
    ∃ r s : Polynomial D, r ≠ 0 ∧ r*p = s*q := by
  letI := polyNoetherian (R := D)
  obtain ⟨v,h,e⟩ := rowRelation (by decide : 2 ≤ 2) ![p,q]
  simp [Fin.sum_univ_two] at e
  refine ⟨v 0,-v 1,?_,?_⟩
  · intro a
    rw [a,zero_mul,zero_add] at e
    have b := (mul_eq_zero.mp e).resolve_right n
    exact h (by ext i; fin_cases i <;> simp [a,b])
  · rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left e

private def Expansion (x : Subring.center D → D) (y : PowerSeries D) : Prop :=
  ∃ p q : Polynomial D, q ≠ 0 ∧
    (∀ᶠ t : Subring.center D in cofinite, atCenter t q * x t = atCenter t p) ∧
    (q : PowerSeries D) * y = p

private lemma expandPolynomial (p : Polynomial D) :
    Expansion (fun t => atCenter t p) (p : PowerSeries D) :=
  ⟨p,1,one_ne_zero,Eventually.of_forall (fun _ => by rw [map_one,one_mul]),
    by rw [Polynomial.coe_one,one_mul]⟩

private lemma expandAdd {x z : Subring.center D → D} {y w : PowerSeries D}
    (a : Expansion x y) (b : Expansion z w) : Expansion (fun t => x t + z t) (y+w) := by
  obtain ⟨p,q,n,h,e⟩ := a
  obtain ⟨r,s,m,l,k⟩ := b
  obtain ⟨u,v,d,f⟩ := commonLeft q s m
  refine ⟨u*p+v*r,u*q,mul_ne_zero d n,?_,?_⟩
  · filter_upwards [h,l] with t i j
    rw [mul_add,map_add,map_mul (atCenter t) u p,map_mul (atCenter t) v r,← i,← j,← mul_assoc,← mul_assoc,← map_mul,← map_mul,f]
  · rw [mul_add,Polynomial.coe_add,Polynomial.coe_mul u p,Polynomial.coe_mul v r,← e,← k,
      ← mul_assoc,← mul_assoc,← Polynomial.coe_mul,← Polynomial.coe_mul,f]

private lemma expandMul {x z : Subring.center D → D} {y w : PowerSeries D}
    (a : Expansion x y) (b : Expansion z w) : Expansion (fun t => x t * z t) (y*w) := by
  obtain ⟨p,q,n,h,e⟩ := a
  obtain ⟨r,s,m,l,k⟩ := b
  obtain ⟨u,v,d,f⟩ := commonLeft p s m
  refine ⟨v*r,u*q,mul_ne_zero d n,?_,?_⟩
  · filter_upwards [h,l] with t i j
    rw [map_mul,map_mul,mul_assoc,← mul_assoc (atCenter t q),i,← mul_assoc,← map_mul,f,
      map_mul,mul_assoc,j]
  · rw [Polynomial.coe_mul,Polynomial.coe_mul,mul_assoc,← mul_assoc (q : PowerSeries D),e,
      ← mul_assoc,← Polynomial.coe_mul,f,Polynomial.coe_mul,mul_assoc,k]

private lemma expansionNonzero {x : Subring.center D → D} {y : PowerSeries D}
    (a : Expansion x y) (h : y ≠ 0) : ∀ᶠ t in cofinite, x t ≠ 0 := by
  obtain ⟨p,q,n,l,e⟩ := a
  have pn : p ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (show (q : PowerSeries D) ≠ 0 by simpa using n) h e
  filter_upwards [l,centralCofinite p pn] with t ht nt
  intro z
  rw [z,mul_zero] at ht
  exact nt ht.symm

private lemma expandInverse {x : Subring.center D → D} {y w : PowerSeries D}
    (a : Expansion x y) (e : y*w=1) : Expansion (fun t => (x t)⁻¹) w := by
  have u := expansionNonzero a (left_ne_zero_of_mul_eq_one e)
  obtain ⟨p,q,n,l,r⟩ := a
  have k : (p : PowerSeries D)*w=q := by rw [← r,mul_assoc,e,mul_one]
  refine ⟨q,p,?_,?_,k⟩
  · intro z
    rw [z,Polynomial.coe_zero,zero_mul] at k
    exact n ((Polynomial.coe_injective D) k.symm)
  · filter_upwards [u,l] with t ht h
    rw [← h,mul_assoc,mul_inv_cancel₀ ht,mul_one]

end Lines

section OpenLines
open Filter
variable {D : Type} [DivisionRing D] {j : ℕ}

private def lineThrough (x v : Fin j → D) (t : Subring.center D) : Fin j → D :=
  fun k => x k + t.val * v k

private def LineOpen (U : Set (Fin j → D)) :=
  ∀ x ∈ U, ∀ v, ∀ᶠ t in cofinite, lineThrough x v t ∈ U

private lemma interHits [Infinite (Subring.center D)] {U V : Set (Fin j → D)}
    (u : LineOpen U) (v : LineOpen V) (a : U.Nonempty) (b : V.Nonempty) : (U ∩ V).Nonempty := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  have ht : Tendsto (fun z : Subring.center D => 1-z) cofinite cofinite :=
    (show Function.Injective (fun z : Subring.center D => 1-z) from
      fun _ _ h => sub_right_inj.mp h).tendsto_cofinite
  obtain ⟨t,g,h⟩ := ((u _ hx (y-x)).and (ht.eventually (v _ hy (x-y)))).exists
  refine ⟨_,g,?_⟩
  have eq : lineThrough x (y-x) t = lineThrough y (x-y) (1-t) := by
    ext k
    change x k + (t:D)*(y k - x k) = y k + (1-(t:D))*(x k - y k)
    rw [sub_mul,one_mul,mul_sub,mul_sub]
    abel
  rwa [eq]

private def lineFilter (D : Type) [DivisionRing D] [Infinite (Subring.center D)] (j : ℕ) :
    Filter (Fin j → D) where
  sets := {s | ∃ U, LineOpen U ∧ U.Nonempty ∧ U ⊆ s}
  univ_sets := ⟨Set.univ,fun _ _ _ => Eventually.of_forall fun _ => trivial,Set.univ_nonempty,
    Set.Subset.rfl⟩
  sets_of_superset := by
    rintro _ _ ⟨U,u,a,h⟩ l
    exact ⟨U,u,a,h.trans l⟩
  inter_sets := by
    rintro _ _ ⟨U,u,a,h⟩ ⟨V,v,b,l⟩
    exact ⟨U ∩ V,fun x hx t => (u x hx.1 t).and (v x hx.2 t),
      interHits u v a b,Set.inter_subset_inter h l⟩

variable [Infinite (Subring.center D)]

private lemma lineProper (D : Type) [DivisionRing D] [Infinite (Subring.center D)] (j : ℕ) :
    (lineFilter D j).NeBot := by
  rw [Filter.neBot_iff,Ne,← Filter.empty_mem_iff_bot]
  rintro ⟨U,_,⟨x,hx⟩,h⟩
  exact h hx

private lemma alongGeneric {P : (Fin j → D) → Prop} (h : ∀ᶠ x in lineFilter D j, P x) :
    ∀ᶠ x in lineFilter D j, ∀ v, ∀ᶠ t in cofinite, P (lineThrough x v t) := by
  obtain ⟨U,u,a,l⟩ := h
  exact ⟨U,u,a,fun x hx v => (u x hx v).mono fun _ e => l e⟩

private def HasSlope (f : (Fin j → D) → D) (d : (Fin j → D) → (Fin j → D) → D) :=
  ∀ᶠ x in lineFilter D j, ∀ v, ∃ y : PowerSeries D,
    Expansion (fun t => f (lineThrough x v t)) y ∧ PowerSeries.constantCoeff y = f x ∧
    PowerSeries.coeff 1 y = d x v

private lemma slopeZeros {f : (Fin j → D) → D} {d} (h : HasSlope f d)
    (z : ∀ᶠ x in lineFilter D j, f x = 0) :
    ∀ᶠ x in lineFilter D j, ∀ v, d x v = 0 := by
  filter_upwards [h,alongGeneric z] with x u w
  intro v
  obtain ⟨y,a,_,b⟩ := u v
  by_cases e : y = 0
  · rw [← b,e,map_zero]
  obtain ⟨t,r,g⟩ := ((expansionNonzero a e).and (w v)).exists
  exact (r g).elim

private lemma slopeDichotomy {f : (Fin j → D) → D} {d} (h : HasSlope f d)
    (z : ¬ ∀ᶠ x in lineFilter D j, f x = 0) :
    ∀ᶠ x in lineFilter D j, f x ≠ 0 := by
  obtain ⟨U,u,a,l⟩ := h
  let V := U ∩ {x | f x ≠ 0}
  have b : V.Nonempty := by
    by_contra bad
    exact z ⟨U,u,a,fun x hx => Classical.byContradiction fun e => bad ⟨x,hx,e⟩⟩
  refine ⟨V,?_,b,Set.inter_subset_right⟩
  intro x hx v
  obtain ⟨y,g,c,_⟩ := l hx.1 v
  have e : y ≠ 0 := by intro eq; exact hx.2 (by rw [← c,eq,map_zero])
  exact (u x hx.1 v).and (expansionNonzero g e)

end OpenLines

section Slopes
open Filter
variable {D : Type} [DivisionRing D] [Infinite (Subring.center D)] {j : ℕ}
  {f g : (Fin j → D) → D} {d e : (Fin j → D) → (Fin j → D) → D}

private lemma slopeC (r : D) : HasSlope (j := j) (fun _ => r) (fun _ _ => 0) := by
  refine Eventually.of_forall fun x v => ⟨PowerSeries.C r,?_,by simp,by simp⟩
  simpa only [atC,Polynomial.coe_C] using expandPolynomial (C r)

private lemma slopeVar (i : Fin j) :
    HasSlope (D := D) (fun x => x i) (fun _ v => v i) := by
  refine Eventually.of_forall fun x v => ⟨PowerSeries.C (x i) + PowerSeries.X * PowerSeries.C (v i),
    ?_,by simp,?_⟩
  · let u : Polynomial D := C (x i) + X*C (v i)
    have he := expandPolynomial u
    have z : (fun t => atCenter t u) = (fun t => lineThrough x v t i) := by
      funext t
      unfold u
      rw [map_add,atC,map_mul,atX,atC]
      rfl
    rw [z] at he
    have r : (u : PowerSeries D) = PowerSeries.C (x i) + PowerSeries.X * PowerSeries.C (v i) := by
      unfold u
      erw [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_C,Polynomial.coe_C]
    rw [r] at he
    exact he
  · rw [map_add,PowerSeries.coeff_mul_C,PowerSeries.coeff_one_X,one_mul]
    simp

private lemma slopeAdd (a : HasSlope f d) (b : HasSlope g e) :
    HasSlope (fun x => f x + g x) (fun x v => d x v + e x v) := by
  filter_upwards [a,b] with x h k
  intro v
  obtain ⟨s,l,m,n⟩ := h v
  obtain ⟨t,r,u,w⟩ := k v
  exact ⟨_,expandAdd l r,by rw [map_add,m,u],by rw [map_add,n,w]⟩

private lemma powerFirst (s t : PowerSeries D) :
    PowerSeries.coeff 1 (s*t) = PowerSeries.coeff 1 s * PowerSeries.constantCoeff t +
      PowerSeries.constantCoeff s * PowerSeries.coeff 1 t := by
  have a : Finset.HasAntidiagonal.antidiagonal 1 = ({(0,1),(1,0)} : Finset (ℕ × ℕ)) := rfl
  rw [PowerSeries.coeff_mul,a,Finset.sum_insert,Finset.sum_singleton,add_comm]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · decide

private lemma slopeMul (a : HasSlope f d) (b : HasSlope g e) :
    HasSlope (fun x => f x * g x) (fun x v => d x v * g x + f x * e x v) := by
  filter_upwards [a,b] with x h k
  intro v
  obtain ⟨s,l,m,n⟩ := h v
  obtain ⟨t,r,u,w⟩ := k v
  exact ⟨_,expandMul l r,by rw [map_mul,m,u],by rw [powerFirst,n,w,m,u]⟩

private lemma slopeNeg (a : HasSlope f d) :
    HasSlope (fun x => -f x) (fun x v => -d x v) := by
  simpa using slopeMul (slopeC (-1)) a

private lemma slopeInv (a : HasSlope f d)
    (nz : ¬ ∀ᶠ x in lineFilter D j, f x = 0) :
    HasSlope (fun x => (f x)⁻¹) (fun x v => -((f x)⁻¹ * d x v * (f x)⁻¹)) := by
  filter_upwards [a,slopeDichotomy a nz] with x h k
  intro v
  obtain ⟨s,l,m,n⟩ := h v
  have unit : IsUnit s := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [m]; exact isUnit_iff_ne_zero.mpr k)
  obtain ⟨t,r,_⟩ := isUnit_iff_exists.mp unit
  have u : PowerSeries.constantCoeff t = (f x)⁻¹ := by
    apply (isUnit_iff_ne_zero.mpr k).mul_left_cancel
    rw [mul_inv_cancel₀ k,← m,← map_mul,r,map_one]
  refine ⟨t,expandInverse l r,u,?_⟩
  have y := congrArg (PowerSeries.coeff 1) r
  rw [powerFirst,n,u,m,PowerSeries.coeff_one,if_neg (by decide)] at y
  apply (isUnit_iff_ne_zero.mpr k).mul_left_cancel
  rw [mul_neg,← mul_assoc,← mul_assoc,mul_inv_cancel₀ k,one_mul]
  exact eq_neg_of_add_eq_zero_right y

private lemma slopeUnique (a : HasSlope f d) (b : HasSlope g e)
    (z : f =ᶠ[lineFilter D j] g) :
    ∀ᶠ x in lineFilter D j, ∀ v, d x v = e x v := by
  have u := slopeZeros (slopeAdd a (slopeNeg b)) (z.mono fun x h => by simp [h])
  exact u.mono fun x h v => sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h v)

end Slopes

section GermField
open Filter
variable {D : Type} [DivisionRing D] [Infinite (Subring.center D)] {j : ℕ}

private abbrev LinesAt (D : Type) [DivisionRing D] [Infinite (Subring.center D)] (j : ℕ) :=
  Germ (lineFilter D j) D

private def gl (p : (Fin j → D) → D) : LinesAt D j := Germ.ofFun p

private inductive RationalG : LinesAt D j → Prop
  | c (a : D) : RationalG (gl (fun _ => a))
  | w (i : Fin j) : RationalG (gl (fun x => x i))
  | add {a b} : RationalG a → RationalG b → RationalG (a+b)
  | neg {a} : RationalG a → RationalG (-a)
  | mul {a b} : RationalG a → RationalG b → RationalG (a*b)
  | inv {a} : RationalG a → a ≠ 0 → RationalG a⁻¹

private def rats (D : Type) [DivisionRing D] [Infinite (Subring.center D)] (j : ℕ) :
    Subring (LinesAt D j) where
  carrier := {a | RationalG a}
  zero_mem' := .c 0
  one_mem' := .c 1
  add_mem' := fun a b => RationalG.add a b
  neg_mem' := fun a => RationalG.neg a
  mul_mem' := fun a b => RationalG.mul a b

private lemma glNZ {p : (Fin j → D) → D} (h : gl p ≠ 0) :
    ¬ ∀ᶠ x in lineFilter D j, p x = 0 := fun a => h (Germ.coe_eq.mpr a)

private lemma hasSlopeRational {x : LinesAt D j} (h : RationalG x) :
    ∃ p d, HasSlope (D := D) (j := j) p d ∧ gl p = x := by
  induction h with
  | c a => exact ⟨_,_,slopeC a,rfl⟩
  | w i => exact ⟨_,_,slopeVar i,rfl⟩
  | add _ _ l r =>
    obtain ⟨p,d,a,rfl⟩ := l
    obtain ⟨q,e,b,rfl⟩ := r
    exact ⟨_,_,slopeAdd a b,rfl⟩
  | mul _ _ l r =>
    obtain ⟨p,d,a,rfl⟩ := l
    obtain ⟨q,e,b,rfl⟩ := r
    exact ⟨_,_,slopeMul a b,rfl⟩
  | neg _ l =>
    obtain ⟨p,d,a,rfl⟩ := l
    exact ⟨_,_,slopeNeg a,rfl⟩
  | inv _ nz l =>
    obtain ⟨p,d,a,rfl⟩ := l
    exact ⟨_,_,slopeInv a (glNZ nz),rfl⟩

private lemma rationalUnits (x : rats D j) (h : x ≠ 0) : IsUnit x := by
  have g : x.val ≠ 0 := fun e => h (Subtype.ext e)
  let y : rats D j := ⟨x.val⁻¹,RationalG.inv x.property g⟩
  obtain ⟨p,d,a,e⟩ := hasSlopeRational x.property
  have u := slopeDichotomy a (glNZ (e.symm ▸ g))
  refine ⟨⟨x,y,?_,?_⟩,rfl⟩
  · apply Subtype.ext
    change x.val*x.val⁻¹ = 1
    rw [← e]
    exact Germ.coe_eq.mpr (u.mono fun _ hz => mul_inv_cancel₀ hz)
  · apply Subtype.ext
    change x.val⁻¹*x.val = 1
    rw [← e]
    exact Germ.coe_eq.mpr (u.mono fun _ hz => inv_mul_cancel₀ hz)

private noncomputable def ratDivision (D : Type) [DivisionRing D] [Infinite (Subring.center D)] (j : ℕ) :
    DivisionRing (rats D j) := by
  letI := lineProper D j
  exact divisionFromUnits _ rationalUnits

private def ratConst (D : Type) [DivisionRing D] [Infinite (Subring.center D)] (j : ℕ) :
    D →+* rats D j where
  toFun x := ⟨gl (fun _ => x),RationalG.c x⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def ratVar (D : Type) [DivisionRing D] [Infinite (Subring.center D)] (i : Fin j) : rats D j :=
  ⟨_,RationalG.w i⟩

private def DerivRep (i : Fin j) (x : rats D j) (T : rats D j → rats D j) :=
  ∃ p d, HasSlope (D := D) (j := j) p d ∧ gl p = x.val ∧
    ∀ (u : rats D j) (q : (Fin j → D) → D), gl q = u.val →
      gl (fun y => d y (Pi.single i (q y))) = (T u).val

private lemma repUnique {i : Fin j} {x : rats D j} {T U : rats D j → rats D j}
    (a : DerivRep i x T) (b : DerivRep i x U) : T = U := by
  obtain ⟨p,d,h,t,v⟩ := a
  obtain ⟨r,e,k,w,z⟩ := b
  funext u
  obtain ⟨q,s⟩ := hasRep u.val
  apply Subtype.ext
  rw [← v u q s,← z u q s]
  exact Germ.coe_eq.mpr ((slopeUnique h k (Germ.coe_eq.mp (t.trans w.symm))).mono
    fun y hy => hy (Pi.single i (q y)))

private lemma repConst (i : Fin j) (a : D) :
    DerivRep i (ratConst D j a) (fun _ => 0) :=
  ⟨_,_,slopeC a,rfl,fun _ _ _ => rfl⟩

private lemma repVar (i k : Fin j) :
    DerivRep i (ratVar D k) (fun u => if k = i then u else 0) := by
  refine ⟨_,_,slopeVar k,rfl,?_⟩
  intro u q s
  by_cases e : k = i
  · subst k
    simpa using s
  · simp [e]
    rfl

private lemma repAdd {i : Fin j} {x y : rats D j} {T U : rats D j → rats D j}
    (a : DerivRep i x T) (b : DerivRep i y U) :
    DerivRep i (x+y) (fun u => T u + U u) := by
  obtain ⟨p,d,h,t,v⟩ := a
  obtain ⟨r,e,k,w,z⟩ := b
  refine ⟨_,_,slopeAdd h k,congrArg₂ (· + ·) t w,?_⟩
  exact fun u q s => congrArg₂ (· + ·) (v u q s) (z u q s)

private lemma repNeg {i : Fin j} {x : rats D j} {T : rats D j → rats D j}
    (a : DerivRep i x T) : DerivRep i (-x) (fun u => -T u) := by
  obtain ⟨p,d,h,t,v⟩ := a
  exact ⟨_,_,slopeNeg h,congrArg Neg.neg t,fun u q s => congrArg Neg.neg (v u q s)⟩

private lemma repMul {i : Fin j} {x y : rats D j} {T U : rats D j → rats D j}
    (a : DerivRep i x T) (b : DerivRep i y U) :
    DerivRep i (x*y) (fun u => T u * y + x * U u) := by
  obtain ⟨p,d,h,t,v⟩ := a
  obtain ⟨r,e,k,w,z⟩ := b
  refine ⟨_,_,slopeMul h k,congrArg₂ (· * ·) t w,?_⟩
  exact fun u q s => congrArg₂ (· + ·) (congrArg₂ (· * ·) (v u q s) w)
    (congrArg₂ (· * ·) t (z u q s))

private lemma repInv {i : Fin j} {x : rats D j} {T : rats D j → rats D j}
    (a : DerivRep i x T) (n : x.val ≠ 0) :
    let y : rats D j := ⟨x.val⁻¹,RationalG.inv x.property n⟩
    DerivRep i y (fun u => -(y * T u * y)) := by
  obtain ⟨p,d,h,t,v⟩ := a
  refine ⟨_,_,slopeInv h (glNZ (t.symm ▸ n)),congrArg Inv.inv t,?_⟩
  exact fun u q s => congrArg Neg.neg (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg Inv.inv t) (v u q s)) (congrArg Inv.inv t))

end GermField

section Operators
variable {K : Type} [Ring K]

private inductive ElemOp : (K → K) → Prop
  | id : ElemOp (fun x => x)
  | zero : ElemOp (fun _ => 0)
  | add {f g} : ElemOp f → ElemOp g → ElemOp (fun x => f x + g x)
  | left (a : K) {f} : ElemOp f → ElemOp (fun x => a * f x)
  | right (a : K) {f} : ElemOp f → ElemOp (fun x => f x * a)

private lemma opNeg {f : K → K} (h : ElemOp f) : ElemOp (fun x => -f x) := by
  simpa using ElemOp.left (-1) h

private lemma opSub {f g : K → K} (h : ElemOp f) (b : ElemOp g) :
    ElemOp (fun x => f x - g x) := by simpa only [sub_eq_add_neg] using h.add (opNeg b)

private lemma opExpand {f : K → K} (h : ElemOp f) :
    ∃ (I : Type) (_ : Fintype I) (a b : I → K), ∀ x, f x = ∑ i, a i * x * b i := by
  induction h with
  | id => exact ⟨Fin 1,inferInstance,fun _ => 1,fun _ => 1,by simp⟩
  | zero => exact ⟨Fin 0,inferInstance,fun _ => 0,fun _ => 0,by simp⟩
  | add _ _ l r =>
    obtain ⟨I,i,a,b,e⟩ := l
    obtain ⟨J,j,c,d,v⟩ := r
    exact ⟨I ⊕ J,inferInstance,Sum.elim a c,Sum.elim b d,fun x => by
      rw [Fintype.sum_sum_type]; exact congrArg₂ (· + ·) (e x) (v x)⟩
  | left r _ ih =>
    obtain ⟨I,i,a,b,e⟩ := ih
    exact ⟨I,i,fun k => r * a k,b,fun x => by simp only [e,Finset.mul_sum,mul_assoc]⟩
  | right r _ ih =>
    obtain ⟨I,i,a,b,e⟩ := ih
    exact ⟨I,i,a,fun k => b k * r,fun x => by simp only [e,Finset.sum_mul,mul_assoc]⟩

private lemma opCenter {f : K → K} (h : ElemOp f) (x y z : K) (c : ∀ r, Commute z r) :
    f (x-y*z) = f x - f y*z := by
  induction h with
  | id => rfl
  | zero => simp
  | add _ _ u v => dsimp only; rw [u,v,add_mul]; abel
  | left r _ ih => dsimp only; rw [ih,mul_sub,mul_assoc]
  | right r _ ih => dsimp only; rw [ih,sub_mul,mul_assoc,(c r).eq,← mul_assoc]

private lemma opComm {f : K → K} (h : ElemOp f) {I : Type} (s : Finset I) (a b : I → K)
    (y : K) (t : ∀ x, y * (∑ i ∈ s, a i*x*b i) = (∑ i ∈ s, a i*x*b i) * y) (x : K) :
    (∑ i ∈ s, f (y*a i)*x*b i) = (∑ i ∈ s, f (a i)*x*b i) * y := by
  induction h generalizing x with
  | id => simpa only [Finset.mul_sum,mul_assoc] using t x
  | zero => simp
  | add _ _ u v => simp only [add_mul,Finset.sum_add_distrib,u,v]
  | left r _ ih =>
    have g := congrArg (fun z => r * z) (ih x)
    simpa only [Finset.mul_sum,← mul_assoc] using g
  | right r _ ih => simpa only [mul_assoc] using ih (r*x)

private lemma opPure {f : K → K} (h : ElemOp f) {I : Type} (s : Finset I) (a b : I → K)
    (y c d : K) (t : ∀ x, (∑ i ∈ s, a i*x*b i) = c*x*d) (x : K) :
    (∑ i ∈ s, f (y*a i)*x*b i) = f (y*c)*x*d := by
  induction h generalizing x with
  | id => simpa only [Finset.mul_sum,mul_assoc] using congrArg (fun z => y*z) (t x)
  | zero => simp
  | add _ _ u v => simp only [add_mul,Finset.sum_add_distrib,u,v]
  | left r _ ih => simpa only [Finset.mul_sum,mul_assoc] using congrArg (fun z => r*z) (ih x)
  | right r _ ih => simpa only [mul_assoc] using ih (r*x)

end Operators

section Density
variable {K : Type} [DivisionRing K]

private lemma opSeparate (s : Finset K) (x : K)
    (hx : x ∉ Submodule.span (Subring.center K) (s : Set K)) :
    ∃ f : K → K, ElemOp f ∧ (∀ a ∈ s, f a = 0) ∧ f x ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨_,.id,by simp,?_⟩
    intro h
    exact hx (h ▸ Submodule.zero_mem _)
  | @insert a s ha ih =>
    let W := Submodule.span (Subring.center K) (↑(insert a s) : Set K)
    have l : Submodule.span (Subring.center K) (s : Set K) ≤ W :=
      Submodule.span_mono (show (s : Set K) ⊆ ↑(insert a s) from fun _ h => Finset.mem_insert_of_mem h)
    obtain ⟨f,h,u,v⟩ := ih x (fun t => hx (l t))
    by_cases b : f a = 0
    · exact ⟨f,h,by simpa [b] using u,v⟩
    let g := fun z => (f a)⁻¹ * f z
    have hg : ElemOp g := .left _ h
    have ga : g a = 1 := inv_mul_cancel₀ b
    have gs (y) (hy : y ∈ s) : g y = 0 := by simp [g,u _ hy]
    by_cases c : ∀ y, Commute (g x) y
    · have y : x - a * g x ∉ Submodule.span (Subring.center K) (s : Set K) := by
        intro t
        have am : a ∈ W := Submodule.subset_span (Finset.mem_insert_self ..)
        let z : Subring.center K := ⟨g x,Subring.mem_center_iff.mpr fun r => (c r).symm.eq⟩
        have q : a * g x ∈ W := by rw [← (c a).eq]; exact W.smul_mem z am
        exact hx (by simpa only [sub_add_cancel] using W.add_mem (l t) q)
      obtain ⟨k,r,t,nz⟩ := ih _ y
      refine ⟨_,opSub r (.left (k a) hg),?_,?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · simp [ga]
        · simp [t y hy,gs y hy]
      · rw [opCenter r _ _ _ c] at nz
        exact nz
    · obtain ⟨z,p⟩ := not_forall.mp c
      refine ⟨_,opSub (.right z hg) (.left z hg),?_,sub_ne_zero.mpr p⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · simp [ga]
      · simp [gs y hy]

private lemma opDetect {I : Type} (s : Finset I) (a b : I → K) (f : K → K) (h : ElemOp f)
    (e : ∀ y x, ∑ i ∈ s, f (y*a i)*x*b i = 0)
    (nz : ∃ x, ∑ i ∈ s, a i*x*b i ≠ 0) (z : K) : f z = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    let T := fun x => ∑ i ∈ s, a i*x*b i
    obtain ⟨x,hx⟩ := nz
    have u : ∃ j ∈ s, b j ≠ 0 := by
      by_contra! v
      exact hx (Finset.sum_eq_zero fun i hi => by rw [v i hi,mul_zero])
    obtain ⟨j,hj,q⟩ := u
    by_cases p : ∀ y x, T (x*y) = T x * ((b j)⁻¹*y*b j)
    · let c := T 1 * (b j)⁻¹
      have t (v : K) : T v = c*v*b j := by
        simpa only [T,c,one_mul,mul_assoc] using p v 1
      have cn : c ≠ 0 := by
        intro l
        change T x ≠ 0 at hx
        rw [t,l,zero_mul,zero_mul] at hx
        contradiction
      have w := opPure h s a b (z*c⁻¹) c (b j) t 1
      rw [e,mul_assoc z,inv_mul_cancel₀ cn,mul_one,mul_one] at w
      exact (mul_eq_zero.mp w.symm).resolve_right q
    push Not at p
    obtain ⟨y,v,l⟩ := p
    let r := (b j)⁻¹*y*b j
    let d := fun i => y*b i - b i*r
    have dj : d j = 0 := by simp [d,r,← mul_assoc,q]
    have g (w : I → K) (k : K) :
        (∑ i ∈ s.erase j, w i*k*d i) =
        (∑ i ∈ s, w i*(k*y)*b i) - (∑ i ∈ s, w i*k*b i) * r := by
      have g0 : (∑ i ∈ s, w i*k*d i) = ∑ i ∈ s.erase j, w i*k*d i := by
        rw [← Finset.add_sum_erase s _ hj,dj,mul_zero,zero_add]
      rw [← g0]
      simp only [d,mul_sub,mul_assoc,Finset.sum_sub_distrib,Finset.sum_mul]
    refine ih _ (Finset.erase_ssubset hj) d ?_ ⟨v,?_⟩
    · intro t k
      rw [g (fun i => f (t*a i)),e,e,zero_mul,sub_zero]
    · rw [g a]
      exact sub_ne_zero.mpr l

private lemma opFinite {f : K → K} (h : ElemOp f) (c : ∀ x y, Commute (f x) y)
    (x : K) (n : f x ≠ 0) : Module.Finite (Subring.center K) K := by
  classical
  obtain ⟨I,i,a,b,t⟩ := opExpand h
  let s := Finset.univ.image a
  refine ⟨⟨s,top_unique ?_⟩⟩
  intro z _
  by_contra hz
  obtain ⟨g,u,w,v⟩ := opSeparate s z hz
  refine v (opDetect Finset.univ a b g u ?_ ⟨x,by rwa [← t]⟩ z)
  intro y r
  have eq (l : K) : y * (∑ i, a i*l*b i) = (∑ i, a i*l*b i) * y := by
    rw [← t]; exact (c l y).symm
  rw [opComm u _ a b y eq]
  simp [fun i => w (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))]

end Density

section OpTransfer
variable {D K : Type} [DivisionRing D] [DivisionRing K]

private lemma extendOp (f : D →+* K) {e : D → D} (h : ElemOp e) :
    ∃ g : K → K, ElemOp g ∧ ∀ x, g (f x) = f (e x) := by
  induction h with
  | id => exact ⟨_,.id,fun _ => rfl⟩
  | zero => exact ⟨_,.zero,fun _ => (map_zero f).symm⟩
  | add _ _ a b =>
    obtain ⟨g,u,v⟩ := a
    obtain ⟨l,c,d⟩ := b
    exact ⟨_,u.add c,fun x => by rw [v,d,map_add]⟩
  | left a _ ih =>
    obtain ⟨g,u,v⟩ := ih
    exact ⟨_,.left (f a) u,fun x => by rw [v,map_mul]⟩
  | right a _ ih =>
    obtain ⟨g,u,v⟩ := ih
    exact ⟨_,.right (f a) u,fun x => by rw [v,map_mul]⟩

private lemma opSpan {e : K → K} (h : ElemOp e) (s : Finset K) (hs : ∀ x ∈ s, e x = 0)
    (x : K) (hx : x ∈ Submodule.span (Subring.center K) (s : Set K)) : e x = 0 := by
  obtain ⟨I,i,a,b,t⟩ := opExpand h
  refine Submodule.span_induction (hx := hx) hs ?_ ?_ ?_
  · simp [t]
  · intro x y _ _ u v
    have z : e (x+y) = e x + e y := by simp only [t,mul_add,add_mul,Finset.sum_add_distrib]
    rw [z,u,v,zero_add]
  · intro r x _ u
    have z : e (r.val*x) = r.val * e x := by
      rw [t,t,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc,Subring.mem_center_iff.mp r.property]
      simp only [mul_assoc]
    change e (r.val*x) = 0
    rw [z,u,mul_zero]

private lemma finitePull (f : D →+* K) (h : Module.Finite (Subring.center K) K) :
    Module.Finite (Subring.center D) D := by
  classical
  letI : Field (Subring.center K) := (IsSimpleRing.isField_center K).toField
  let V := Submodule.span (Subring.center K) (Set.range f)
  have fg : V.FG := IsNoetherian.noetherian V
  obtain ⟨t,sub,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  choose a ha using fun y : t => sub y.property
  let s := Finset.univ.image a
  refine ⟨⟨s,top_unique ?_⟩⟩
  intro x _
  by_contra bad
  obtain ⟨e,u,w,v⟩ := opSeparate s x bad
  obtain ⟨g,l,k⟩ := extendOp f u
  have gt (y) (hy : y ∈ t) : g y = 0 := by
    let b : t := ⟨y,hy⟩
    have m : f (a b) = y := ha b
    rw [← m,k,w _ (Finset.mem_image_of_mem a (Finset.mem_univ b)),map_zero]
  have p : f x ∈ Submodule.span (Subring.center K) (t : Set K) := by
    rw [← eq]
    exact Submodule.subset_span (Set.mem_range_self x)
  have r := opSpan l t gt _ p
  rw [k] at r
  exact v (f.injective (r.trans (map_zero f).symm))

end OpTransfer

section DerivativeField
open Filter
variable {D : Type} [DivisionRing D] [Infinite (Subring.center D)] {j : ℕ}

private lemma repOperator (i : Fin j) {x : LinesAt D j} (h : RationalG x) :
    ∃ T : rats D j → rats D j, ElemOp T ∧ DerivRep i ⟨x,h⟩ T := by
  induction h with
  | c a => exact ⟨_,.zero,repConst i a⟩
  | w k =>
    refine ⟨_,?_,repVar i k⟩
    by_cases e : k = i
    · simpa [e] using (ElemOp.id (K := rats D j))
    · simpa [e] using (ElemOp.zero (K := rats D j))
  | add _ _ a b =>
    obtain ⟨T,t,u⟩ := a
    obtain ⟨U,r,v⟩ := b
    exact ⟨_,t.add r,repAdd u v⟩
  | neg _ a =>
    obtain ⟨T,t,u⟩ := a
    exact ⟨_,opNeg t,repNeg u⟩
  | @mul x y hx hy a b =>
    obtain ⟨T,t,u⟩ := a
    obtain ⟨U,r,v⟩ := b
    exact ⟨_,(ElemOp.right ⟨y,hy⟩ t).add (.left ⟨x,hx⟩ r),repMul u v⟩
  | @inv x hx n a =>
    obtain ⟨T,t,u⟩ := a
    let y : rats D j := ⟨x⁻¹,RationalG.inv hx n⟩
    exact ⟨_,opNeg (.right y (.left y t)),repInv u n⟩

private lemma derivationCentral {K : Type} [Ring K] (d : K →+ K) (h : Leibniz d)
    (z : K) (c : ∀ y, Commute z y) (y : K) : Commute (d z) y := by
  have t := congrArg d (c y).eq
  rw [h,h,(c (d y)).eq,add_comm (d y * z)] at t
  exact add_right_cancel t

private lemma freeRats (D : Type) [DivisionRing D] [Infinite (Subring.center D)]
    (h : ¬ Module.Finite (Subring.center D) D) (j : ℕ) :
    DifferentialTuple (ratConst D j) (ratVar D) := by
  letI : DivisionRing (rats D j) := ratDivision D j
  intro i
  choose T e t using (fun x : rats D j => repOperator i (x := x.val) x.property)
  have r (x : rats D j) : DerivRep i x (T x) := t x
  have a (x y : rats D j) : T (x+y) = fun u => T x u + T y u :=
    repUnique (r _) (repAdd (r x) (r y))
  have m (x y : rats D j) : T (x*y) = fun u => T x u * y + x * T y u :=
    repUnique (r _) (repMul (r x) (r y))
  have c (x : D) : T (ratConst D j x) = fun _ => 0 :=
    repUnique (r _) (repConst i x)
  have z : T 0 = fun _ => 0 := (map_zero (ratConst D j)) ▸ c 0
  let d (u : rats D j) : rats D j →+ rats D j :=
    { toFun := fun x => T x u
      map_zero' := congrFun z u
      map_add' := fun x y => congrFun (a x y) u }
  have p (u) : Leibniz (d u) := fun x y => congrFun (m x y) u
  intro u
  refine ⟨d u,p u,?_,fun x => congrFun (c x) u,fun k => congrFun
    (repUnique (r _) (repVar (D := D) i k)) u⟩
  intro x hx
  by_contra bad
  have b : T x u ≠ 0 := bad
  have g : ∀ v y, Commute (T x v) y := fun v => derivationCentral (d v) (p v) x hx
  exact h (finitePull (ratConst D j) (opFinite (e x) g u b))

private lemma infiniteGeneric (D : Type) [DivisionRing D] [Infinite (Subring.center D)]
    (h : ¬ Module.Finite (Subring.center D) D) : GenericDivision D := by
  intro j _
  exact ⟨rats D j,ratDivision D j,ratConst D j,ratVar D,Fin j → D,lineFilter D j,
    lineProper D j,(rats D j).subtype,fun _ => rfl,freeRats D h j⟩

theorem infiniteCenterGeneration (D : Type) [DivisionRing D] [Infinite (Subring.center D)]
    (n m : ℕ) (hm : 3 ≤ m)
    (X : (Matrix (Fin m) (Fin m) (CentralPolynomial D n))ˣ) :
    ∃ (d : Fin m → (CentralPolynomial D n)ˣ)
      (factors : List (Matrix (Fin m) (Fin m) (CentralPolynomial D n))),
      (∀ T ∈ factors, ∃ (i j : Fin m) (c : CentralPolynomial D n),
        i ≠ j ∧ T = 1 + Matrix.of (fun a b => if a = i ∧ b = j then c else 0)) ∧
      (X : Matrix (Fin m) (Fin m) (CentralPolynomial D n)) =
        Matrix.diagonal (fun i => (d i : CentralPolynomial D n)) * factors.prod := by
  by_cases h : Module.Finite (Subring.center D) D
  · exact finiteCentralGeneration D (Subring.center D) n m hm X
  exact genericGeneration D (infiniteGeneric D h) n m hm X

end DerivativeField

section Large

private lemma rankInfinite (D : Type) [DivisionRing D] [Infinite (Subring.center D)]
    (n m : ℕ) (hm : 3 ≤ m) : GoodRank D n m := by
  intro A u
  obtain ⟨d,L,g,t⟩ := infiniteCenterGeneration D n m hm u.unit
  refine ⟨d,L.prod,⟨L,?_,rfl⟩,t⟩
  intro T v
  obtain ⟨i,j,c,ne,rfl⟩ := g T v
  refine ⟨i,j,c,ne,?_⟩
  apply congrArg (fun X : Matrix (Fin m) (Fin m) (CentralPolynomial D n) => 1 + X)
  apply Matrix.ext
  intro x y
  simp only [Matrix.single,Matrix.of_apply,eq_comm]

end Large

section FiniteReduction

def DivisionFG (D : Type) [DivisionRing D] : Prop :=
  ∃ s : Finset D, Subfield.closure (s : Set D) = ⊤

private lemma finiteSubfield (D : Type) [DivisionRing D] (s : Finset D) :
    DivisionFG (Subfield.closure (s : Set D)) := by
  classical
  let K := Subfield.closure (s : Set D)
  let g : {x // x ∈ s} → K := fun x => ⟨x,Subfield.subset_closure x.property⟩
  let t : Finset K := s.attach.image g
  let T := Subfield.closure (t : Set K)
  have le : K ≤ T.map K.subtype := by
    apply Subfield.closure_le.mpr
    intro a ha
    let x : {x // x ∈ s} := ⟨a,ha⟩
    have gx : g x ∈ t := Finset.mem_image.mpr ⟨x,Finset.mem_attach _ _,rfl⟩
    exact Subfield.mem_map.mpr ⟨g x,Subfield.subset_closure gx,rfl⟩
  refine ⟨t,top_unique ?_⟩
  intro a _
  exact (Subfield.map_mem_map K.subtype).mp (le a.property)

def Remaining : Prop :=
  ∀ (D : Type) [DivisionRing D], DivisionFG D → Finite (Subring.center D) →
    ¬ Module.Finite (Subring.center D) D → ∀ n m : ℕ, 2 ≤ n → 3 ≤ m → m ≤ n+1 →
    ∀ X : (Matrix (Fin m) (Fin m) (CentralPolynomial D n))ˣ,
    ∃ (d : Fin m → (CentralPolynomial D n)ˣ)
      (factors : List (Matrix (Fin m) (Fin m) (CentralPolynomial D n))),
      (∀ T ∈ factors, ∃ (i j : Fin m) (c : CentralPolynomial D n),
        i ≠ j ∧ T = 1 + Matrix.of (fun a b => if a = i ∧ b = j then c else 0)) ∧
      (X : Matrix (Fin m) (Fin m) (CentralPolynomial D n)) =
        Matrix.diagonal (fun i => (d i : CentralPolynomial D n)) * factors.prod

theorem finiteCenterReduction : (type_of% @OMA.S_mo_258124.main) ↔ Remaining := by
  constructor
  · intro h D r _ _ _ n m _ hm _ X
    exact h D n m hm X
  intro h D r n m hm X
  by_cases high : n+2 ≤ m
  · exact exactInRange D n m high X
  refine rankResult D n m (restrictRank D n m ?_) X
  intro s
  let K := Subfield.closure (s : Set D)
  refine ⟨K,inferInstance,K.subtype,fun x hx => ⟨⟨x,Subfield.subset_closure hx⟩,rfl⟩,?_⟩
  by_cases inf : Infinite (Subring.center K)
  · exact @rankInfinite K _ inf n m hm
  have sm := not_infinite_iff_finite.mp inf
  intro A u
  have gen : ∀ X : (Matrix (Fin m) (Fin m) (CentralPolynomial K n))ˣ,
      ∃ (d : Fin m → (CentralPolynomial K n)ˣ)
        (factors : List (Matrix (Fin m) (Fin m) (CentralPolynomial K n))),
        (∀ T ∈ factors, ∃ (i j : Fin m) (c : CentralPolynomial K n),
          i ≠ j ∧ T = 1 + Matrix.of (fun a b => if a = i ∧ b = j then c else 0)) ∧
        (X : Matrix (Fin m) (Fin m) (CentralPolynomial K n)) =
          Matrix.diagonal (fun i => (d i : CentralPolynomial K n)) * factors.prod := by
    by_cases fin : Module.Finite (Subring.center K) K
    · exact finiteCentralGeneration K (Subring.center K) n m hm
    exact h K (finiteSubfield D s) sm fin n m (by omega) hm (by omega)
  obtain ⟨d,L,g,t⟩ := gen u.unit
  refine ⟨d,L.prod,⟨L,?_,rfl⟩,t⟩
  intro T v
  obtain ⟨i,j,c,ne,rfl⟩ := g T v
  refine ⟨i,j,c,ne,?_⟩
  apply congrArg (fun X : Matrix (Fin m) (Fin m) (CentralPolynomial K n) => 1 + X)
  apply Matrix.ext
  intro x y
  simp only [Matrix.single,Matrix.of_apply,eq_comm]

end FiniteReduction

section LocalRange

/-- Columns `(a,c)` generating an element of `U` shorten, up to an element of `U`. -/
def ShortU (R : Type) [Ring R] (U : Submonoid R) (j : ℕ) : Prop :=
  ∀ (a : R) (c : Fin j → R),
    (∃ u ∈ U, ∃ (l : R) (b : Fin j → R), l * a + ∑ i, b i * c i = u) →
      ∃ (x : Fin j → R), ∃ u ∈ U, ∃ b : Fin j → R, ∑ i, b i * (c i + x i * a) = u

def RangeU (R : Type) [Ring R] (U : Submonoid R) : Prop := ∀ j : ℕ, 2 ≤ j → ShortU R U j

/-- Constants outside the central ideal `M`, inside the polynomial ring over `A`. -/
noncomputable def outside (A : Type) [Ring A] (M : Ideal (Subring.center A)) [M.IsPrime] :
    Submonoid (Polynomial A) :=
  M.primeCompl.map ((C : A →+* Polynomial A).comp (Subring.center A).subtype)

def Loc (A : Type) [Ring A] : Prop :=
  ∀ (M : Ideal (Subring.center A)) [M.IsMaximal], RangeU (Polynomial A) (outside A M)

/-- Constants from `D[y]` in `D[y][x_1,…,x_k][T]`. -/
noncomputable def baseC (D : Type) [Ring D] (k : ℕ) :
    Polynomial D →+* Polynomial (CentralPolynomial (Polynomial D) k) :=
  Polynomial.C.comp (towerConst (Polynomial D) k)

end LocalRange

section H1Lines
open Filter
variable {Q : Type} [DivisionRing Q] (S : Subring Q)

private abbrev h1Lam (S : Subring Q) := {t : Subring.center Q // t.val ∈ S}

private def h1Frac (S : Subring Q) : Prop := ∀ v : Q, ∃ s ∈ S, s ≠ 0 ∧ s * v ∈ S

private def h1Exp (x : h1Lam S → Q) (y : PowerSeries Q) : Prop :=
  ∃ p q : Polynomial Q, q ≠ 0 ∧
    (∀ᶠ t : h1Lam S in cofinite, atCenter t.val q * x t = atCenter t.val p) ∧
    (q : PowerSeries Q) * y = p

private lemma h1ExpPoly (p : Polynomial Q) :
    h1Exp S (fun t => atCenter t.val p) (p : PowerSeries Q) :=
  ⟨p,1,one_ne_zero,Eventually.of_forall (fun _ => by rw [map_one,one_mul]),
    by rw [Polynomial.coe_one,one_mul]⟩

private lemma h1ExpAdd {x z : h1Lam S → Q} {y w : PowerSeries Q}
    (a : h1Exp S x y) (b : h1Exp S z w) : h1Exp S (fun t => x t + z t) (y+w) := by
  obtain ⟨p,q,n,h,e⟩ := a
  obtain ⟨r,s,m,l,k⟩ := b
  obtain ⟨u,v,d,f⟩ := commonLeft q s m
  refine ⟨u*p+v*r,u*q,mul_ne_zero d n,?_,?_⟩
  · filter_upwards [h,l] with t i j
    rw [mul_add,map_add,map_mul (atCenter t.val) u p,map_mul (atCenter t.val) v r,← i,← j,← mul_assoc,
      ← mul_assoc,← map_mul,← map_mul,f]
  · rw [mul_add,Polynomial.coe_add,Polynomial.coe_mul u p,Polynomial.coe_mul v r,← e,← k,
      ← mul_assoc,← mul_assoc,← Polynomial.coe_mul,← Polynomial.coe_mul,f]

private lemma h1ExpMul {x z : h1Lam S → Q} {y w : PowerSeries Q}
    (a : h1Exp S x y) (b : h1Exp S z w) : h1Exp S (fun t => x t * z t) (y*w) := by
  obtain ⟨p,q,n,h,e⟩ := a
  obtain ⟨r,s,m,l,k⟩ := b
  obtain ⟨u,v,d,f⟩ := commonLeft p s m
  refine ⟨v*r,u*q,mul_ne_zero d n,?_,?_⟩
  · filter_upwards [h,l] with t i j
    rw [map_mul,map_mul,mul_assoc,← mul_assoc (atCenter t.val q),i,← mul_assoc,← map_mul,f,
      map_mul,mul_assoc,j]
  · rw [Polynomial.coe_mul,Polynomial.coe_mul,mul_assoc,← mul_assoc (q : PowerSeries Q),e,
      ← mul_assoc,← Polynomial.coe_mul,f,Polynomial.coe_mul,mul_assoc,k]

private lemma h1ExpNZ {x : h1Lam S → Q} {y : PowerSeries Q}
    (a : h1Exp S x y) (h : y ≠ 0) : ∀ᶠ t in cofinite, x t ≠ 0 := by
  obtain ⟨p,q,n,l,e⟩ := a
  have pn : p ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (show (q : PowerSeries Q) ≠ 0 by simpa using n) h e
  have hc : ∀ᶠ t : h1Lam S in cofinite, atCenter t.val p ≠ 0 :=
    (Subtype.val_injective.tendsto_cofinite).eventually (centralCofinite p pn)
  filter_upwards [l,hc] with t ht nt
  intro z
  rw [z,mul_zero] at ht
  exact nt ht.symm

private lemma h1ExpInv {x : h1Lam S → Q} {y w : PowerSeries Q}
    (a : h1Exp S x y) (e : y*w=1) : h1Exp S (fun t => (x t)⁻¹) w := by
  have u := h1ExpNZ S a (left_ne_zero_of_mul_eq_one e)
  obtain ⟨p,q,n,l,r⟩ := a
  have k : (p : PowerSeries Q)*w=q := by rw [← r,mul_assoc,e,mul_one]
  refine ⟨q,p,?_,?_,k⟩
  · intro z
    rw [z,Polynomial.coe_zero,zero_mul] at k
    exact n ((Polynomial.coe_injective Q) k.symm)
  · filter_upwards [u,l] with t ht h
    rw [← h,mul_assoc,mul_inv_cancel₀ ht,mul_one]

private lemma h1PowerFirst (s t : PowerSeries Q) :
    PowerSeries.coeff 1 (s*t) = PowerSeries.coeff 1 s * PowerSeries.constantCoeff t +
      PowerSeries.constantCoeff s * PowerSeries.coeff 1 t := by
  have a : Finset.HasAntidiagonal.antidiagonal 1 = ({(0,1),(1,0)} : Finset (ℕ × ℕ)) := rfl
  rw [PowerSeries.coeff_mul,a,Finset.sum_insert,Finset.sum_singleton,add_comm]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · decide

private def h1line {j : ℕ} (x v : Fin j → Q) (t : h1Lam S) : Fin j → Q :=
  fun k => x k + t.1.1 * v k

private def h1In {j : ℕ} (x : Fin j → Q) : Prop := ∀ k, x k ∈ S

private def h1Open {j : ℕ} (U : Set (Fin j → Q)) : Prop :=
  (∀ x ∈ U, h1In S x) ∧ ∀ x ∈ U, ∀ v, h1In S v → ∀ᶠ t in cofinite, h1line S x v t ∈ U

private lemma h1AllOpen (j : ℕ) : h1Open S {x : Fin j → Q | h1In S x} :=
  ⟨fun _ h => h,fun _ hx _ hv => Eventually.of_forall fun t k =>
    S.add_mem (hx k) (S.mul_mem t.2 (hv k))⟩

private lemma h1Single {j : ℕ} (i : Fin j) {s : Q} (hs : s ∈ S) : h1In S (Pi.single i s) := by
  intro k
  by_cases e : k = i
  · subst e
    simpa using hs
  · simp [Pi.single_apply,e,S.zero_mem]

private lemma h1Hits [Infinite (h1Lam S)] {j : ℕ} {U V : Set (Fin j → Q)}
    (u : h1Open S U) (v : h1Open S V) (a : U.Nonempty) (b : V.Nonempty) : (U ∩ V).Nonempty := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  let m : h1Lam S → h1Lam S := fun z => ⟨1 - z.1,S.sub_mem S.one_mem z.2⟩
  have ht : Tendsto m cofinite cofinite :=
    (show Function.Injective m from fun z w h =>
      Subtype.ext (sub_right_inj.mp (congrArg Subtype.val h))).tendsto_cofinite
  have dx : h1In S (y - x) := fun k => S.sub_mem (v.1 y hy k) (u.1 x hx k)
  have dy : h1In S (x - y) := fun k => S.sub_mem (u.1 x hx k) (v.1 y hy k)
  obtain ⟨t,g,h⟩ := ((u.2 _ hx (y-x) dx).and (ht.eventually (v.2 _ hy (x-y) dy))).exists
  refine ⟨_,g,?_⟩
  have eq : h1line S x (y-x) t = h1line S y (x-y) (m t) := by
    ext k
    change x k + (t.1.1:Q)*(y k - x k) = y k + (1-(t.1.1:Q))*(x k - y k)
    rw [sub_mul,one_mul,mul_sub,mul_sub]
    abel
  rwa [eq]

private def h1Filter (S : Subring Q) [Infinite (h1Lam S)] (j : ℕ) : Filter (Fin j → Q) where
  sets := {s | ∃ U, h1Open S U ∧ U.Nonempty ∧ U ⊆ s}
  univ_sets := ⟨_,h1AllOpen S j,⟨0,fun _ => S.zero_mem⟩,Set.subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨U,u,a,h⟩ l
    exact ⟨U,u,a,h.trans l⟩
  inter_sets := by
    rintro _ _ ⟨U,u,a,h⟩ ⟨V,v,b,l⟩
    exact ⟨U ∩ V,⟨fun x hx => u.1 x hx.1,fun x hx w hw => (u.2 x hx.1 w hw).and (v.2 x hx.2 w hw)⟩,
      h1Hits S u v a b,Set.inter_subset_inter h l⟩

variable [Infinite (h1Lam S)] {j : ℕ}

private lemma h1Proper (j : ℕ) : (h1Filter S j).NeBot := by
  rw [Filter.neBot_iff,Ne,← Filter.empty_mem_iff_bot]
  rintro ⟨U,_,⟨x,hx⟩,h⟩
  exact h hx

private lemma h1InEv (j : ℕ) : ∀ᶠ x in h1Filter S j, h1In S x :=
  ⟨_,h1AllOpen S j,⟨0,fun _ => S.zero_mem⟩,fun _ h => h⟩

private lemma h1Along {P : (Fin j → Q) → Prop} (h : ∀ᶠ x in h1Filter S j, P x) :
    ∀ᶠ x in h1Filter S j, ∀ v, h1In S v → ∀ᶠ t in cofinite, P (h1line S x v t) := by
  obtain ⟨U,u,a,l⟩ := h
  exact ⟨U,u,a,fun x hx v hv => (u.2 x hx v hv).mono fun _ e => l e⟩

private def h1Slope (f : (Fin j → Q) → Q) (d : (Fin j → Q) → (Fin j → Q) → Q) : Prop :=
  ∀ᶠ x in h1Filter S j, (∀ i, ElemOp (fun w => d x (Pi.single i w))) ∧
    ∀ v, h1In S v → ∃ y : PowerSeries Q,
      h1Exp S (fun t => f (h1line S x v t)) y ∧ PowerSeries.constantCoeff y = f x ∧
      PowerSeries.coeff 1 y = d x v

private lemma h1SumZero (fr : h1Frac S) {I : Type}
    (s : Finset I) (a b : I → Q) (h : ∀ v ∈ S, ∑ i ∈ s, a i * v * b i = 0) (v : Q) :
    ∑ i ∈ s, a i * v * b i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing a v with
  | _ s ih =>
    by_cases z : ∀ i ∈ s, a i = 0
    · exact Finset.sum_eq_zero fun i hi => by rw [z i hi,zero_mul,zero_mul]
    push_neg at z
    obtain ⟨m,hm,am⟩ := z
    let c := fun i => (a m)⁻¹ * a i
    have cm : c m = 1 := inv_mul_cancel₀ am
    have tc (w : Q) : ∑ i ∈ s, c i * w * b i = (a m)⁻¹ * ∑ i ∈ s, a i * w * b i := by
      simp only [c,Finset.mul_sum,mul_assoc]
    have comm (s0 : Q) (hs0 : s0 ∈ S) (w : Q) :
        ∑ i ∈ s, c i * (s0 * w) * b i = s0 * ∑ i ∈ s, c i * w * b i := by
      have key (w : Q) : ∑ i ∈ s, c i * (s0 * w) * b i - s0 * ∑ i ∈ s, c i * w * b i =
          ∑ i ∈ s.erase m, (c i * s0 - s0 * c i) * w * b i := by
        rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.add_sum_erase s _ hm]
        have fm : c m * (s0 * w) * b m - s0 * (c m * w * b m) = 0 := by
          rw [cm]
          simp [mul_assoc]
        rw [fm,zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [sub_mul,mul_assoc]
      have z := ih _ (Finset.erase_ssubset hm) (fun i => c i * s0 - s0 * c i) (fun w hw => by
        rw [← key,tc,tc,h _ (S.mul_mem hs0 hw),h w hw,mul_zero,mul_zero,sub_zero]) w
      rw [← key] at z
      exact sub_eq_zero.mp z
    obtain ⟨s0,hs0,nz,hv⟩ := fr v
    have t : s0 * ∑ i ∈ s, c i * v * b i = 0 := by
      rw [← comm s0 hs0 v,tc,h _ hv,mul_zero]
    have t2 := (mul_eq_zero.mp t).resolve_left nz
    rw [tc] at t2
    exact (mul_eq_zero.mp t2).resolve_left (inv_ne_zero am)

private lemma h1OpZero (fr : h1Frac S) {e : Q → Q} (h : ElemOp e) (z : ∀ v ∈ S, e v = 0) (v : Q) :
    e v = 0 := by
  obtain ⟨I,i,a,b,t⟩ := opExpand h
  rw [t]
  exact h1SumZero S fr Finset.univ a b (fun w hw => by rw [← t]; exact z w hw) v

variable {f g : (Fin j → Q) → Q} {d e : (Fin j → Q) → (Fin j → Q) → Q}

private lemma h1SlopeDich (h : h1Slope S f d)
    (z : ¬ ∀ᶠ x in h1Filter S j, f x = 0) :
    ∀ᶠ x in h1Filter S j, f x ≠ 0 := by
  obtain ⟨U,u,a,l⟩ := h
  let V := U ∩ {x | f x ≠ 0}
  have b : V.Nonempty := by
    by_contra bad
    exact z ⟨U,u,a,fun x hx => Classical.byContradiction fun e => bad ⟨x,hx,e⟩⟩
  refine ⟨V,⟨fun x hx => u.1 x hx.1,?_⟩,b,Set.inter_subset_right⟩
  intro x hx v hv
  obtain ⟨y,g,c,_⟩ := (l hx.1).2 v hv
  have e : y ≠ 0 := by intro eq; exact hx.2 (by rw [← c,eq,map_zero])
  exact (u.2 x hx.1 v hv).and (h1ExpNZ S g e)

private lemma h1SlopeZeros (fr : h1Frac S) (h : h1Slope S f d)
    (z : ∀ᶠ x in h1Filter S j, f x = 0) :
    ∀ᶠ x in h1Filter S j, ∀ i w, d x (Pi.single i w) = 0 := by
  filter_upwards [h,h1Along S z] with x u w
  have zS : ∀ v, h1In S v → d x v = 0 := by
    intro v hv
    obtain ⟨y,a,_,b⟩ := u.2 v hv
    by_cases e : y = 0
    · rw [← b,e,map_zero]
    obtain ⟨t,r,g⟩ := ((h1ExpNZ S a e).and (w v hv)).exists
    exact (r g).elim
  intro i
  exact h1OpZero S fr (u.1 i) (fun s hs => zS _ (h1Single S i hs))

private lemma h1SlopeC (r : Q) : h1Slope S (j := j) (fun _ => r) (fun _ _ => 0) := by
  refine Eventually.of_forall fun x => ⟨fun i => ElemOp.zero,fun v _ => ⟨PowerSeries.C r,?_,by simp,by simp⟩⟩
  simpa only [atC,Polynomial.coe_C] using h1ExpPoly S (C r)

private lemma h1SlopeVar (k : Fin j) :
    h1Slope S (fun x => x k) (fun _ v => v k) := by
  refine Eventually.of_forall fun x => ⟨fun i => ?_,fun v _ =>
    ⟨PowerSeries.C (x k) + PowerSeries.X * PowerSeries.C (v k),?_,by simp,?_⟩⟩
  · by_cases e : k = i
    · subst e
      simpa using (ElemOp.id (K := Q))
    · simpa [Pi.single_apply,e] using (ElemOp.zero (K := Q))
  · let u : Polynomial Q := C (x k) + X*C (v k)
    have he := h1ExpPoly S u
    have z : (fun t : h1Lam S => atCenter t.val u) = (fun t => h1line S x v t k) := by
      funext t
      unfold u
      rw [map_add,atC,map_mul,atX,atC]
      rfl
    rw [z] at he
    have r : (u : PowerSeries Q) = PowerSeries.C (x k) + PowerSeries.X * PowerSeries.C (v k) := by
      unfold u
      erw [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_C,Polynomial.coe_C]
    rw [r] at he
    exact he
  · rw [map_add,PowerSeries.coeff_mul_C,PowerSeries.coeff_one_X,one_mul]
    simp

private lemma h1SlopeAdd (a : h1Slope S f d) (b : h1Slope S g e) :
    h1Slope S (fun x => f x + g x) (fun x v => d x v + e x v) := by
  filter_upwards [a,b] with x h k
  refine ⟨fun i => (h.1 i).add (k.1 i),fun v hv => ?_⟩
  obtain ⟨s,l,m,n⟩ := h.2 v hv
  obtain ⟨t,r,u,w⟩ := k.2 v hv
  exact ⟨_,h1ExpAdd S l r,by rw [map_add,m,u],by rw [map_add,n,w]⟩

private lemma h1SlopeMul (a : h1Slope S f d) (b : h1Slope S g e) :
    h1Slope S (fun x => f x * g x) (fun x v => d x v * g x + f x * e x v) := by
  filter_upwards [a,b] with x h k
  refine ⟨fun i => (ElemOp.right (g x) (h.1 i)).add (ElemOp.left (f x) (k.1 i)),fun v hv => ?_⟩
  obtain ⟨s,l,m,n⟩ := h.2 v hv
  obtain ⟨t,r,u,w⟩ := k.2 v hv
  exact ⟨_,h1ExpMul S l r,by rw [map_mul,m,u],by rw [h1PowerFirst,n,w,m,u]⟩

private lemma h1SlopeNeg (a : h1Slope S f d) :
    h1Slope S (fun x => -f x) (fun x v => -d x v) := by
  simpa using h1SlopeMul S (h1SlopeC S (-1)) a

private lemma h1SlopeInv (a : h1Slope S f d)
    (nz : ¬ ∀ᶠ x in h1Filter S j, f x = 0) :
    h1Slope S (fun x => (f x)⁻¹) (fun x v => -((f x)⁻¹ * d x v * (f x)⁻¹)) := by
  filter_upwards [a,h1SlopeDich S a nz] with x h k
  refine ⟨fun i => opNeg (ElemOp.right (f x)⁻¹ (ElemOp.left (f x)⁻¹ (h.1 i))),fun v hv => ?_⟩
  obtain ⟨s,l,m,n⟩ := h.2 v hv
  have unit : IsUnit s := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [m]; exact isUnit_iff_ne_zero.mpr k)
  obtain ⟨t,r,_⟩ := isUnit_iff_exists.mp unit
  have u : PowerSeries.constantCoeff t = (f x)⁻¹ := by
    apply (isUnit_iff_ne_zero.mpr k).mul_left_cancel
    rw [mul_inv_cancel₀ k,← m,← map_mul,r,map_one]
  refine ⟨t,h1ExpInv S l r,u,?_⟩
  have y := congrArg (PowerSeries.coeff 1) r
  rw [h1PowerFirst,n,u,m,PowerSeries.coeff_one,if_neg (by decide)] at y
  apply (isUnit_iff_ne_zero.mpr k).mul_left_cancel
  rw [mul_neg,← mul_assoc,← mul_assoc,mul_inv_cancel₀ k,one_mul]
  exact eq_neg_of_add_eq_zero_right y

private lemma h1SlopeUnique (fr : h1Frac S) (a : h1Slope S f d) (b : h1Slope S g e)
    (z : f =ᶠ[h1Filter S j] g) :
    ∀ᶠ x in h1Filter S j, ∀ i w, d x (Pi.single i w) = e x (Pi.single i w) := by
  have u := h1SlopeZeros S fr (h1SlopeAdd S a (h1SlopeNeg S b)) (z.mono fun x h => by simp [h])
  exact u.mono fun x h i w => sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h i w)

end H1Lines

section H1Row
variable {R : Type} [Ring R] {j : ℕ}

private def h1Sat (u : R) (c : Fin j → R) (hu : ∀ y, Commute u y) : Ideal R where
  carrier := {r | ∃ N : ℕ, u^N * r ∈ combine c}
  zero_mem' := ⟨0,by simpa using (combine c).zero_mem⟩
  add_mem' := by
    rintro x y ⟨N,hN⟩ ⟨K,hK⟩
    refine ⟨N+K,?_⟩
    rw [mul_add,show u^(N+K) * x = u^K * (u^N * x) by rw [add_comm,pow_add,mul_assoc],
      show u^(N+K) * y = u^N * (u^K * y) by rw [pow_add,mul_assoc]]
    exact (combine c).add_mem ((combine c).mul_mem_left _ hN) ((combine c).mul_mem_left _ hK)
  smul_mem' := by
    rintro r x ⟨N,hN⟩
    refine ⟨N,?_⟩
    rw [smul_eq_mul,← mul_assoc,((hu r).pow_left N).eq,mul_assoc]
    exact (combine c).mul_mem_left _ hN

private lemma h1RowU [IsNoetherianRing R] [Nontrivial R] [NoZeroDivisors R]
    (cen : ByCenter R) (hj : 2 ≤ j) (p : Fin j → R) (u : R) (hu : ∀ y, Commute u y)
    (diff : ∀ v : Fin j → R, (∀ y, Commute (∑ i, v i * p i) y) →
      ∀ i, v i ∈ annih (h1Sat u p hu) ⊤) : ∃ N : ℕ, u^N ∈ combine p := by
  by_contra bad
  push_neg at bad
  let I := h1Sat u p hu
  let J := annih I ⊤
  have noI : ∀ N : ℕ, u^N ∉ I := by
    rintro N ⟨K,hK⟩
    exact bad (K+N) (by rwa [pow_add])
  have pI : ∀ i, p i ∈ I := fun i => ⟨0,by simpa using inCombine p i⟩
  obtain ⟨M,⟨IM,Mu⟩,maxM⟩ := idealMax (fun B : Ideal R => I ≤ B ∧ ∀ N : ℕ, u^N ∉ B) ⟨I,le_rfl,noI⟩
  have reach : ∀ s, s ∉ M → ∃ K : ℕ, ∃ b ∈ M, ∃ l : R, b + l * s = u^K := by
    intro s n
    have big : ¬ ∀ K : ℕ, u^K ∉ push M s ⊤ := fun hK =>
      n (maxM _ ⟨IM.trans (pushBase ..),hK⟩ (pushBase ..) (pushGen _ _))
    push_neg at big
    obtain ⟨K,hK⟩ := big
    obtain ⟨b,bm,l,_,t⟩ := (pushMem _ _).mp hK
    exact ⟨K,b,bm,l,t⟩
  have sat : ∀ (r : R) (N : ℕ), r * u^N ∈ M → r ∈ M := by
    intro r N h
    by_contra rn
    obtain ⟨K,m,hm,t,ht⟩ := reach r rn
    apply Mu (K+N)
    rw [pow_add,← ht,add_mul,mul_assoc]
    refine M.add_mem ?_ (M.mul_mem_left t h)
    rw [← ((hu m).pow_left N).eq]
    exact M.mul_mem_left _ hm
  have preU : ∀ (A : Ideal R) (z s : R), rightClosed A → (∀ y, Commute z y) → annih A J ≤ M →
      s ∈ annih (push A z ⊤) J → s ∉ M → pre A z ≤ M := by
    intro A z s a c v h n
    obtain ⟨K,b,bm,l,t⟩ := reach s n
    intro r hr
    have w : r*l*s ∈ annih A J := by
      intro y hy
      obtain ⟨d,hd,w,_,hw⟩ := (pushMem _ _).mp (h y hy)
      rw [mul_assoc,← hw,mul_add,← mul_assoc]
      exact A.add_mem (A.mul_mem_left _ hd) (rightPre a c _ (rightPre a c _ hr l) w)
    have k := M.add_mem (M.mul_mem_left r bm) (v w)
    rw [mul_assoc,← mul_add,t] at k
    exact sat r K k
  obtain ⟨v,nz,e⟩ := rowRelation hj p
  obtain ⟨i,ne⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp nz
  have vi : v i ∈ J := diff v (by rw [e]; simp) i
  have low : annih ⊥ J ≤ M := by
    intro r hr
    have t : r*v i = 0 := hr _ vi
    rw [(mul_eq_zero.mp t).resolve_right ne]
    exact M.zero_mem
  obtain ⟨A,⟨a,g⟩,maxA⟩ := idealMax (fun T : Ideal R => rightClosed T ∧ annih T J ≤ M)
    ⟨⊥,by intro x hx y; rw [show x = 0 from hx,zero_mul]; exact Submodule.zero_mem _,low⟩
  have jA : J ≤ A := by
    apply cen _ _ (annihRight I ⊤)
    intro z hz c
    apply maxA (push A z ⊤) _ (pushBase ..) (pushGen _ _)
    refine ⟨rightPush a c,?_⟩
    intro s hs
    by_contra bad'
    have l := preU A z s a c g hs bad'
    obtain ⟨N,hN⟩ : z * 1 ∈ I := hz 1 trivial
    rw [mul_one] at hN
    obtain ⟨t,ht⟩ := hN
    have tj := diff t (by rw [ht]; exact fun y => ((hu y).pow_left N).mul_left (c y))
    choose b hb r hr eq using fun i => (pushMem z _).mp (hs (t i) (tj i))
    have y : s * u^N - ∑ i, r i * p i ∈ pre A z := by
      change (s * u^N - ∑ i, r i * p i) * z ∈ A
      have el : (s * u^N - ∑ i, r i * p i) * z = ∑ i, b i * p i := by
        rw [sub_mul,mul_assoc s,← ht,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc,← eq i,add_mul,mul_assoc (r i) z,(c _).eq,← mul_assoc,add_sub_cancel_right]
      rw [el]
      exact A.sum_mem fun i _ => a _ (hb i) _
    have q := M.add_mem (l y) (M.sum_mem (t := Finset.univ) fun i _ => M.mul_mem_left (r i) (IM (pI i)))
    exact bad' (sat s N (by simpa using q))
  exact Mu 0 (by
    rw [pow_zero]
    exact g (by
      intro x hx
      rw [one_mul]
      exact jA hx))

private lemma h1VecGen (a l u : R) (hu : ∀ y, Commute u y) (p b : Fin j → R)
    (e : l*a + ∑ i, b i * p i = u) (t : R) (ht : ∀ x, t*x*a ∈ combine p) :
    t ∈ annih (h1Sat u p hu) ⊤ := by
  intro x _
  refine ⟨1,?_⟩
  have v := (combine p).add_mem (ht (x*l))
    ((combine p).sum_mem (t := Finset.univ) (fun i _ => (combine p).mul_mem_left (t*x*b i) (inCombine p i)))
  rw [← mul_assoc t,mul_assoc (t*x),show ∑ i, t*x*b i*p i =
      t*x*(∑ i, b i*p i) by simp [Finset.mul_sum,mul_assoc],← mul_add,e] at v
  rw [pow_one,(hu _).eq]
  exact v

private lemma h1Varying [IsNoetherianRing R] [Nontrivial R] [NoZeroDivisors R]
    (cen : ByCenter R) (hj : 2 ≤ j) (a l u : R) (hu : ∀ y, Commute u y) (p b : Fin j → R)
    (e : l*a + ∑ i, b i * p i = u)
    (vary : ∀ (i : Fin j) (w : R), ∃ d : R →+ R, Leibniz d ∧ FixesCenter d ∧
      ∀ k, d (p k) = if k = i then w*a else 0) : ∃ N : ℕ, u^N ∈ combine p := by
  refine h1RowU cen hj p u hu ?_
  intro v h i
  apply h1VecGen a l u hu p b e
  intro x
  obtain ⟨d,m,f,g⟩ := vary i x
  exact diffEquation a p v h i x d m f g

end H1Row

section H1Gen
variable {R S : Type} [Ring R] [Ring S] {j : ℕ}

private lemma h1Generic [IsNoetherianRing S] [Nontrivial S] [NoZeroDivisors S]
    (cen : ByCenter S) (hj : 2 ≤ j) (f : R →+* S)
    (a l u : R) (p b : Fin j → R) (e : l*a + ∑ i, b i * p i = u)
    (hu : ∀ y, Commute (f u) y) (w : Fin j → S) (vary : DifferentialTuple f w) :
    ∃ N : ℕ, (f u)^N ∈ combine (fun i => f (p i) + w i * f a) := by
  apply h1Varying cen hj (f a) (f l - ∑ i, f (b i) * w i) (f u) hu _ (fun i => f (b i))
  · rw [sub_mul,Finset.sum_mul]
    simp only [mul_add,Finset.sum_add_distrib,mul_assoc,← map_mul,← map_sum]
    have h := congrArg f e
    rw [map_add] at h
    rw [← h]
    abel
  · intro i u
    obtain ⟨d,m,q,h,z⟩ := vary i u
    unfold Leibniz at m
    refine ⟨d,m,q,fun k => ?_⟩
    simp only [map_add,m,h,z,zero_add,mul_zero,add_zero,ite_mul,zero_mul]

private lemma h1CoeffCentral {A : Type} [Ring A] (p : Polynomial A) (h : ∀ y, Commute p y)
    (i : ℕ) (y : A) : Commute (p.coeff i) y := by
  have u := congrArg (fun q : Polynomial A => q.coeff i) (h (C y)).eq
  simp only [coeff_mul_C,coeff_C_mul] at u
  exact u

private lemma h1PolyCentral {A : Type} [Ring A] (p : Polynomial A)
    (h : ∀ i y, Commute (p.coeff i) y) (q : Polynomial A) : Commute p q := by
  rw [p.as_sum_range_C_mul_X_pow]
  refine Commute.sum_left _ _ _ fun i _ => ?_
  have hc : Commute (C (p.coeff i)) q := by
    show C _ * q = q * C _
    ext n
    rw [coeff_C_mul,coeff_mul_C]
    exact h i (q.coeff n)
  exact hc.mul_left (Polynomial.commute_X_pow q i)

private lemma h1MapCentral {A B : Type} [Ring A] [Ring B] (φ : A →+* B)
    (hφ : ∀ z, (∀ y, Commute z y) → ∀ y, Commute (φ z) y) (z : Polynomial A)
    (hz : ∀ y, Commute z y) (y : Polynomial B) : Commute (Polynomial.mapRingHom φ z) y := by
  refine h1PolyCentral _ (fun i y => ?_) y
  rw [Polynomial.coe_mapRingHom,coeff_map]
  exact hφ _ (h1CoeffCentral _ hz i) y

private lemma h1TowerCentral {A B : Type} [Ring A] [Ring B] (φ : A →+* B)
    (hφ : ∀ z, (∀ y, Commute z y) → ∀ y, Commute (φ z) y) (k : ℕ) :
    ∀ z : CentralPolynomial A k, (∀ y, Commute z y) → ∀ y, Commute (towerMap φ k z) y := by
  induction k with
  | zero => exact hφ
  | succ k ih => exact fun z hz y => h1MapCentral (towerMap φ k) ih z hz y

end H1Gen

section H1Spec
open Filter
variable {R S A : Type} [Ring R] [Ring S] {j : ℕ} {L : Filter A}

private lemma h1TowerG (g : S →+* Germ L R) (f : R →+* S)
    (e : ∀ x, g (f x) = constG L R x) (k : ℕ) :
    ∃ h : CentralPolynomial S k →+* Germ L (CentralPolynomial R k),
      (∀ x, h (towerMap f k x) = constG L _ x) ∧
      ∀ s, h (towerConst S k s) = mapG L (towerConst R k) (g s) := by
  induction k with
  | zero =>
    refine ⟨g,e,fun s => ?_⟩
    obtain ⟨x,hx⟩ := hasRep (g s)
    change g s = mapG L (RingHom.id R) (g s)
    rw [← hx]
    rfl
  | succ k ih =>
    obtain ⟨h,eq,c⟩ := ih
    refine ⟨polyG h,polyGMap h _ eq,fun s => ?_⟩
    have c0 : polyG h (C (towerConst S k s)) = mapG L C (h (towerConst S k s)) := Polynomial.eval₂_C _ _
    change polyG h (C (towerConst S k s)) = _
    rw [c0,c]
    obtain ⟨x,hx⟩ := hasRep (g s)
    rw [← hx]
    rfl

private lemma h1Spec [L.NeBot] (f : R →+* S) (w : Fin j → S)
    (g : S →+* Germ L R) (e : ∀ x, g (f x) = constG L R x) (pt : Fin j → A → R)
    (hw : ∀ i, g (w i) = Germ.coeRingHom L (pt i)) (P : A → Prop) (hP : ∀ᶠ y in L, P y)
    (a : R) (p : Fin j → R) (u : R) (N : ℕ)
    (h : (f u)^N ∈ combine (fun i => f (p i) + w i * f a)) :
    ∃ y, P y ∧ u^N ∈ combine (fun i => p i + pt i y * a) := by
  obtain ⟨v,hv⟩ := h
  choose b hb using fun i => hasRep (g (v i))
  have t : Germ.coeRingHom L (∑ i, b i * ((fun _ => p i) + pt i * (fun _ => a))) =
      Germ.coeRingHom L (fun _ => u^N) := by
    rw [show Germ.coeRingHom L (fun _ => u^N) = g ((f u)^N) by rw [map_pow,e]; rfl,← hv]
    simp only [map_sum,map_mul,map_add,hb,hw,e]
    rfl
  obtain ⟨r,hr,hp⟩ := ((Germ.coe_eq.mp t).and hP).exists
  refine ⟨r,hp,fun i => b i r,?_⟩
  simpa only [Finset.sum_apply,Pi.mul_apply,Pi.add_apply] using hr

end H1Spec

section H1Field
open Filter
variable {Q : Type} [DivisionRing Q] (S : Subring Q) [Infinite (h1Lam S)] {j : ℕ}

private abbrev h1At (S : Subring Q) [Infinite (h1Lam S)] (j : ℕ) := Germ (h1Filter S j) Q

private def h1gl (p : (Fin j → Q) → Q) : h1At S j := Germ.ofFun p

private inductive h1Rat (S : Subring Q) [Infinite (h1Lam S)] (j : ℕ) : h1At S j → Prop
  | c (a : Q) : h1Rat S j (h1gl S (fun _ => a))
  | w (i : Fin j) : h1Rat S j (h1gl S (fun x => x i))
  | add {a b} : h1Rat S j a → h1Rat S j b → h1Rat S j (a+b)
  | neg {a} : h1Rat S j a → h1Rat S j (-a)
  | mul {a b} : h1Rat S j a → h1Rat S j b → h1Rat S j (a*b)
  | inv {a} : h1Rat S j a → a ≠ 0 → h1Rat S j a⁻¹

private def h1rats (S : Subring Q) [Infinite (h1Lam S)] (j : ℕ) : Subring (h1At S j) where
  carrier := {a | h1Rat S j a}
  zero_mem' := .c 0
  one_mem' := .c 1
  add_mem' := fun a b => h1Rat.add a b
  neg_mem' := fun a => h1Rat.neg a
  mul_mem' := fun a b => h1Rat.mul a b

private lemma h1glNZ {p : (Fin j → Q) → Q} (h : h1gl S p ≠ 0) :
    ¬ ∀ᶠ x in h1Filter S j, p x = 0 := fun a => h (Germ.coe_eq.mpr a)

private lemma h1HasSlopeRat {x : h1At S j} (h : h1Rat S j x) :
    ∃ p d, h1Slope S p d ∧ h1gl S p = x := by
  induction h with
  | c a => exact ⟨_,_,h1SlopeC S a,rfl⟩
  | w i => exact ⟨_,_,h1SlopeVar S i,rfl⟩
  | add _ _ l r =>
    obtain ⟨p,d,a,rfl⟩ := l
    obtain ⟨q,e,b,rfl⟩ := r
    exact ⟨_,_,h1SlopeAdd S a b,rfl⟩
  | mul _ _ l r =>
    obtain ⟨p,d,a,rfl⟩ := l
    obtain ⟨q,e,b,rfl⟩ := r
    exact ⟨_,_,h1SlopeMul S a b,rfl⟩
  | neg _ l =>
    obtain ⟨p,d,a,rfl⟩ := l
    exact ⟨_,_,h1SlopeNeg S a,rfl⟩
  | inv _ nz l =>
    obtain ⟨p,d,a,rfl⟩ := l
    exact ⟨_,_,h1SlopeInv S a (h1glNZ S nz),rfl⟩

private lemma h1Units (x : h1rats S j) (h : x ≠ 0) : IsUnit x := by
  have g : x.val ≠ 0 := fun e => h (Subtype.ext e)
  let y : h1rats S j := ⟨x.val⁻¹,h1Rat.inv x.property g⟩
  obtain ⟨p,d,a,e⟩ := h1HasSlopeRat S x.property
  have u := h1SlopeDich S a (h1glNZ S (e.symm ▸ g))
  refine ⟨⟨x,y,?_,?_⟩,rfl⟩
  · apply Subtype.ext
    change x.val*x.val⁻¹ = 1
    rw [← e]
    exact Germ.coe_eq.mpr (u.mono fun _ hz => mul_inv_cancel₀ hz)
  · apply Subtype.ext
    change x.val⁻¹*x.val = 1
    rw [← e]
    exact Germ.coe_eq.mpr (u.mono fun _ hz => inv_mul_cancel₀ hz)

private noncomputable def h1Div (S : Subring Q) [Infinite (h1Lam S)] (j : ℕ) :
    DivisionRing (h1rats S j) := by
  letI := h1Proper S j
  exact divisionFromUnits _ (h1Units S)

private def h1Const (S : Subring Q) [Infinite (h1Lam S)] (j : ℕ) : Q →+* h1rats S j where
  toFun x := ⟨h1gl S (fun _ => x),h1Rat.c x⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def h1Var (S : Subring Q) [Infinite (h1Lam S)] {j : ℕ} (i : Fin j) : h1rats S j :=
  ⟨_,h1Rat.w i⟩

private lemma h1ConstCentral (z : Q) (hz : ∀ y, Commute z y) (x : h1rats S j) :
    Commute (h1Const S j z) x := by
  show _ * _ = _ * _
  apply Subtype.ext
  exact (centralG (L := h1Filter S j) z hz x.val).eq

private def h1Rep (i : Fin j) (x : h1rats S j) (T : h1rats S j → h1rats S j) : Prop :=
  ∃ p d, h1Slope S p d ∧ h1gl S p = x.val ∧
    ∀ (u : h1rats S j) (q : (Fin j → Q) → Q), h1gl S q = u.val →
      h1gl S (fun y => d y (Pi.single i (q y))) = (T u).val

private lemma h1RepUnique (fr : h1Frac S) {i : Fin j} {x : h1rats S j} {T U : h1rats S j → h1rats S j}
    (a : h1Rep S i x T) (b : h1Rep S i x U) : T = U := by
  obtain ⟨p,d,h,t,v⟩ := a
  obtain ⟨r,e,k,w,z⟩ := b
  funext u
  obtain ⟨q,s⟩ := hasRep u.val
  apply Subtype.ext
  rw [← v u q s,← z u q s]
  exact Germ.coe_eq.mpr ((h1SlopeUnique S fr h k (Germ.coe_eq.mp (t.trans w.symm))).mono
    fun y hy => hy i (q y))

private lemma h1RepConst (i : Fin j) (a : Q) :
    h1Rep S i (h1Const S j a) (fun _ => 0) :=
  ⟨_,_,h1SlopeC S a,rfl,fun _ _ _ => rfl⟩

private lemma h1RepVar (i k : Fin j) :
    h1Rep S i (h1Var S k) (fun u => if k = i then u else 0) := by
  refine ⟨_,_,h1SlopeVar S k,rfl,?_⟩
  intro u q s
  by_cases e : k = i
  · subst k
    simpa using s
  · simp [e]
    rfl

private lemma h1RepAdd {i : Fin j} {x y : h1rats S j} {T U : h1rats S j → h1rats S j}
    (a : h1Rep S i x T) (b : h1Rep S i y U) :
    h1Rep S i (x+y) (fun u => T u + U u) := by
  obtain ⟨p,d,h,t,v⟩ := a
  obtain ⟨r,e,k,w,z⟩ := b
  refine ⟨_,_,h1SlopeAdd S h k,congrArg₂ (· + ·) t w,?_⟩
  exact fun u q s => congrArg₂ (· + ·) (v u q s) (z u q s)

private lemma h1RepNeg {i : Fin j} {x : h1rats S j} {T : h1rats S j → h1rats S j}
    (a : h1Rep S i x T) : h1Rep S i (-x) (fun u => -T u) := by
  obtain ⟨p,d,h,t,v⟩ := a
  exact ⟨_,_,h1SlopeNeg S h,congrArg Neg.neg t,fun u q s => congrArg Neg.neg (v u q s)⟩

private lemma h1RepMul {i : Fin j} {x y : h1rats S j} {T U : h1rats S j → h1rats S j}
    (a : h1Rep S i x T) (b : h1Rep S i y U) :
    h1Rep S i (x*y) (fun u => T u * y + x * U u) := by
  obtain ⟨p,d,h,t,v⟩ := a
  obtain ⟨r,e,k,w,z⟩ := b
  refine ⟨_,_,h1SlopeMul S h k,congrArg₂ (· * ·) t w,?_⟩
  exact fun u q s => congrArg₂ (· + ·) (congrArg₂ (· * ·) (v u q s) w)
    (congrArg₂ (· * ·) t (z u q s))

private lemma h1RepInv {i : Fin j} {x : h1rats S j} {T : h1rats S j → h1rats S j}
    (a : h1Rep S i x T) (n : x.val ≠ 0) :
    let y : h1rats S j := ⟨x.val⁻¹,h1Rat.inv x.property n⟩
    h1Rep S i y (fun u => -(y * T u * y)) := by
  obtain ⟨p,d,h,t,v⟩ := a
  refine ⟨_,_,h1SlopeInv S h (h1glNZ S (t.symm ▸ n)),congrArg Inv.inv t,?_⟩
  exact fun u q s => congrArg Neg.neg (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg Inv.inv t) (v u q s)) (congrArg Inv.inv t))

private lemma h1RepOp (i : Fin j) {x : h1At S j} (h : h1Rat S j x) :
    ∃ T : h1rats S j → h1rats S j, ElemOp T ∧ h1Rep S i ⟨x,h⟩ T := by
  induction h with
  | c a => exact ⟨_,.zero,h1RepConst S i a⟩
  | w k =>
    refine ⟨_,?_,h1RepVar S i k⟩
    by_cases e : k = i
    · simpa [e] using (ElemOp.id (K := h1rats S j))
    · simpa [e] using (ElemOp.zero (K := h1rats S j))
  | add _ _ a b =>
    obtain ⟨T,t,u⟩ := a
    obtain ⟨U,r,v⟩ := b
    exact ⟨_,t.add r,h1RepAdd S u v⟩
  | neg _ a =>
    obtain ⟨T,t,u⟩ := a
    exact ⟨_,opNeg t,h1RepNeg S u⟩
  | @mul x y hx hy a b =>
    obtain ⟨T,t,u⟩ := a
    obtain ⟨U,r,v⟩ := b
    exact ⟨_,(ElemOp.right ⟨y,hy⟩ t).add (.left ⟨x,hx⟩ r),h1RepMul S u v⟩
  | @inv x hx n a =>
    obtain ⟨T,t,u⟩ := a
    let y : h1rats S j := ⟨x⁻¹,h1Rat.inv hx n⟩
    exact ⟨_,opNeg (.right y (.left y t)),h1RepInv S u n⟩

private lemma h1FreeRats (fr : h1Frac S) (h : ¬ Module.Finite (Subring.center Q) Q) (j : ℕ) :
    DifferentialTuple (h1Const S j) (h1Var S) := by
  letI : DivisionRing (h1rats S j) := h1Div S j
  intro i
  choose T e t using (fun x : h1rats S j => h1RepOp S i (x := x.val) x.property)
  have r (x : h1rats S j) : h1Rep S i x (T x) := t x
  have a (x y : h1rats S j) : T (x+y) = fun u => T x u + T y u :=
    h1RepUnique S fr (r _) (h1RepAdd S (r x) (r y))
  have m (x y : h1rats S j) : T (x*y) = fun u => T x u * y + x * T y u :=
    h1RepUnique S fr (r _) (h1RepMul S (r x) (r y))
  have c (x : Q) : T (h1Const S j x) = fun _ => 0 :=
    h1RepUnique S fr (r _) (h1RepConst S i x)
  have z : T 0 = fun _ => 0 := (map_zero (h1Const S j)) ▸ c 0
  let d (u : h1rats S j) : h1rats S j →+ h1rats S j :=
    { toFun := fun x => T x u
      map_zero' := congrFun z u
      map_add' := fun x y => congrFun (a x y) u }
  have p (u) : Leibniz (d u) := fun x y => congrFun (m x y) u
  intro u
  refine ⟨d u,p u,?_,fun x => congrFun (c x) u,fun k => congrFun
    (h1RepUnique S fr (r _) (h1RepVar S i k)) u⟩
  intro x hx
  by_contra bad
  have b : T x u ≠ 0 := bad
  have g : ∀ v y, Commute (T x v) y := fun v => derivationCentral (d v) (p v) x hx
  exact h (finitePull (h1Const S j) (opFinite (e x) g u b))

end H1Field

theorem h1Points (Q : Type) [DivisionRing Q] (S : Subring Q)
    (frac : ∀ v : Q, ∃ s ∈ S, s ≠ 0 ∧ s * v ∈ S)
    (inf : Infinite {t : Subring.center Q // t.val ∈ S})
    (big : ¬ Module.Finite (Subring.center Q) Q) (n j : ℕ) (hj : 2 ≤ j)
    (a l : CentralPolynomial Q n) (p b : Fin j → CentralPolynomial Q n) (u : CentralPolynomial Q n)
    (hu : ∀ y, Commute u y) (e : l * a + ∑ i, b i * p i = u) :
    ∃ x : Fin j → Q, (∀ i, x i ∈ S) ∧ ∃ N : ℕ,
      u^N ∈ combine (fun i => p i + towerConst Q n (x i) * a) := by
  haveI : Infinite (h1Lam S) := inf
  letI : DivisionRing (h1rats S j) := h1Div S j
  haveI := h1Proper S j
  obtain ⟨h,he,hc⟩ := h1TowerG (L := h1Filter S j) (h1rats S j).subtype (h1Const S j) (fun _ => rfl) n
  letI := towerNoetherian (h1rats S j) n
  letI := towerNontrivial (h1rats S j) n
  letI := towerNoZero (h1rats S j) n
  obtain ⟨N,hN⟩ := h1Generic (towerCenter (h1rats S j) n) hj (towerMap (h1Const S j) n) a l u p b e
    (h1TowerCentral (h1Const S j) (fun z hz y => h1ConstCentral S z hz y) n u hu) _
    (towerTuple (h1FreeRats S frac big j) n)
  obtain ⟨y,hy,hmem⟩ := h1Spec (towerMap (h1Const S j) n) _ h he (fun i y => towerConst Q n (y i))
    (fun i => by rw [hc]; rfl) _ (h1InEv S j) a p u N hN
  exact ⟨y,hy,N,hmem⟩

section H1Step
open OreLocalization

private lemma h1TCM {R S : Type} [Ring R] [Ring S] (g : R →+* S) (n : ℕ) (x : R) :
    towerMap g n (towerConst R n x) = towerConst S n (g x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Polynomial.map_C (towerMap g n)).trans (congrArg C ih)

private lemma h1ClearPoly {D A B Q : Type} [DivisionRing D] [Ring A] [Ring B] [Ring Q] (φ : A →+* B)
    (ψ : Polynomial D →+* A) (χ : Q →+* B) (g : Polynomial D →+* Q) (hc : ∀ x, φ (ψ x) = χ (g x))
    (H : ∀ q : B, ∃ f : Polynomial D, f ≠ 0 ∧ ∃ c : A, φ c = χ (g f) * q) :
    ∀ q : Polynomial B, ∃ f : Polynomial D, f ≠ 0 ∧ ∃ c : Polynomial A,
      Polynomial.mapRingHom φ c = Polynomial.C (χ (g f)) * q := by
  intro q
  induction q using Polynomial.induction_on' with
  | add q1 q2 a b =>
    obtain ⟨f1,h1,c1,e1⟩ := a
    obtain ⟨f2,h2,c2,e2⟩ := b
    obtain ⟨u,v,hu,e⟩ := commonLeft f1 f2 h2
    refine ⟨u*f1,mul_ne_zero hu h1,C (ψ u) * c1 + C (ψ v) * c2,?_⟩
    rw [map_add,map_mul,map_mul,e1,e2,Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.map_C,
      hc,hc,← mul_assoc,← mul_assoc,← C_mul,← C_mul,← map_mul χ,← map_mul χ,← map_mul g,
      ← map_mul g,e,mul_add]
  | monomial m r =>
    obtain ⟨f,hf,c,e⟩ := H r
    refine ⟨f,hf,monomial m c,?_⟩
    rw [Polynomial.coe_mapRingHom,Polynomial.map_monomial,e,C_mul_monomial]

private lemma h1Clear {D Q : Type} [DivisionRing D] [DivisionRing Q] (g : Polynomial D →+* Q)
    (gf : ∀ v : Q, ∃ r s : Polynomial D, s ≠ 0 ∧ g s * v = g r) (n : ℕ) :
    ∀ q : CentralPolynomial Q n, ∃ f : Polynomial D, f ≠ 0 ∧
      ∃ c : CentralPolynomial (Polynomial D) n, towerMap g n c = towerConst Q n (g f) * q := by
  induction n with
  | zero =>
    intro q
    obtain ⟨r,s,hs,e⟩ := gf q
    exact ⟨s,hs,r,e.symm⟩
  | succ n ih =>
    intro q
    obtain ⟨f,hf,c,e⟩ := h1ClearPoly (towerMap g n) (towerConst (Polynomial D) n) (towerConst Q n) g
      (h1TCM g n) ih q
    exact ⟨f,hf,c,e⟩

private lemma h1ClearAll {D Q : Type} [DivisionRing D] [DivisionRing Q] (g : Polynomial D →+* Q)
    (gf : ∀ v : Q, ∃ r s : Polynomial D, s ≠ 0 ∧ g s * v = g r) (n : ℕ) {ι : Type} [Fintype ι]
    (v : ι → CentralPolynomial Q n) : ∃ f : Polynomial D, f ≠ 0 ∧ ∀ i,
      ∃ c : CentralPolynomial (Polynomial D) n, towerMap g n c = towerConst Q n (g f) * v i := by
  classical
  suffices h : ∀ s : Finset ι, ∃ f : Polynomial D, f ≠ 0 ∧ ∀ i ∈ s,
      ∃ c : CentralPolynomial (Polynomial D) n, towerMap g n c = towerConst Q n (g f) * v i by
    obtain ⟨f,hf,h⟩ := h Finset.univ
    exact ⟨f,hf,fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,h⟩ := ih
    obtain ⟨f2,hf2,c2,e2⟩ := h1Clear g gf n (v i)
    obtain ⟨x,y,hx,e⟩ := commonLeft f f2 hf2
    refine ⟨x*f,mul_ne_zero hx hf,fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl|hk
    · refine ⟨towerConst _ n y * c2,?_⟩
      rw [map_mul,e2,h1TCM,← mul_assoc,← map_mul,← map_mul,e]
    · obtain ⟨c,ec⟩ := h k hk
      refine ⟨towerConst _ n x * c,?_⟩
      rw [map_mul,ec,h1TCM,← mul_assoc,← map_mul,← map_mul]

private lemma h1StepQ (D : Type) [DivisionRing D] [Infinite D] [Finite (Subring.center D)]
    (Q : Type) [DivisionRing Q] (g : Polynomial D →+* Q) (gi : Function.Injective g)
    (gf : ∀ v : Q, ∃ r s : Polynomial D, s ≠ 0 ∧ g s * v = g r) (n j : ℕ) (hj : 2 ≤ j)
    (a l : CentralPolynomial (Polynomial D) n) (p b : Fin j → CentralPolynomial (Polynomial D) n)
    (u : CentralPolynomial (Polynomial D) n) (hu : ∀ y, Commute u y)
    (e : l * a + ∑ i, b i * p i = u) :
    ∃ s : Fin j → Polynomial D, ∃ f : Polynomial D, f ≠ 0 ∧
      ∃ (N : ℕ) (c : Fin j → CentralPolynomial (Polynomial D) n),
        ∑ i, c i * (p i + towerConst (Polynomial D) n (s i) * a) =
          towerConst (Polynomial D) n f * u^N := by
  have gs : ∀ s : Polynomial D, s ≠ 0 → g s ≠ 0 := fun s hs h => hs (gi (h.trans (map_zero g).symm))
  have gc : ∀ z : Polynomial D, (∀ y, Commute z y) → ∀ y : Q, Commute (g z) y := by
    intro z hz y
    obtain ⟨r,s,hs,e⟩ := gf y
    have ye : y = (g s)⁻¹ * g r := by rw [← e,← mul_assoc,inv_mul_cancel₀ (gs s hs),one_mul]
    rw [ye]
    exact (((hz s).map g).inv_right₀).mul_right ((hz r).map g)
  have fr : ∀ v : Q, ∃ s ∈ g.range, s ≠ 0 ∧ s * v ∈ g.range := by
    intro v
    obtain ⟨r,s,hs,e⟩ := gf v
    exact ⟨g s,RingHom.mem_range.mpr ⟨s,rfl⟩,gs s hs,RingHom.mem_range.mpr ⟨r,e.symm⟩⟩
  have inf : Infinite {t : Subring.center Q // t.val ∈ g.range} := by
    refine Infinite.of_injective (fun m : ℕ => (⟨⟨g (X^m),Subring.mem_center_iff.mpr fun y =>
      (gc _ (fun y => commute_X_pow y m) y).eq.symm⟩,RingHom.mem_range.mpr ⟨_,rfl⟩⟩ :
        {t : Subring.center Q // t.val ∈ g.range})) ?_
    intro m m' h
    have t := gi (congrArg (fun t : {t : Subring.center Q // t.val ∈ g.range} => t.1.1) h)
    simpa using congrArg natDegree t
  have big : ¬ Module.Finite (Subring.center Q) Q := by
    intro h
    haveI := finitePull (g.comp C) h
    haveI := Module.finite_of_finite (Subring.center D) (M := D)
    exact not_finite D
  have hu' : ∀ y, Commute (towerMap g n u) y := h1TowerCentral g gc n u hu
  have e' : towerMap g n l * towerMap g n a + ∑ i, towerMap g n (b i) * towerMap g n (p i) =
      towerMap g n u := by
    rw [← e,map_add,map_mul,map_sum]
    simp only [map_mul]
  obtain ⟨x,hx,N,v,hv⟩ := h1Points Q g.range fr inf big n j hj (towerMap g n a) (towerMap g n l)
    (fun i => towerMap g n (p i)) (fun i => towerMap g n (b i)) (towerMap g n u) hu' e'
  choose s hs using fun i => RingHom.mem_range.mp (hx i)
  obtain ⟨f,hf,hc⟩ := h1ClearAll g gf n v
  choose c hc using hc
  refine ⟨s,f,hf,N,c,towerMono gi n ?_⟩
  rw [map_sum,map_mul,map_pow,h1TCM,← hv,Finset.mul_sum]
  simp only [map_mul,map_add,hc,h1TCM,hs,mul_assoc]

private lemma h1OreCond {D : Type} [DivisionRing D] (r : Polynomial D)
    (s : nonZeroDivisors (Polynomial D)) :
    ∃ (r' : Polynomial D) (s' : nonZeroDivisors (Polynomial D)), (s' : Polynomial D) * r = r' * s := by
  obtain ⟨a,b,ha,e⟩ := commonLeft r s (nonZeroDivisors.ne_zero s.2)
  exact ⟨b,⟨a,mem_nonZeroDivisors_of_ne_zero ha⟩,e⟩

private noncomputable def h1Ore (D : Type) [DivisionRing D] : OreSet (nonZeroDivisors (Polynomial D)) :=
  Classical.choice (nonempty_oreSet_iff_of_noZeroDivisors.mpr h1OreCond)

private lemma h1OreQ (D : Type) [DivisionRing D] :
    ∃ (Q : Type) (_ : DivisionRing Q) (g : Polynomial D →+* Q), Function.Injective g ∧
      ∀ v : Q, ∃ r s : Polynomial D, s ≠ 0 ∧ g s * v = g r := by
  letI := h1Ore D
  refine ⟨OreLocalization (nonZeroDivisors (Polynomial D)) (Polynomial D),inferInstance,
    OreLocalization.numeratorRingHom,?_,?_⟩
  · exact OreLocalization.numeratorHom_inj (fun x hx => (mem_nonZeroDivisorsLeft_iff _).mpr
      fun y h => (mul_eq_zero.mp h).resolve_left (nonZeroDivisors.ne_zero hx))
  · intro v
    induction v using OreLocalization.ind with
    | c r s => exact ⟨r,s,nonZeroDivisors.ne_zero s.2,OreLocalization.mul_cancel⟩

end H1Step

theorem h1Step (D : Type) [DivisionRing D] [Infinite D] [Finite (Subring.center D)] (k j : ℕ)
    (hj : 2 ≤ j) (a l : Polynomial (CentralPolynomial (Polynomial D) k))
    (p b : Fin j → Polynomial (CentralPolynomial (Polynomial D) k))
    (u : Polynomial (CentralPolynomial (Polynomial D) k)) (hu : ∀ y, Commute u y)
    (e : l * a + ∑ i, b i * p i = u) :
    ∃ s : Fin j → Polynomial D, ∃ f : Polynomial D, f ≠ 0 ∧
      ∃ (N : ℕ) (c : Fin j → Polynomial (CentralPolynomial (Polynomial D) k)),
        ∑ i, c i * (p i + baseC D k (s i) * a) = baseC D k f * u^N := by
  obtain ⟨Q,_,g,gi,gf⟩ := h1OreQ D
  exact h1StepQ D Q g gi gf (k+1) j hj a l p b u hu e

section H2Density
variable {D : Type} [DivisionRing D]

private lemma h2Kill {N : Type} [AddCommGroup N] [Module (Polynomial D) N]
    (k : ∀ v : N, ∃ q : Polynomial D, q ≠ 0 ∧ q • v = 0) (q : Polynomial D) (hq : q ≠ 0)
    {r : ℕ} (v : Fin r → N) :
    ∃ t : Polynomial D, t * q ≠ 0 ∧ ∀ i, (t*q) • v i = 0 := by
  induction r with
  | zero => exact ⟨1,by simpa using hq,fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨t,ht,h⟩ := ih (fun i => v i.succ)
    obtain ⟨s,hs,e⟩ := k ((t*q) • v 0)
    refine ⟨s*t,?_,?_⟩
    · rw [mul_assoc]; exact mul_ne_zero hs ht
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [mul_assoc,mul_smul]; exact e
      · rw [mul_assoc,mul_smul,h,smul_zero]

private lemma h2Many {I : Type} (s : Finset I) (a : I → Polynomial D) (q : Polynomial D)
    (hq : q ≠ 0) : ∃ t : Polynomial D, t ≠ 0 ∧ ∀ i ∈ s, ∃ w, t * a i = w * q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t,ht,h⟩ := ih
    obtain ⟨r,w,hr,e⟩ := commonLeft (t * a i) q hq
    refine ⟨r*t,mul_ne_zero hr ht,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact ⟨w,by rw [mul_assoc,e]⟩
    · obtain ⟨x,hx⟩ := h k hk
      exact ⟨r*x,by rw [mul_assoc,hx,mul_assoc]⟩

private lemma h2PL {N : Type} [AddCommGroup N] [Module (Polynomial D) N]
    [IsSimpleModule (Polynomial D) N]
    (faith : ∀ z : Polynomial D, (∀ v : N, z • v = 0) → z = 0)
    (kill : ∀ v : N, ∃ q : Polynomial D, q ≠ 0 ∧ q • v = 0) (r : ℕ) :
    ∀ (c : Fin r → D), LinearIndependent (Subring.center D) c → ∀ q : Polynomial D, q ≠ 0 →
    ∃ v : N, ∀ δ : Fin r → Module.End (Polynomial D) N,
      q • ∑ l, (C (c l) : Polynomial D) • δ l v = 0 → δ = 0 := by
  classical
  induction r with
  | zero => intro c _ q _; exact ⟨0,fun δ _ => Subsingleton.elim _ _⟩
  | succ r ih =>
    intro c hc q hq
    obtain ⟨hc',hn⟩ := linearIndependent_fin_succ.mp hc
    by_contra! bad
    let G : Polynomial D → N → Prop := fun q v => ∀ δ : Fin r → Module.End (Polynomial D) N,
      q • ∑ l, (C (c l.succ) : Polynomial D) • δ l v = 0 → δ = 0
    have good (q : Polynomial D) (hq : q ≠ 0) : ∃ v, G q v := ih _ hc' q hq
    have mono (t q : Polynomial D) (v : N) (h : G (t*q) v) : G q v := by
      intro δ e
      exact h δ (by rw [mul_smul,e,smul_zero])
    have small (q : Polynomial D) (v : N) (k : ∀ l : Fin r, q • ((C (c l.succ) : Polynomial D) • v) = 0)
        (δ : Fin r → Module.End (Polynomial D) N) :
        q • ∑ l, (C (c l.succ) : Polynomial D) • δ l v = 0 := by
      rw [Finset.smul_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← map_smul,← map_smul,k,map_zero]
    have shift (t q : Polynomial D) (v w : N) (h : G (t*q) w)
        (k : ∀ l : Fin r, (t*q) • ((C (c l.succ) : Polynomial D) • v) = 0) : G q (v + w) := by
      intro δ e
      apply h
      have e' : (t*q) • ∑ l, (C (c l.succ) : Polynomial D) • δ l (v+w) = 0 := by
        rw [mul_smul,e,smul_zero]
      simp only [map_add,smul_add,Finset.sum_add_distrib] at e'
      rwa [small _ _ k,zero_add] at e'
    let R : Polynomial D → N → (Fin r → Module.End (Polynomial D) N) → Prop := fun q v δ =>
      q • ((C (c 0) : Polynomial D) • v + ∑ l, (C (c l.succ) : Polynomial D) • δ l v) = 0
    have rel (v : N) (h : G q v) : ∃ δ, R q v δ := by
      obtain ⟨δ,e,n⟩ := bad v
      have n0 : δ 0 ≠ 0 := by
        intro z
        apply n
        rw [Fin.sum_univ_succ,z,LinearMap.zero_apply,smul_zero,zero_add] at e
        have := h _ e
        funext i
        refine Fin.cases z (fun i => congrFun this i) i
      let σ := (LinearEquiv.ofBijective (δ 0) (LinearMap.bijective_of_ne_zero n0)).symm
      have σ0 (x : N) : σ (δ 0 x) = x :=
        (LinearEquiv.ofBijective (δ 0) (LinearMap.bijective_of_ne_zero n0)).symm_apply_apply x
      refine ⟨fun l => σ.toLinearMap ∘ₗ δ l.succ,?_⟩
      have := congrArg σ e
      rw [map_smul,map_sum,map_zero,Fin.sum_univ_succ,map_smul,σ0] at this
      simp only [map_smul] at this
      exact this
    obtain ⟨v0,g0⟩ := good q hq
    obtain ⟨δ,e0⟩ := rel v0 g0
    obtain ⟨t,ht,k0⟩ := h2Kill kill q hq (fun l : Fin r => (C (c l.succ) : Polynomial D) • v0)
    have const (v : N) (h : G (t*q) v) : R q v δ := by
      obtain ⟨δ1,e1⟩ := rel v (mono _ _ _ h)
      obtain ⟨δ2,e2⟩ := rel (v0+v) (shift _ _ _ _ h k0)
      have key : q • (∑ l, (C (c l.succ) : Polynomial D) • (δ2 l - δ l) v0 +
          ∑ l, (C (c l.succ) : Polynomial D) • (δ2 l - δ1 l) v) = 0 := by
        have h3 : q • ((C (c 0) : Polynomial D) • (v0+v) +
            ∑ l, (C (c l.succ) : Polynomial D) • δ2 l (v0+v)) -
            q • ((C (c 0) : Polynomial D) • v0 + ∑ l, (C (c l.succ) : Polynomial D) • δ l v0) -
            q • ((C (c 0) : Polynomial D) • v + ∑ l, (C (c l.succ) : Polynomial D) • δ1 l v) = 0 := by
          rw [show _ = (0:N) from e2,show _ = (0:N) from e0,show _ = (0:N) from e1]
          simp
        rw [← h3,← smul_sub,← smul_sub]
        congr 1
        simp only [LinearMap.sub_apply,map_add,smul_add,smul_sub,Finset.sum_add_distrib,
          Finset.sum_sub_distrib]
        abel
      have k1 : δ2 - δ1 = 0 := by
        apply h
        have := congrArg (t • ·) key
        simp only [smul_zero] at this
        rw [← mul_smul,smul_add,small _ _ k0 (fun l => δ2 l - δ l),zero_add] at this
        exact this
      have k2 : δ2 - δ = 0 := by
        apply g0
        have z : ∀ l, δ2 l - δ1 l = 0 := fun l => congrFun k1 l
        simp only [z,LinearMap.zero_apply,smul_zero,Finset.sum_const_zero,add_zero] at key
        exact key
      have : δ1 = δ := by rw [← sub_eq_zero.mp k1,sub_eq_zero.mp k2]
      rw [← this]; exact e1
    have all (v : N) : R q v δ := by
      obtain ⟨s,hs,k1⟩ := h2Kill kill (t*q) ht (fun l : Fin r => (C (c l.succ) : Polynomial D) • v)
      obtain ⟨w,hw⟩ := good _ hs
      have a := const w (mono _ _ _ hw)
      have b := const (v+w) (shift _ _ _ _ hw k1)
      have h3 : q • ((C (c 0) : Polynomial D) • (v+w) +
            ∑ l, (C (c l.succ) : Polynomial D) • δ l (v+w)) -
            q • ((C (c 0) : Polynomial D) • w + ∑ l, (C (c l.succ) : Polynomial D) • δ l w) = 0 := by
        rw [show _ = (0:N) from a,show _ = (0:N) from b,sub_zero]
      show q • _ = 0
      rw [← h3,← smul_sub]
      congr 1
      simp only [map_add,smul_add,Finset.sum_add_distrib]
      abel
    let s := Finset.univ.image (fun l : Fin r => c l.succ)
    have hs : c 0 ∉ Submodule.span (Subring.center D) (s : Set D) := by
      have : (s : Set D) = Set.range (Fin.tail c) := by
        ext x; simp [s,Fin.tail]
      rw [this]; exact hn
    obtain ⟨f,hf,f0,f1⟩ := opSeparate s (c 0) hs
    obtain ⟨I,i,a,b,ef⟩ := opExpand hf
    obtain ⟨u,hu,w⟩ := h2Many (Finset.univ : Finset I) (fun m => C (a m)) q hq
    have fin (v : N) : (u * C (f (c 0))) • v = 0 := by
      have e1 : (C (f (c 0)) : Polynomial D) • v = ∑ m, (C (a m) : Polynomial D) •
          ((C (c 0) : Polynomial D) • ((C (b m) : Polynomial D) • v) +
            ∑ l, (C (c l.succ) : Polynomial D) • δ l ((C (b m) : Polynomial D) • v)) := by
        have e2 (x : D) (y : N) : ∑ m, (C (a m) : Polynomial D) • ((C x : Polynomial D) •
            ((C (b m) : Polynomial D) • y)) = (C (f x) : Polynomial D) • y := by
          rw [ef,map_sum,Finset.sum_smul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_mul,map_mul,mul_smul,mul_smul]
        simp only [smul_add,Finset.sum_add_distrib,Finset.smul_sum,map_smul]
        rw [e2,Finset.sum_comm]
        simp only [e2]
        rw [Finset.sum_eq_zero,add_zero]
        intro l _
        rw [f0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)),map_zero,zero_smul]
      rw [mul_smul,e1,Finset.smul_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      obtain ⟨x,hx⟩ := w m hm
      rw [← mul_smul,hx,mul_smul,show _ = (0:N) from all _,smul_zero]
    have := faith _ fin
    exact mul_ne_zero hu (by simpa using f1) this

end H2Density

section H2Dense
variable {D : Type} [DivisionRing D]
variable {M V : Type} [AddCommGroup M] [Module (Polynomial D) M] [AddCommGroup V]
  [Module (Polynomial D) V]

private lemma h2DL0 [IsArtinian (Polynomial D) M] [IsNoetherian (Polynomial D) M]
    (kill : ∀ v : M, ∃ q : Polynomial D, q ≠ 0 ∧ q • v = 0)
    (tors : ∀ g : Polynomial D, g ≠ 0 → (∀ y, Commute g y) → ∀ v : M, g • v = 0 → v = 0)
    {r : ℕ} (c : Fin r → D) (hc : LinearIndependent (Subring.center D) c)
    {I : Type} (g : I → Fin r → M →ₗ[Polynomial D] V) (P : Submodule (Polynomial D) V)
    (Y : Submodule (Polynomial D) M) (ne : Y ≠ ⊤) (big : ∀ B : Submodule (Polynomial D) M, B ≠ ⊤ → B ≤ Y)
    (out : ∃ m i, ∑ l, g i l ((C (c l) : Polynomial D) • m) ∉ P) (q : Polynomial D) (hq : q ≠ 0) :
    ∃ m, (∀ i, ∃ ρ : Polynomial D, ρ • q • ∑ l, g i l ((C (c l) : Polynomial D) • m) =
        ∑ l, g i l ((C (c l) : Polynomial D) • m)) ∧
      ∃ i, ∑ l, g i l ((C (c l) : Polynomial D) • m) ∉ P := by
  classical
  have co : IsCoatom Y := ⟨ne,fun B h => by
    by_contra n
    exact absurd (big B n) (not_le_of_gt h)⟩
  haveI sN : IsSimpleModule (Polynomial D) (M ⧸ Y) := isSimpleModule_iff_isCoatom.mpr co
  have faith : ∀ z : Polynomial D, (∀ v : M ⧸ Y, z • v = 0) → z = 0 := by
    let T : Ideal (Polynomial D) := Module.annihilator (Polynomial D) (M ⧸ Y)
    have byc : ByCenter (Polynomial D) := towerCenter D 1
    have t := byc T ⊥ (by
      intro t ht x
      rw [Module.mem_annihilator] at ht ⊢
      intro m
      rw [mul_smul,ht]) (by
      intro t ht tc
      by_contra n
      have n : t ≠ 0 := n
      rw [Module.mem_annihilator] at ht
      let f : M →ₗ[Polynomial D] M :=
        { toFun := fun m => t • m
          map_add' := smul_add t
          map_smul' := by
            intro s m
            rw [RingHom.id_apply,← mul_smul,← mul_smul,(tc s).eq] }
      have inj : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
        exact fun m h => tors t n tc m h
      have sur := IsArtinian.surjective_of_injective_endomorphism f inj
      apply ne
      rw [eq_top_iff]
      intro m _
      obtain ⟨w,rfl⟩ := sur m
      exact (Submodule.Quotient.mk_eq_zero Y).mp (ht (Submodule.Quotient.mk w)))
    intro z hz
    exact t (Module.mem_annihilator.mpr hz)
  have killN : ∀ v : M ⧸ Y, ∃ q : Polynomial D, q ≠ 0 ∧ q • v = 0 := by
    intro v
    obtain ⟨m,rfl⟩ := Submodule.Quotient.mk_surjective Y v
    obtain ⟨q,n,h⟩ := kill m
    exact ⟨q,n,by rw [← Submodule.Quotient.mk_smul,h,Submodule.Quotient.mk_zero]⟩
  obtain ⟨ν,hν⟩ := h2PL faith killN r c hc q hq
  obtain ⟨m,rfl⟩ := Submodule.Quotient.mk_surjective Y ν
  let E : Fin r → M := fun l => q • ((C (c l) : Polynomial D) • m)
  have full : Submodule.span (Polynomial D) {E} = ⊤ := by
    by_contra n
    obtain ⟨W,hW,le⟩ := (eq_top_or_exists_le_coatom (Submodule.span (Polynomial D) {E})).resolve_left n
    haveI sW : IsSimpleModule (Polynomial D) ((Fin r → M) ⧸ W) := isSimpleModule_iff_isCoatom.mpr hW
    let η := W.mkQ
    have hE : η E = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (le (Submodule.mem_span_singleton_self E))
    let η' : Fin r → M →ₗ[Polynomial D] ((Fin r → M) ⧸ W) := fun l =>
      η ∘ₗ LinearMap.single (Polynomial D) (fun _ => M) l
    have sum (y : Fin r → M) : η y = ∑ l, η' l (y l) := by
      have : y = ∑ l, Pi.single l (y l) := (Finset.univ_sum_single y).symm
      conv_lhs => rw [this,map_sum]
      rfl
    have fac (l : Fin r) : Y ≤ LinearMap.ker (η' l) := by
      by_cases z : η' l = 0
      · rw [z,LinearMap.ker_zero]; exact le_top
      have k := LinearMap.isCoatom_ker_of_surjective (LinearMap.surjective_of_ne_zero z)
      by_contra h
      have a := big _ k.1
      exact ne (k.2 Y (lt_of_le_not_ge a h))
    let ζ : Fin r → (M ⧸ Y) →ₗ[Polynomial D] ((Fin r → M) ⧸ W) := fun l => Y.liftQ (η' l) (fac l)
    have ζe (l : Fin r) (x : M) : ζ l (Submodule.Quotient.mk x) = η' l x := Submodule.liftQ_apply _ _ _
    have ex : ∃ l, ζ l ≠ 0 := by
      by_contra! z
      apply hW.1
      rw [eq_top_iff]
      intro y _
      rw [← Submodule.Quotient.mk_eq_zero W]
      show η y = 0
      rw [sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← ζe,z,LinearMap.zero_apply]
    obtain ⟨l0,n0⟩ := ex
    let e := LinearEquiv.ofBijective (ζ l0) (LinearMap.bijective_of_ne_zero n0)
    have d := hν (fun l => e.symm.toLinearMap ∘ₗ ζ l) (by
      rw [Finset.smul_sum]
      have : ∀ l, q • (C (c l) : Polynomial D) • (e.symm.toLinearMap ∘ₗ ζ l) (Submodule.Quotient.mk m) =
          e.symm (η' l (E l)) := by
        intro l
        rw [← map_smul,← map_smul,← Submodule.Quotient.mk_smul,← Submodule.Quotient.mk_smul,← ζe]
        rfl
      rw [Finset.sum_congr rfl (fun l _ => this l),← map_sum,← sum,hE,map_zero])
    have d0 := congrFun d l0
    apply n0
    ext x
    have := LinearMap.congr_fun d0 (Submodule.Quotient.mk x)
    have h2 : e.symm (ζ l0 (Submodule.Quotient.mk x)) = 0 := this
    rw [LinearEquiv.map_eq_zero_iff] at h2
    simpa using h2
  have gen (y : Fin r → M) : ∃ ρ : Polynomial D, ∀ l, ρ • q • ((C (c l) : Polynomial D) • m) = y l := by
    have : y ∈ Submodule.span (Polynomial D) {E} := by rw [full]; trivial
    obtain ⟨ρ,h⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨ρ,fun l => congrFun h l⟩
  have push (ρ : Polynomial D) (i : I) (y : Fin r → M)
      (h : ∀ l, ρ • q • ((C (c l) : Polynomial D) • m) = y l) :
      ρ • q • ∑ l, g i l ((C (c l) : Polynomial D) • m) = ∑ l, g i l (y l) := by
    simp only [Finset.smul_sum,← h,map_smul]
  refine ⟨m,?_,?_⟩
  · intro i
    obtain ⟨ρ,h⟩ := gen (fun l => (C (c l) : Polynomial D) • m)
    exact ⟨ρ,push ρ i _ h⟩
  · by_contra! all
    obtain ⟨w,i,h⟩ := out
    obtain ⟨ρ,e⟩ := gen (fun l => (C (c l) : Polynomial D) • w)
    apply h
    rw [← push ρ i _ e]
    exact P.smul_mem _ (P.smul_mem _ (all i))

private lemma h2DL [aM : IsArtinian (Polynomial D) M] [nM : IsNoetherian (Polynomial D) M]
    (kill : ∀ v : M, ∃ q : Polynomial D, q ≠ 0 ∧ q • v = 0)
    (tors : ∀ g : Polynomial D, g ≠ 0 → (∀ y, Commute g y) → ∀ v : M, g • v = 0 → v = 0)
    {r : ℕ} (c : Fin r → D) (hc : LinearIndependent (Subring.center D) c)
    {I : Type} (g : I → Fin r → M →ₗ[Polynomial D] V) (P : Submodule (Polynomial D) V)
    (out : ∃ m i, ∑ l, g i l ((C (c l) : Polynomial D) • m) ∉ P) (q : Polynomial D) (hq : q ≠ 0) :
    ∃ m, (∀ i, ∃ ρ : Polynomial D, ρ • q • ∑ l, g i l ((C (c l) : Polynomial D) • m) =
        ∑ l, g i l ((C (c l) : Polynomial D) • m)) ∧
      ∃ i, ∑ l, g i l ((C (c l) : Polynomial D) • m) ∉ P := by
  classical
  obtain ⟨Z,⟨m0,mZ,i0,o0⟩,hZ⟩ := IsArtinian.set_has_minimal
    {A : Submodule (Polynomial D) M | ∃ m ∈ A, ∃ i, ∑ l, g i l ((C (c l) : Polynomial D) • m) ∉ P}
    (by obtain ⟨m,i,h⟩ := out; exact ⟨⊤,m,trivial,i,h⟩)
  let g' : I → Fin r → Z →ₗ[Polynomial D] V := fun i l => g i l ∘ₗ Z.subtype
  have ge (i : I) (m : Z) : ∑ l, g' i l ((C (c l) : Polynomial D) • m) =
      ∑ l, g i l ((C (c l) : Polynomial D) • (m : M)) := rfl
  let In : Submodule (Polynomial D) Z → Prop := fun B =>
    ∀ m ∈ B, ∀ i, ∑ l, g' i l ((C (c l) : Polynomial D) • m) ∈ P
  obtain ⟨Y,hY,mx⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian (Polynomial D) Z) {B | In B}
    ⟨⊥,by
      intro m hm i
      rw [Submodule.mem_bot] at hm
      simp [hm]⟩
  have small (B : Submodule (Polynomial D) Z) (n : B ≠ ⊤) : In B := by
    by_contra h
    simp only [In,not_forall] at h
    obtain ⟨m,mB,i,h⟩ := h
    refine hZ (B.map Z.subtype) ⟨m,⟨m,mB,rfl⟩,i,h⟩ ?_
    refine lt_of_le_of_ne (Submodule.map_subtype_le Z B) ?_
    intro e
    apply n
    rw [eq_top_iff]
    intro x _
    have : (x : M) ∈ B.map Z.subtype := by rw [e]; exact x.2
    obtain ⟨y,yB,h⟩ := this
    rwa [← Subtype.ext h]
  have ne : Y ≠ ⊤ := by
    rintro rfl
    exact o0 (hY ⟨m0,mZ⟩ trivial i0)
  have big (B : Submodule (Polynomial D) Z) (n : B ≠ ⊤) : B ≤ Y := by
    have hB := small B n
    have hs : In (Y ⊔ B) := by
      intro m hm i
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hm
      simp only [smul_add,map_add,Finset.sum_add_distrib]
      exact P.add_mem (hY x hx i) (hB y hy i)
    have := mx _ hs
    by_contra h
    exact this (lt_of_le_not_ge le_sup_left fun k => h (le_sup_right.trans k))
  obtain ⟨m,h1,i,h2⟩ := h2DL0 (M := Z) (V := V)
    (fun v => by
      obtain ⟨q,n,h⟩ := kill v
      exact ⟨q,n,Subtype.ext h⟩)
    (fun g n gc v h => Subtype.ext (tors g n gc v (congrArg Subtype.val h)))
    c hc g' P Y ne big ⟨⟨m0,mZ⟩,i0,o0⟩ q hq
  exact ⟨m,h1,i,h2⟩

end H2Dense

section H2Sat
variable {R : Type} [Ring R]

private def h2Sat (U : Submonoid R) (cen : ∀ u ∈ U, ∀ y, Commute u y) (J : Ideal R) : Ideal R where
  carrier := {r | ∃ u ∈ U, u * r ∈ J}
  zero_mem' := ⟨1,U.one_mem,by rw [mul_zero]; exact J.zero_mem⟩
  add_mem' := by
    rintro a b ⟨u,hu,h⟩ ⟨v,hv,k⟩
    refine ⟨u*v,U.mul_mem hu hv,?_⟩
    rw [mul_add]
    refine J.add_mem ?_ ?_
    · rw [(cen u hu v).eq,mul_assoc]; exact J.mul_mem_left _ h
    · rw [mul_assoc]; exact J.mul_mem_left _ k
  smul_mem' := by
    rintro r a ⟨u,hu,h⟩
    refine ⟨u,hu,?_⟩
    rw [smul_eq_mul,← mul_assoc,(cen u hu r).eq,mul_assoc]
    exact J.mul_mem_left _ h

variable {U : Submonoid R} (cen : ∀ u ∈ U, ∀ y, Commute u y)

private lemma h2SatLe (J : Ideal R) : J ≤ h2Sat U cen J :=
  fun r h => ⟨1,U.one_mem,by rwa [one_mul]⟩

private lemma h2SatDiv (J : Ideal R) {u r : R} (hu : u ∈ U) (h : u * r ∈ h2Sat U cen J) :
    r ∈ h2Sat U cen J := by
  obtain ⟨v,hv,h⟩ := h
  exact ⟨v*u,U.mul_mem hv hu,by rwa [mul_assoc]⟩

private lemma h2SatMono {J K : Ideal R} (h : J ≤ h2Sat U cen K) : h2Sat U cen J ≤ h2Sat U cen K := by
  rintro r ⟨u,hu,k⟩
  exact h2SatDiv cen K hu (h k)

private lemma h2Inject [IsNoetherianRing R] (J : Ideal R) (z : R) (zc : ∀ y, Commute z y) (u : R)
    (hu : u ∈ U) (r : R) (h : u - z*r ∈ J) (m : R) (hm : z*m ∈ h2Sat U cen J) :
    m ∈ h2Sat U cen J := by
  have pc (n : ℕ) (y : R) : Commute (z^n) y := (zc y).pow_left n
  let K : ℕ →o Ideal R :=
    { toFun := fun n =>
        { carrier := {m | z^n * m ∈ h2Sat U cen J}
          zero_mem' := by show z^n * 0 ∈ h2Sat U cen J; rw [mul_zero]; exact Ideal.zero_mem _
          add_mem' := by
            intro a b ha hb
            show z^n * (a+b) ∈ h2Sat U cen J
            rw [mul_add]; exact Ideal.add_mem _ ha hb
          smul_mem' := by
            intro s a ha
            show z^n * (s • a) ∈ h2Sat U cen J
            rw [smul_eq_mul,← mul_assoc,(pc n s).eq,mul_assoc]
            exact Ideal.mul_mem_left _ _ ha }
      monotone' := by
        refine monotone_nat_of_le_succ fun n a ha => ?_
        show z^(n+1) * a ∈ h2Sat U cen J
        rw [pow_succ',mul_assoc]
        exact Ideal.mul_mem_left _ _ ha }
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) K
  have step (n : ℕ) (m : R) : u^n * m - z^n * m * r^n ∈ J := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : u^(n+1) * m - z^(n+1) * m * r^(n+1) =
          u * (u^n * m - z^n * m * r^n) + z^n * m * r^n * (u - z*r) := by
        have a : z^n * m * r^n * u = u * (z^n * m * r^n) := ((cen u hu _).eq).symm
        have b : z^n * m * r^n * (z * r) = z^(n+1) * m * r^(n+1) := by
          rw [← mul_assoc,← (zc _).eq,pow_succ',pow_succ]
          simp only [mul_assoc]
        rw [mul_sub,mul_sub,a,b,pow_succ',mul_assoc]
        abel
      rw [e]
      exact J.add_mem (J.mul_mem_left _ ih) (J.mul_mem_left _ h)
  have un : u^n ∈ U := U.pow_mem hu n
  have a1 : z * (z^n * m * r^n) ∈ h2Sat U cen J := by
    have : z * (z^n * m * r^n) = u^n * (z * m) - z * (u^n * m - z^n * m * r^n) := by
      have c : u^n * (z * m) = z * (u^n * m) := by
        rw [← mul_assoc,← mul_assoc,(zc (u^n)).eq]
      rw [mul_sub,c]
      abel
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hm)
      (Ideal.mul_mem_left _ _ (h2SatLe cen J (step n m)))
  have a2 : m * r^n ∈ K (n+1) := by
    show z^(n+1) * (m * r^n) ∈ h2Sat U cen J
    rw [pow_succ',mul_assoc,← mul_assoc (z^n)]
    exact a1
  rw [← hn (n+1) (Nat.le_succ n)] at a2
  have a3 : z^n * m * r^n ∈ h2Sat U cen J := by rw [mul_assoc]; exact a2
  have a4 := Ideal.add_mem _ (h2SatLe cen J (step n m)) a3
  rw [sub_add_cancel] at a4
  exact h2SatDiv cen J un a4

end H2Sat

section H2Base
variable {D : Type} [DivisionRing D]

private lemma h2Artin (I : Ideal (Polynomial D)) (f : Polynomial D) (hf : f ∈ I) (nz : f ≠ 0) :
    IsArtinian (Polynomial D) (Polynomial D ⧸ I) := by
  let N : Submodule D (Polynomial D ⧸ I) := Submodule.span D
    (Set.range fun i : Fin f.natDegree => (Submodule.Quotient.mk (X ^ (i:ℕ)) : Polynomial D ⧸ I))
  have low (p : Polynomial D) (h : p.degree < f.degree) : (Submodule.Quotient.mk p : Polynomial D ⧸ I) ∈ N := by
    by_cases z : p = 0
    · rw [z]; exact N.zero_mem
    have e : p = ∑ i : Fin f.natDegree, p.coeff i • (X ^ (i:ℕ) : Polynomial D) := by
      conv_lhs => rw [p.as_sum_range' f.natDegree (natDegree_lt_natDegree z h)]
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_X_eq_monomial]
    have e2 : (Submodule.Quotient.mk p : Polynomial D ⧸ I) =
        ∑ i : Fin f.natDegree, p.coeff i • (Submodule.Quotient.mk (X ^ (i:ℕ)) : Polynomial D ⧸ I) := by
      conv_lhs => rw [e]
      rw [← Submodule.mkQ_apply,map_sum]
      rfl
    rw [e2]
    exact Submodule.sum_mem _ fun i _ => N.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have all (n : ℕ) : ∀ p : Polynomial D, p.natDegree ≤ n → (Submodule.Quotient.mk p : Polynomial D ⧸ I) ∈ N := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp
      by_cases h : p.degree < f.degree
      · exact low p h
      have p0 : p ≠ 0 := by
        rintro rfl
        rw [degree_zero] at h
        exact h (bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr nz))
      have hd : f.natDegree ≤ p.natDegree := natDegree_le_natDegree (not_lt.mp h)
      let g := (C (p.leadingCoeff * f.leadingCoeff⁻¹) * X ^ (p.natDegree - f.natDegree)) * f
      have lf : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr nz
      have lp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr p0
      have lg : g.leadingCoeff = p.leadingCoeff := by
        simp only [g,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]
        rw [mul_assoc,inv_mul_cancel₀ lf,mul_one]
      have dg : p.degree = g.degree := by
        simp only [g,degree_mul,degree_X_pow]
        rw [degree_C (mul_ne_zero lp (inv_ne_zero lf)),zero_add,degree_eq_natDegree p0,
          degree_eq_natDegree nz,← Nat.cast_add,Nat.sub_add_cancel hd]
      have gI : (Submodule.Quotient.mk g : Polynomial D ⧸ I) = 0 :=
        (Submodule.Quotient.mk_eq_zero I).mpr (I.mul_mem_left _ hf)
      have lt := degree_sub_lt_left dg p0 lg.symm
      have e : (Submodule.Quotient.mk p : Polynomial D ⧸ I) = Submodule.Quotient.mk (p - g) := by
        rw [Submodule.Quotient.mk_sub,gI,sub_zero]
      rw [e]
      by_cases z : p - g = 0
      · rw [z]; exact N.zero_mem
      · have := natDegree_lt_natDegree z lt
        exact ih (p-g).natDegree (lt_of_lt_of_le this hp) _ le_rfl
  have top : N = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨p,rfl⟩ := Submodule.Quotient.mk_surjective I x
    exact all _ p le_rfl
  haveI : Module.Finite D (Polynomial D ⧸ I) := ⟨by
    show (⊤ : Submodule D _).FG
    rw [← top]
    exact Submodule.fg_span (Set.finite_range _)⟩
  exact isArtinian_of_tower D (inferInstance : IsArtinian D (Polynomial D ⧸ I))

private lemma h2Psi (I : Ideal (Polynomial D)) (f : Polynomial D) (hf : f ∈ I) (nz : f ≠ 0)
    (π : Polynomial D) (πc : ∀ y, Commute π y) (inj : ∀ m, π * m ∈ I → m ∈ I) :
    ∃ h, 1 - π * h ∈ I := by
  haveI := h2Artin I f hf nz
  let F : (Polynomial D ⧸ I) →ₗ[Polynomial D] (Polynomial D ⧸ I) :=
    { toFun := fun m => π • m
      map_add' := smul_add π
      map_smul' := by
        intro s m
        rw [RingHom.id_apply,← mul_smul,← mul_smul,(πc s).eq] }
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro m h
    obtain ⟨p,rfl⟩ := Submodule.Quotient.mk_surjective I m
    exact (Submodule.Quotient.mk_eq_zero I).mpr (inj p ((Submodule.Quotient.mk_eq_zero I).mp h))
  obtain ⟨m,h⟩ := IsArtinian.surjective_of_injective_endomorphism F hF (Submodule.Quotient.mk 1)
  obtain ⟨p,rfl⟩ := Submodule.Quotient.mk_surjective I m
  refine ⟨p,?_⟩
  have : (Submodule.Quotient.mk (π * p) : Polynomial D ⧸ I) = Submodule.Quotient.mk 1 := h
  rw [← Submodule.Quotient.mk_eq_zero I,Submodule.Quotient.mk_sub,this,sub_self]

private lemma h2Content {R : Type} [Ring R] [IsNoetherianRing R]
    (ι : Polynomial D →+* R)
    (oreR : ∀ t : Polynomial D, t ≠ 0 → ∀ r : R, ∃ t', t' ≠ 0 ∧ ∃ r', r * ι t' = ι t * r')
    (U : Submonoid R) (cen : ∀ u ∈ U, ∀ y, Commute u y)
    {j : ℕ} (hj : 2 ≤ j) (p α : Fin j → R) (ψ : Polynomial D) (hψ : ψ ≠ 0) (u1 : R) (hu1 : u1 ∈ U)
    (e : ∑ i, α i * p i = u1 * ι ψ) :
    ∃ g : Polynomial D, g ≠ 0 ∧ (∀ y, Commute g y) ∧ ∃ u ∈ U,
      u * ι g ∈ Ideal.span {x : R | ∃ s : Fin j → R, ∑ i, α i * s i = 0 ∧ ∃ i, s i = x} := by
  classical
  let c := Ideal.span {x : R | ∃ s : Fin j → R, ∑ i, α i * s i = 0 ∧ ∃ i, s i = x}
  have cr : ∀ x ∈ c, ∀ y, x * y ∈ c := by
    intro x hx y
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨s,hs,i,rfl⟩ := h
      refine Ideal.subset_span ⟨fun i => s i * y,?_,i,rfl⟩
      simp only [← mul_assoc]
      rw [← Finset.sum_mul,hs,zero_mul]
    | zero => rw [zero_mul]; exact c.zero_mem
    | add a b _ _ ha hb => rw [add_mul]; exact c.add_mem ha hb
    | smul r a _ ha => rw [smul_eq_mul,mul_assoc]; exact c.mul_mem_left _ ha
  let c2 : Ideal R :=
    { carrier := {r | ∃ t : Polynomial D, t ≠ 0 ∧ ∃ u ∈ U, r * ι t * u ∈ c}
      zero_mem' := ⟨1,one_ne_zero,1,U.one_mem,by rw [zero_mul,zero_mul]; exact c.zero_mem⟩
      add_mem' := by
        rintro a b ⟨t,ht,u,hu,h⟩ ⟨s,hs,v,hv,k⟩
        obtain ⟨t',ht',r',e⟩ := oreR s hs (ι t)
        refine ⟨t*t',mul_ne_zero ht ht',u*v,U.mul_mem hu hv,?_⟩
        rw [add_mul,add_mul]
        refine c.add_mem ?_ ?_
        · have : a * ι (t*t') * (u*v) = a * ι t * u * (ι t' * v) := by
            rw [map_mul]
            simp only [mul_assoc]
            rw [← mul_assoc (ι t') u v,← (cen u hu (ι t')).eq,mul_assoc]
          rw [this]; exact cr _ h _
        · have : b * ι (t*t') * (u*v) = b * ι s * v * (r' * u) := by
            rw [map_mul,e,(cen u hu v).eq]
            simp only [mul_assoc]
            rw [← mul_assoc r' v u,← (cen v hv r').eq,mul_assoc]
          rw [this]; exact cr _ k _
      smul_mem' := by
        rintro r a ⟨t,ht,u,hu,h⟩
        refine ⟨t,ht,u,hu,?_⟩
        rw [smul_eq_mul,mul_assoc,mul_assoc,← mul_assoc a]
        exact c.mul_mem_left _ h }
  have c2r : ∀ x ∈ c2, ∀ y, x * y ∈ c2 := by
    rintro x ⟨t,ht,u,hu,h⟩ y
    obtain ⟨t',ht',r',e⟩ := oreR t ht y
    refine ⟨t',ht',u,hu,?_⟩
    have : x * y * ι t' * u = x * ι t * u * r' := by
      rw [mul_assoc x,e]
      simp only [mul_assoc]
      rw [(cen u hu r').eq]
    rw [this]; exact cr _ h _
  haveI two : c2.IsTwoSided := ⟨fun {a} b h => c2r a h b⟩
  have c2c : c ≤ c2 := fun x h => ⟨1,one_ne_zero,1,U.one_mem,by simpa using h⟩
  have one : (1 : R) ∈ c2 := by
    by_contra n
    haveI : Nontrivial (R ⧸ c2) := Ideal.Quotient.nontrivial_iff.mpr ((Ideal.ne_top_iff_one _).mpr n)
    haveI : IsNoetherianRing (R ⧸ c2) :=
      isNoetherianRing_of_surjective R (R ⧸ c2) (Ideal.Quotient.mk c2) Ideal.Quotient.mk_surjective
    obtain ⟨v',nv,hv⟩ := rowRelation hj (fun i => Ideal.Quotient.mk c2 (p i))
    choose v ev using fun i => Ideal.Quotient.mk_surjective (I := c2) (v' i)
    have comm : ∀ s : Finset (Fin j), ∃ t : Polynomial D, t ≠ 0 ∧ ∀ k ∈ s, ∃ β, α k * ι t = ι ψ * β := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1,one_ne_zero,by simp⟩
      | @insert i s hi ih =>
        obtain ⟨t,ht,h⟩ := ih
        obtain ⟨w,hw,r',e⟩ := oreR ψ hψ (α i * ι t)
        refine ⟨t*w,mul_ne_zero ht hw,?_⟩
        intro k hk
        rw [map_mul,← mul_assoc]
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact ⟨r',e⟩
        · obtain ⟨β,hβ⟩ := h k hk
          exact ⟨β * ι w,by rw [hβ,mul_assoc]⟩
    obtain ⟨t,ht,h⟩ := comm Finset.univ
    choose β hβ using fun k => h k (Finset.mem_univ k)
    apply nv
    funext k
    rw [← ev k]
    show _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    let s : Fin j → R := fun i => (if i = k then u1 * ι t else 0) - p i * β k
    have hs : ∑ i, α i * s i = 0 := by
      simp only [s,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,if_true,← mul_assoc]
      rw [← Finset.sum_mul,e,mul_assoc u1,← hβ,← mul_assoc,(cen u1 hu1 (α k)).eq,sub_self]
    have hsc (i : Fin j) : s i ∈ c2 := c2c (Ideal.subset_span ⟨s,hs,i,rfl⟩)
    have key : v k * (u1 * ι t) ∈ c2 := by
      have e1 : v k * (u1 * ι t) = ∑ i, v i * s i + (∑ i, v i * p i) * β k := by
        simp only [s,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
          Finset.mem_univ,if_true,Finset.sum_mul,mul_assoc]
        rw [sub_add_cancel]
      rw [e1]
      refine c2.add_mem (c2.sum_mem fun i _ => c2.mul_mem_left _ (hsc i)) (c2r _ ?_ _)
      rw [← Ideal.Quotient.eq_zero_iff_mem,map_sum]
      simp only [map_mul,ev]
      exact hv
    obtain ⟨t',ht',u,hu,h⟩ := key
    refine ⟨t*t',mul_ne_zero ht ht',u1*u,U.mul_mem hu1 hu,?_⟩
    have : v k * ι (t*t') * (u1*u) = v k * (u1 * ι t) * ι t' * u := by
      rw [map_mul,← mul_assoc,← (cen u1 hu1 _).eq]
      simp only [← mul_assoc]
      rw [(cen u1 hu1 (v k)).eq]
    rw [this]; exact h
  obtain ⟨t,ht,u,hu,h⟩ := one
  rw [one_mul] at h
  let T : Ideal (Polynomial D) :=
    { carrier := {r | ∃ u ∈ U, u * ι r ∈ c}
      zero_mem' := ⟨1,U.one_mem,by rw [map_zero,mul_zero]; exact c.zero_mem⟩
      add_mem' := by
        rintro a b ⟨u,hu,h⟩ ⟨v,hv,k⟩
        refine ⟨u*v,U.mul_mem hu hv,?_⟩
        rw [map_add,mul_add]
        refine c.add_mem ?_ ?_
        · rw [(cen u hu v).eq,mul_assoc]; exact c.mul_mem_left _ h
        · rw [mul_assoc]; exact c.mul_mem_left _ k
      smul_mem' := by
        rintro r a ⟨u,hu,h⟩
        refine ⟨u,hu,?_⟩
        rw [smul_eq_mul,map_mul,← mul_assoc,(cen u hu _).eq,mul_assoc]
        exact c.mul_mem_left _ h }
  have byc : ByCenter (Polynomial D) := towerCenter D 1
  by_contra! no
  have := byc T ⊥ (by
    rintro x ⟨u,hu,h⟩ y
    refine ⟨u,hu,?_⟩
    rw [map_mul,← mul_assoc]
    exact cr _ h _) (by
    rintro x ⟨u,hu,h⟩ xc
    by_contra n
    exact no x n xc u hu h)
  exact ht (this (show t ∈ T from ⟨u,hu,by rwa [(cen u hu _).eq]⟩))

end H2Base

section H2Main
variable {D : Type} [DivisionRing D]

private lemma h2CombineLe {R : Type} [Ring R] {j : ℕ} (p : Fin j → R) (L : Ideal R)
    (h : ∀ i, p i ∈ L) : combine p ≤ L := by
  rintro x ⟨v,rfl⟩
  exact L.sum_mem fun i _ => L.mul_mem_left _ (h i)

private lemma h2Coeff {R : Type} [Ring R] (ι : Polynomial D →+* R)
    (cenι : ∀ g : Polynomial D, (∀ y, Commute g y) → ∀ y : R, Commute (ι g) y)
    (span : ∀ r : R, ∃ (n : ℕ) (d : Fin n → D) (g : Fin n → R),
      (∀ i y, Commute (g i) y) ∧ r = ∑ i, ι (C (d i)) * g i)
    {j : ℕ} (s : Fin j → R) :
    ∃ (r : ℕ) (c : Fin r → D) (z : Fin j → Fin r → R), LinearIndependent (Subring.center D) c ∧
      (∀ i l y, Commute (z i l) y) ∧ ∀ i, s i = ∑ l, ι (C (c l)) * z i l := by
  classical
  choose n d g hg e using fun i => span (s i)
  let W : Submodule (Subring.center D) D :=
    Submodule.span (Subring.center D) (Set.range fun x : (i : Fin j) × Fin (n i) => d x.1 x.2)
  haveI : Module.Finite (Subring.center D) W :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  let b := Module.finBasis (Subring.center D) W
  have dW (i : Fin j) (k : Fin (n i)) : d i k ∈ W := Submodule.subset_span ⟨⟨i,k⟩,rfl⟩
  let w (i : Fin j) (k : Fin (n i)) (l : Fin (Module.finrank (Subring.center D) W)) : D :=
    (b.repr ⟨d i k,dW i k⟩ l : Subring.center D)
  have wc (i k l) (y : Polynomial D) : Commute (C (w i k l) : Polynomial D) y := by
    show C (w i k l) * y = y * C (w i k l)
    ext m
    rw [coeff_C_mul,coeff_mul_C]
    exact (Subring.mem_center_iff.mp (b.repr ⟨d i k,dW i k⟩ l).2 (y.coeff m)).symm
  have we (i k) : d i k = ∑ l, (b l : D) * w i k l := by
    have h := congrArg Subtype.val (b.sum_repr ⟨d i k,dW i k⟩)
    simp only [Submodule.coe_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact (Subring.mem_center_iff.mp (b.repr ⟨d i k,dW i k⟩ l).2 (b l : D)).symm
  refine ⟨_,fun l => (b l : D),fun i l => ∑ k, ι (C (w i k l)) * g i k,?_,?_,?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · intro i l y
    exact Commute.sum_left _ _ _ fun k _ => (cenι _ (wc i k l) y).mul_left (hg i k y)
  · intro i
    rw [e i]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [we i k]
    simp only [map_sum,map_mul,Finset.sum_mul,mul_assoc]

theorem h2Local {D : Type} [DivisionRing D] {R : Type} [Ring R] [IsNoetherianRing R]
    [NoZeroDivisors R] [Nontrivial R]
    (ι : Polynomial D →+* R) (inj : Function.Injective ι)
    (oreR : ∀ t : Polynomial D, t ≠ 0 → ∀ r : R, ∃ t', t' ≠ 0 ∧ ∃ r', r * ι t' = ι t * r')
    (oreL : ∀ t : Polynomial D, t ≠ 0 → ∀ r : R, ∃ t', t' ≠ 0 ∧ ∃ r', ι t' * r = r' * ι t)
    (span : ∀ r : R, ∃ (n : ℕ) (d : Fin n → D) (g : Fin n → R),
      (∀ i y, Commute (g i) y) ∧ r = ∑ i, ι (C (d i)) * g i)
    (U : Submonoid R) (cen : ∀ u ∈ U, ∀ y, Commute u y) (U0 : (0 : R) ∉ U)
    (π : Polynomial D) (πc : ∀ y, Commute π y) (πu : ∀ h, π * h ≠ 1)
    (fac : ∀ g : Polynomial D, g ≠ 0 → (∀ y, Commute g y) →
      ∃ (e : ℕ) (g' : Polynomial D), g = π^e * g' ∧ ι g' ∈ U)
    {j : ℕ} (hj : 2 ≤ j) (a : R) (p : Fin j → R)
    (h1 : ∃ u ∈ U, ∃ (l : R) (b : Fin j → R), l * a + ∑ i, b i * p i = u)
    (h2 : ∃ u ∈ U, ∃ f : Polynomial D, f ≠ 0 ∧ u * ι f ∈ combine p)
    (h3 : ∃ u ∈ U, ∃ r : R, u - ι π * r ∈ combine p) :
    ∃ x : Fin j → R, ∃ u ∈ U, u ∈ combine (fun i => p i + x i * a) := by
  classical
  have cenι (g : Polynomial D) (gc : ∀ y, Commute g y) (y : R) : Commute (ι g) y := by
    obtain ⟨n,d,z,hz,rfl⟩ := span y
    refine Commute.sum_right _ _ _ fun i _ => ?_
    exact Commute.mul_right ((gc (C (d i))).map ι) ((hz i _).symm)
  have πR := cenι π πc
  obtain ⟨u0,hu0,r0,hr0⟩ := h3
  obtain ⟨uf,huf,f,nf,hf⟩ := h2
  let I : Ideal (Polynomial D) := (h2Sat U cen (combine p)).comap ι
  obtain ⟨h,hh⟩ := h2Psi I f (show ι f ∈ h2Sat U cen (combine p) from ⟨uf,huf,hf⟩) nf π πc (by
    intro m hm
    show ι m ∈ h2Sat U cen (combine p)
    refine h2Inject cen _ (ι π) πR u0 hu0 r0 hr0 _ ?_
    rw [← map_mul]
    exact hm)
  obtain ⟨ψ,eψ⟩ : ∃ ψ, ψ = 1 - π * h := ⟨_,rfl⟩
  rw [← eψ] at hh
  have nψ : ψ ≠ 0 := by
    intro e
    rw [eψ] at e
    exact πu h (sub_eq_zero.mp e).symm
  obtain ⟨u1,hu1,α,hα⟩ := hh
  let K : (Fin j → R) → Prop := fun s => ∑ i, α i * s i = 0
  let J : (Fin j → R) → Ideal R := fun s => h2Sat U cen (combine fun i => p i + s i * a)
  let B : Ideal R := h2Sat U cen (Ideal.span {ι ψ})
  have ψJ (s : Fin j → R) (hs : K s) : ι ψ ∈ J s := by
    refine ⟨u1,hu1,α,?_⟩
    simp only [mul_add,Finset.sum_add_distrib,← mul_assoc]
    rw [← Finset.sum_mul,show _ = (0:R) from hs,zero_mul,add_zero,hα]
  have BJ (s : Fin j → R) (hs : K s) : B ≤ J s := h2SatMono cen (by
    rw [Ideal.span_le,Set.singleton_subset_iff]
    exact ψJ s hs)
  have divπ (L : Ideal R) (hL : ι ψ ∈ L) (e : ℕ) (m : R) (hm : ι (π^e) * m ∈ h2Sat U cen L) :
      m ∈ h2Sat U cen L := by
    induction e with
    | zero => rwa [pow_zero,map_one,one_mul] at hm
    | succ e ih =>
      rw [pow_succ',map_mul,mul_assoc] at hm
      refine ih (h2Inject cen L (ι π) πR 1 U.one_mem (ι h) ?_ _ hm)
      rw [eψ,map_sub,map_one,map_mul] at hL
      exact hL
  have divg (L : Ideal R) (hL : ι ψ ∈ L) (g : Polynomial D) (ng : g ≠ 0) (gc : ∀ y, Commute g y)
      (m : R) (hm : ι g * m ∈ h2Sat U cen L) : m ∈ h2Sat U cen L := by
    obtain ⟨e,g',rfl,hg'⟩ := fac g ng gc
    rw [map_mul,mul_assoc] at hm
    exact h2SatDiv cen L hg' (divπ L hL e _ hm)
  obtain ⟨A,⟨s0,hs0,rfl⟩,mx⟩ := idealMax (fun A : Ideal R => ∃ s, K s ∧ J s = A)
    ⟨_,0,by simp [K],rfl⟩
  have claim (s : Fin j → R) (hs : K s) (i : Fin j) : s i * a ∈ J s0 := by
    by_contra bad
    obtain ⟨r,c,z,ci,zc,sz⟩ := h2Coeff ι cenι span s
    letI mod : Module (Polynomial D) (R ⧸ B) := Module.compHom _ ι
    have sm (q : Polynomial D) (x : R) : q • (Submodule.Quotient.mk x : R ⧸ B) =
        Submodule.Quotient.mk (ι q * x) := rfl
    have killV (x : R ⧸ B) : ∃ q : Polynomial D, q ≠ 0 ∧ q • x = 0 := by
      obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective B x
      obtain ⟨t,ht,r',e⟩ := oreL ψ nψ x
      refine ⟨t,ht,?_⟩
      rw [sm,Submodule.Quotient.mk_eq_zero,e]
      exact h2SatLe cen _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    let v : R ⧸ B := Submodule.Quotient.mk a
    let t := LinearMap.toSpanSingleton (Polynomial D) (R ⧸ B) v
    haveI nS : IsNoetherianRing (Polynomial D) := polyNoetherian
    haveI aM : IsArtinian (Polynomial D) (LinearMap.range t) := by
      obtain ⟨q,nq,hq⟩ := killV v
      haveI := h2Artin (LinearMap.ker t) q hq nq
      exact isArtinian_of_linearEquiv t.quotKerEquivRange
    haveI nM : IsNoetherian (Polynomial D) (LinearMap.range t) :=
      isNoetherian_of_surjective t.rangeRestrict t.range_rangeRestrict
    let mz (i : Fin j) (l : Fin r) : (R ⧸ B) →ₗ[Polynomial D] (R ⧸ B) :=
      { toFun := fun x => z i l • x
        map_add' := smul_add _
        map_smul' := by
          intro s x
          show z i l • (ι s • x) = ι s • (z i l • x)
          rw [← mul_smul,← mul_smul,(zc i l _).eq] }
    let g (i : Fin j) (l : Fin r) : LinearMap.range t →ₗ[Polynomial D] (R ⧸ B) :=
      mz i l ∘ₗ (LinearMap.range t).subtype
    have Θ (i : Fin j) (m : LinearMap.range t) (x : R) (h : m.1 = Submodule.Quotient.mk x) :
        ∑ l, g i l ((C (c l) : Polynomial D) • m) = Submodule.Quotient.mk (s i * x) := by
      have e (l : Fin r) : g i l ((C (c l) : Polynomial D) • m) =
          (Submodule.Quotient.mk (ι (C (c l)) * z i l * x) : R ⧸ B) := by
        show z i l • ((C (c l) : Polynomial D) • m.1) = _
        rw [h,sm,← Submodule.Quotient.mk_smul,smul_eq_mul,← mul_assoc,(zc i l _).eq]
      rw [Finset.sum_congr rfl fun l _ => e l,sz i,Finset.sum_mul]
      exact (map_sum B.mkQ _ _).symm
    let P : Submodule (Polynomial D) (R ⧸ B) :=
      { carrier := {y | ∃ x ∈ J s0, Submodule.Quotient.mk x = y}
        zero_mem' := ⟨0,Ideal.zero_mem _,rfl⟩
        add_mem' := by
          rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
          exact ⟨x+y,Ideal.add_mem _ hx hy,rfl⟩
        smul_mem' := by
          rintro q _ ⟨x,hx,rfl⟩
          exact ⟨ι q * x,Ideal.mul_mem_left _ _ hx,rfl⟩ }
    have PJ (x : R) : (Submodule.Quotient.mk x : R ⧸ B) ∈ P ↔ x ∈ J s0 := by
      constructor
      · rintro ⟨y,hy,e⟩
        have := BJ s0 hs0 ((Submodule.Quotient.eq B).mp e)
        have := Ideal.sub_mem _ hy this
        rwa [sub_sub_cancel] at this
      · exact fun h => ⟨x,h,rfl⟩
    obtain ⟨q',nq,hq'⟩ := h2Kill killV 1 one_ne_zero
      (fun i => (Submodule.Quotient.mk (p i + s0 i * a) : R ⧸ B))
    obtain ⟨q,eq⟩ : ∃ q, q = q' * 1 := ⟨_,rfl⟩
    rw [← eq] at nq hq'
    have hq (i : Fin j) : ι q * (p i + s0 i * a) ∈ B := (Submodule.Quotient.mk_eq_zero B).mp (hq' i)
    obtain ⟨m,d1,i1,d2⟩ := h2DL (M := LinearMap.range t) (V := R ⧸ B)
      (by
        rintro ⟨y,hy⟩
        obtain ⟨q,n,h⟩ := killV y
        exact ⟨q,n,Subtype.ext h⟩)
      (by
        rintro g ng gc ⟨y,hy⟩ h
        have h := congrArg Subtype.val h
        apply Subtype.ext
        obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective B y
        have h : (Submodule.Quotient.mk (ι g * x) : R ⧸ B) = 0 := h
        show (Submodule.Quotient.mk x : R ⧸ B) = 0
        rw [Submodule.Quotient.mk_eq_zero] at h ⊢
        exact divg _ (Ideal.mem_span_singleton_self _) g ng gc x h)
      c ci g P
      ⟨⟨v,1,by simp [t]⟩,i,by rw [Θ i _ a rfl,PJ]; exact bad⟩ q nq
    obtain ⟨ρ,hρ⟩ := m.2
    have em : m.1 = Submodule.Quotient.mk (ι ρ * a) := hρ.symm
    let s' : Fin j → R := fun i => s0 i + s i * ι ρ
    have hs' : K s' := by
      show ∑ i, α i * (s0 i + s i * ι ρ) = 0
      simp only [mul_add,Finset.sum_add_distrib,← mul_assoc]
      rw [← Finset.sum_mul,show _ = (0:R) from hs0,show _ = (0:R) from hs,zero_mul,add_zero]
    have pe (i : Fin j) : p i + s' i * a = (p i + s0 i * a) + s i * (ι ρ * a) := by
      show p i + (s0 i + s i * ι ρ) * a = _
      rw [add_mul,mul_assoc,add_assoc]
    have pm (i : Fin j) : (p i + s0 i * a) + s i * (ι ρ * a) ∈ J s' := by
      rw [← pe i]
      exact h2SatLe cen _ (inCombine (fun i => p i + s' i * a) i)
    have xm (i : Fin j) : s i * (ι ρ * a) ∈ J s' := by
      have e1 : ι q * (s i * (ι ρ * a)) ∈ J s' := by
        have := Ideal.sub_mem _ (Ideal.mul_mem_left _ (ι q) (pm i)) (BJ s' hs' (hq i))
        rwa [mul_add,add_sub_cancel_left] at this
      obtain ⟨ρ1,h⟩ := d1 i
      rw [Θ i m _ em,sm,sm] at h
      have h := BJ s' hs' ((Submodule.Quotient.eq B).mp h)
      have := Ideal.sub_mem _ (Ideal.mul_mem_left _ (ι ρ1) e1) h
      rwa [sub_sub_cancel] at this
    have le : J s0 ≤ J s' := h2SatMono cen (h2CombineLe _ _ fun i => by
      have := Ideal.sub_mem _ (pm i) (xm i)
      rwa [add_sub_cancel_right] at this)
    have := mx _ ⟨s',hs',rfl⟩ le (xm i1)
    rw [← PJ,← Θ i1 m _ em] at this
    exact d2 this
  obtain ⟨g,ng,gc,u,hu,hg⟩ := h2Content ι oreR U cen hj p α ψ nψ u1 hu1 hα
  have ca : ∀ x ∈ Ideal.span {x : R | ∃ s : Fin j → R, ∑ i, α i * s i = 0 ∧ ∃ i, s i = x},
      x * a ∈ J s0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨s,hs,i,rfl⟩ := h
      exact claim s hs i
    | zero => rw [zero_mul]; exact Ideal.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Ideal.add_mem _ hx hy
    | smul r x _ hx => rw [smul_eq_mul,mul_assoc]; exact Ideal.mul_mem_left _ _ hx
  obtain ⟨u2,hu2,l,b,hb⟩ := h1
  have zc (y : R) : Commute (u * ι g) y := (cen u hu y).mul_left (cenι g gc y)
  have e : (u * u2) * (ι g * 1) = (l - ∑ i, b i * s0 i) * (u * ι g * a) +
      (u * ι g) * ∑ i, b i * (p i + s0 i * a) := by
    have : u2 = (l - ∑ i, b i * s0 i) * a + ∑ i, b i * (p i + s0 i * a) := by
      rw [← hb]
      simp only [mul_add,sub_mul,Finset.sum_mul,Finset.sum_add_distrib,mul_assoc]
      abel
    rw [mul_one,mul_assoc,(cen u2 hu2 (ι g)).eq,← mul_assoc]
    conv_lhs => rw [this]
    rw [mul_add,← mul_assoc,(zc _).eq,mul_assoc (l - _)]
  have fin : (u * u2) * (ι g * 1) ∈ J s0 := by
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (ca _ hg)) (Ideal.mul_mem_left _ _ ?_)
    exact h2SatLe cen _ ⟨b,rfl⟩
  have idem : h2Sat U cen (J s0) ≤ J s0 := h2SatMono cen le_rfl
  have one := idem (divg (J s0) (ψJ s0 hs0) g ng gc 1
    (h2SatLe cen _ (h2SatDiv cen _ (U.mul_mem hu hu2) (h2SatLe cen _ fin |> idem))))
  obtain ⟨w,hw,h⟩ := one
  exact ⟨s0,w,hw,by rwa [mul_one] at h⟩

end H2Main

section H2Tower
variable {D : Type} [DivisionRing D]

private lemma h2Right (p t : Polynomial D) (ht : t ≠ 0) :
    ∃ t' w : Polynomial D, t' ≠ 0 ∧ p * t' = t * w := by
  let e := Polynomial.opRingEquiv D
  have n : e (MulOpposite.op t) ≠ 0 := by
    intro h
    rw [map_eq_zero_iff e e.injective] at h
    exact ht (MulOpposite.op_injective h)
  obtain ⟨r,s,hr,h⟩ := commonLeft (e (MulOpposite.op p)) (e (MulOpposite.op t)) n
  refine ⟨(e.symm r).unop,(e.symm s).unop,?_,?_⟩
  · intro z
    apply hr
    have : e.symm r = 0 := MulOpposite.unop_injective z
    exact (map_eq_zero_iff e.symm e.symm.injective).mp this
  · have := congrArg (fun x => (e.symm x).unop) h
    simpa using this

private lemma h2OreRight {R : Type} [Ring R] (ι : Polynomial D →+* R)
    (span : ∀ r : R, ∃ (n : ℕ) (d : Fin n → D) (g : Fin n → R),
      (∀ i y, Commute (g i) y) ∧ r = ∑ i, ι (C (d i)) * g i)
    (t : Polynomial D) (ht : t ≠ 0) (r : R) :
    ∃ t', t' ≠ 0 ∧ ∃ r', r * ι t' = ι t * r' := by
  classical
  obtain ⟨n,d,g,hg,rfl⟩ := span r
  have all : ∀ s : Finset (Fin n), ∃ t' : Polynomial D, t' ≠ 0 ∧ ∀ i ∈ s, ∃ w, C (d i) * t' = t * w := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_ne_zero,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨t',ht',h⟩ := ih
      obtain ⟨x,w,hx,e⟩ := h2Right (C (d i) * t') t ht
      refine ⟨t'*x,mul_ne_zero ht' hx,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact ⟨w,by rw [← mul_assoc,e]⟩
      · obtain ⟨y,hy⟩ := h k hk
        exact ⟨y*x,by rw [← mul_assoc,hy,mul_assoc]⟩
  obtain ⟨t',ht',h⟩ := all Finset.univ
  choose w hw using fun i => h i (Finset.mem_univ i)
  refine ⟨t',ht',∑ i, ι (w i) * g i,?_⟩
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc,(hg i _).eq,← mul_assoc,← map_mul,hw,map_mul,mul_assoc]

private lemma h2OreLeft {R : Type} [Ring R] (ι : Polynomial D →+* R)
    (span : ∀ r : R, ∃ (n : ℕ) (d : Fin n → D) (g : Fin n → R),
      (∀ i y, Commute (g i) y) ∧ r = ∑ i, ι (C (d i)) * g i)
    (t : Polynomial D) (ht : t ≠ 0) (r : R) :
    ∃ t', t' ≠ 0 ∧ ∃ r', ι t' * r = r' * ι t := by
  obtain ⟨n,d,g,hg,rfl⟩ := span r
  obtain ⟨t',ht',h⟩ := h2Many (Finset.univ : Finset (Fin n)) (fun i => C (d i)) t ht
  choose w hw using fun i => h i (Finset.mem_univ i)
  refine ⟨t',ht',∑ i, ι (w i) * g i,?_⟩
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,← map_mul,hw,map_mul,mul_assoc,mul_assoc,(hg i _).eq]

private lemma h2ConstSpan (D : Type) [DivisionRing D] (k : ℕ) :
    CentralSpan ((towerConst (Polynomial D) k).comp (C : D →+* Polynomial D)) := by
  induction k with
  | zero =>
    have h : CentralSpan (RingHom.id D) := fun x =>
      ⟨Fin 1,inferInstance,fun _ => x,fun _ => 1,by simp,by simp⟩
    have e : (towerConst (Polynomial D) 0).comp (C : D →+* Polynomial D) =
        (C : D →+* Polynomial D).comp (RingHom.id D) := rfl
    rw [e]
    exact polyCentralSpan h
  | succ k ih =>
    intro x
    obtain ⟨I,i,a,z,u,h⟩ := polyCentralSpan ih x
    refine ⟨I,i,a,z,u,?_⟩
    rw [← h]
    rfl

private lemma h2BaseSpan (D : Type) [DivisionRing D] (k : ℕ)
    (r : Polynomial (CentralPolynomial (Polynomial D) k)) :
    ∃ (n : ℕ) (d : Fin n → D) (g : Fin n → Polynomial (CentralPolynomial (Polynomial D) k)),
      (∀ i y, Commute (g i) y) ∧ r = ∑ i, baseC D k (C (d i)) * g i := by
  obtain ⟨I,i,a,z,u,h⟩ := polyCentralSpan (h2ConstSpan D k) r
  refine ⟨Fintype.card I,a ∘ (Fintype.equivFin I).symm,z ∘ (Fintype.equivFin I).symm,
    fun i y => u _ y,?_⟩
  rw [← h]
  exact ((Fintype.equivFin I).symm.sum_comp
    (fun k' => ((C : _ →+* _).comp ((towerConst (Polynomial D) k).comp C)) (a k') * z k')).symm

private lemma h2BaseInj (D : Type) [DivisionRing D] (k : ℕ) : Function.Injective (baseC D k) := by
  have : Function.Injective (towerConst (Polynomial D) k) := by
    induction k with
    | zero => exact fun _ _ h => h
    | succ k ih => exact (C_injective).comp ih
  exact (C_injective).comp this

private lemma h2Inst (D : Type) [DivisionRing D] (k : ℕ) :
    IsNoetherianRing (CentralPolynomial (Polynomial D) k) ∧
    NoZeroDivisors (CentralPolynomial (Polynomial D) k) ∧
    Nontrivial (CentralPolynomial (Polynomial D) k) := by
  induction k with
  | zero =>
    exact ⟨polyNoetherian (R := D),inferInstanceAs (NoZeroDivisors (Polynomial D)),
      inferInstanceAs (Nontrivial (Polynomial D))⟩
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih
    exact ⟨polyNoetherian (R := CentralPolynomial (Polynomial D) k),
      inferInstanceAs (NoZeroDivisors (Polynomial (CentralPolynomial (Polynomial D) k))),
      inferInstanceAs (Nontrivial (Polynomial (CentralPolynomial (Polynomial D) k)))⟩

theorem h2Tower (D : Type) [DivisionRing D] (k : ℕ)
    (U : Submonoid (Polynomial (CentralPolynomial (Polynomial D) k)))
    (cen : ∀ u ∈ U, ∀ y, Commute u y) (U0 : 0 ∉ U)
    (π : Polynomial D) (πc : ∀ y, Commute π y) (πu : ∀ h, π * h ≠ 1)
    (fac : ∀ g : Polynomial D, g ≠ 0 → (∀ y, Commute g y) →
      ∃ (e : ℕ) (g' : Polynomial D), g = π^e * g' ∧ baseC D k g' ∈ U)
    {j : ℕ} (hj : 2 ≤ j) (a : Polynomial (CentralPolynomial (Polynomial D) k))
    (p : Fin j → Polynomial (CentralPolynomial (Polynomial D) k))
    (h1 : ∃ u ∈ U, ∃ (l : Polynomial (CentralPolynomial (Polynomial D) k))
      (b : Fin j → Polynomial (CentralPolynomial (Polynomial D) k)), l * a + ∑ i, b i * p i = u)
    (h2 : ∃ u ∈ U, ∃ f : Polynomial D, f ≠ 0 ∧ u * baseC D k f ∈ combine p)
    (h3 : ∃ u ∈ U, ∃ r : Polynomial (CentralPolynomial (Polynomial D) k),
      u - baseC D k π * r ∈ combine p) :
    ∃ x : Fin j → Polynomial (CentralPolynomial (Polynomial D) k),
      ∃ u ∈ U, u ∈ combine (fun i => p i + x i * a) := by
  obtain ⟨n1,n2,n3⟩ := h2Inst D k
  haveI := polyNoetherian (R := CentralPolynomial (Polynomial D) k)
  exact h2Local (baseC D k) (h2BaseInj D k) (h2OreRight _ (h2BaseSpan D k))
    (h2OreLeft _ (h2BaseSpan D k)) (h2BaseSpan D k) U cen U0 π πc πu fac hj a p h1 h2 h3

end H2Tower

section H3Matrix
variable {B : Type} [Ring B] {U : Submonoid B}

/-- Elements that some element of `U` moves into `S`. -/
private def h3cl (hU : ∀ u ∈ U, ∀ b, Commute u b) {N : Type} [AddCommGroup N] [Module B N]
    (S : Submodule B N) : Submodule B N where
  carrier := {n | ∃ u ∈ U, u • n ∈ S}
  zero_mem' := ⟨1,U.one_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨u,hu,hx⟩ ⟨v,hv,hy⟩
    refine ⟨u*v,U.mul_mem hu hv,?_⟩
    rw [smul_add]
    refine S.add_mem ?_ ?_
    · rw [(hU u hu v).eq,mul_smul]; exact S.smul_mem v hx
    · rw [mul_smul]; exact S.smul_mem u hy
  smul_mem' := by
    rintro b x ⟨u,hu,hx⟩
    refine ⟨u,hu,?_⟩
    rw [← mul_smul,(hU u hu b).eq,mul_smul]
    exact S.smul_mem b hx

variable (hU : ∀ u ∈ U, ∀ b, Commute u b)
variable {N : Type} [AddCommGroup N] [Module B N]

private lemma h3le {S : Submodule B N} {n : N} (h : n ∈ S) : n ∈ h3cl hU S :=
  ⟨1,U.one_mem,by rwa [one_smul]⟩

private lemma h3cl_smul {S : Submodule B N} {n : N} {v : B} (hv : v ∈ U)
    (h : v • n ∈ h3cl hU S) : n ∈ h3cl hU S := by
  obtain ⟨u,hu,w⟩ := h
  exact ⟨u*v,U.mul_mem hu hv,by rwa [mul_smul]⟩

private lemma h3cl_idem {S : Submodule B N} {n : N} (h : n ∈ h3cl hU (h3cl hU S)) :
    n ∈ h3cl hU S := by
  obtain ⟨u,hu,w⟩ := h
  exact h3cl_smul hU hu w

/-- Columns `(a,c)` in `N` of length at least `m` whose span is dense for `U` shorten. -/
private def h3Good (N : Type) [AddCommGroup N] [Module B N] (m : ℕ) : Prop :=
  ∀ j : ℕ, m ≤ j → ∀ (a : N) (c : Fin j → N),
    (∀ S : Submodule B N, a ∈ S → (∀ i, c i ∈ S) → ∀ n, n ∈ h3cl hU S) →
      ∃ x : Fin j → B, ∀ S : Submodule B N, (∀ i, c i + x i • a ∈ S) → ∀ n, n ∈ h3cl hU S

private lemma h3base (h : RangeU B U) : h3Good hU B 2 := by
  intro j hj a c g
  obtain ⟨u,hu,w⟩ := g (Submodule.span B (insert a (Set.range c)))
    (Submodule.subset_span (Set.mem_insert _ _))
    (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i,rfl⟩)) 1
  obtain ⟨l,z,hz,e⟩ := Submodule.mem_span_insert.mp w
  obtain ⟨b,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hz
  obtain ⟨x,v,hv,d,q⟩ := h j hj a c ⟨u,hu,l,b,by simpa using e.symm⟩
  refine ⟨x,fun S hS n => ⟨v,hv,?_⟩⟩
  have : v ∈ S := by
    rw [← q]
    exact S.sum_mem fun i _ => S.smul_mem (d i) (hS i)
  rw [smul_eq_mul,(hU v hv n).eq]
  exact S.smul_mem n this

private lemma h3aux (h : RangeU B U) {m : ℕ} (hm : 2 ≤ m) (g : h3Good hU N m) {j : ℕ} (hj : m ≤ j)
    (a : B × N) (c : Fin (j+1) → B × N)
    (t : ∀ S : Submodule B (B × N), a ∈ S → (∀ i, c i ∈ S) → ∀ n, n ∈ h3cl hU S)
    (t1 : ∀ S : Submodule B B, (∀ i, (c i).1 ∈ S) → ∀ n, n ∈ h3cl hU S) :
    ∃ x : Fin (j+1) → B, ∀ S : Submodule B (B × N), (∀ i, c i + x i • a ∈ S) →
      ∀ n, n ∈ h3cl hU S := by
  obtain ⟨z,hz⟩ := h3base hU h j (by omega) (c 0).1 (fun i => (c i.succ).1)
    (fun S h0 hs => t1 S (Fin.cases h0 hs))
  let e : Fin j → B × N := fun i => c i.succ + z i • c 0
  obtain ⟨v,hv,w⟩ := hz (Submodule.span B (Set.range fun i => (e i).1))
    (fun i => Submodule.subset_span ⟨i,rfl⟩) 1
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp w
  replace hb : ∑ i, b i * (e i).1 = v := by simpa using hb
  let f : B × N := v • c 0 + ∑ i, ((1 - (c 0).1) * b i) • e i
  have f1 : f.1 = v := by
    have : f.1 = v * (c 0).1 + (1 - (c 0).1) * ∑ i, b i * (e i).1 := by
      simp [f,Prod.fst_sum,Finset.mul_sum,mul_assoc]
    rw [this,hb,(hU v hv _).eq,sub_mul,one_mul]
    abel
  let a' : B × N := v • a - a.1 • f
  let e' : Fin j → B × N := fun i => v • e i - (e i).1 • f
  have a1 : a'.1 = 0 := by simp [a',f1,(hU v hv a.1).eq]
  have e1 (i) : (e' i).1 = 0 := by simp only [e',Prod.fst_sub,Prod.smul_fst,f1,smul_eq_mul,(hU v hv (e i).1).eq,sub_self]
  have key : ∀ S : Submodule B N, a'.2 ∈ S → (∀ i, (e' i).2 ∈ S) → ∀ n, n ∈ h3cl hU S := by
    intro S ha he n
    let T : Submodule B (B × N) := S.map (LinearMap.inr B B N) ⊔ Submodule.span B {f}
    have ft : f ∈ T := Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)
    have a't : a' ∈ T := Submodule.mem_sup_left ⟨a'.2,ha,Prod.ext a1.symm rfl⟩
    have e't (i) : e' i ∈ T := Submodule.mem_sup_left ⟨(e' i).2,he i,Prod.ext (e1 i).symm rfl⟩
    have ca : a ∈ h3cl hU T := ⟨v,hv,by
      have := T.add_mem a't (T.smul_mem a.1 ft)
      simpa only [a',sub_add_cancel] using this⟩
    have ce (i) : e i ∈ h3cl hU T := ⟨v,hv,by
      have := T.add_mem (e't i) (T.smul_mem (e i).1 ft)
      simpa only [e',sub_add_cancel] using this⟩
    have c0 : c 0 ∈ h3cl hU T := by
      apply h3cl_smul hU hv
      have : v • c 0 = f - ∑ i, ((1 - (c 0).1) * b i) • e i := by simp only [f,add_sub_cancel_right]
      rw [this]
      exact Submodule.sub_mem _ (h3le hU ft)
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ce i))
    have cs (i : Fin j) : c i.succ ∈ h3cl hU T := by
      have := Submodule.sub_mem _ (ce i) (Submodule.smul_mem _ (z i) c0)
      simpa only [e,add_sub_cancel_right] using this
    obtain ⟨w,hw,m⟩ := h3cl_idem hU (t (h3cl hU T) ca (Fin.cases c0 cs) (0,n))
    obtain ⟨_,⟨s,hs,rfl⟩,q,hq,eq⟩ := Submodule.mem_sup.mp m
    obtain ⟨β,rfl⟩ := Submodule.mem_span_singleton.mp hq
    have u1 : β * v = 0 := by simpa [f1] using congrArg Prod.fst eq
    have u2 : s + β • f.2 = w • n := by simpa using congrArg Prod.snd eq
    refine ⟨v*w,U.mul_mem hv hw,?_⟩
    rw [mul_smul,← u2,smul_add,← mul_smul v β,(hU v hv β).eq,u1,zero_smul,add_zero]
    exact S.smul_mem v hs
  obtain ⟨x,hx⟩ := g j hj (v • a'.2) (fun i => (e' i).2) (fun S ha he n =>
    h3cl_idem hU (key (h3cl hU S) ⟨v,hv,ha⟩ (fun i => h3le hU (he i)) n))
  let x0 : B := -∑ i, (1 - (c 0).1) * b i * x i
  refine ⟨Fin.cons x0 (fun i => x i * v - z i * x0),?_⟩
  intro S hS
  have d0 : c 0 + x0 • a ∈ S := by simpa using hS 0
  have ds (i : Fin j) : c i.succ + (x i * v - z i * x0) • a ∈ S := by simpa using hS i.succ
  have de (i) : e i + (x i * v) • a ∈ S := by
    have := S.add_mem (ds i) (S.smul_mem (z i) d0)
    have q : e i + (x i * v) • a =
        c i.succ + (x i * v - z i * x0) • a + z i • (c 0 + x0 • a) := by
      simp only [e,smul_add,sub_smul,mul_smul]
      abel
    rwa [q]
  have fS : f ∈ S := by
    have := S.add_mem (S.smul_mem v d0) (S.sum_mem (t := Finset.univ) fun i _ =>
      S.smul_mem ((1 - (c 0).1) * b i) (de i))
    have q : v • (c 0 + x0 • a) + ∑ i, ((1 - (c 0).1) * b i) • (e i + (x i * v) • a) = f := by
      have z0 : v * x0 + ∑ i, (1 - (c 0).1) * b i * (x i * v) = 0 := by
        rw [(hU v hv x0).eq]
        simp only [x0,← mul_assoc,← Finset.sum_mul,neg_mul,neg_add_cancel]
      simp only [smul_add,Finset.sum_add_distrib,← mul_smul,← Finset.sum_smul]
      rw [show v • c 0 + (v * x0) • a + (∑ i, ((1 - (c 0).1) * b i) • e i +
          (∑ i, (1 - (c 0).1) * b i * (x i * v)) • a) =
          f + (v * x0 + ∑ i, (1 - (c 0).1) * b i * (x i * v)) • a by
        simp only [f,add_smul]; abel,z0,zero_smul,add_zero]
    rwa [q] at this
  have e'S (i) : e' i + x i • v • a' ∈ S := by
    have := S.sub_mem (S.smul_mem v (de i)) (S.smul_mem ((e i).1 + x i * v * a.1) fS)
    have q : e' i + x i • v • a' = v • (e i + (x i * v) • a) - ((e i).1 + x i * v * a.1) • f := by
      have cv : v * (x i * v) = x i * (v * v) := by rw [← mul_assoc,(hU v hv (x i)).eq,mul_assoc]
      simp only [e',a',smul_add,smul_sub,add_smul,← mul_smul,cv,mul_assoc]
      abel
    rwa [q]
  have tail (n : N) : ((0:B),n) ∈ h3cl hU S := by
    obtain ⟨w,hw,m⟩ := hx (S.comap (LinearMap.inr B B N)) (fun i => by
      have q : ((0:B),(e' i).2 + x i • v • a'.2) = e' i + x i • v • a' :=
        Prod.ext (by simp [e1,a1]) (by simp)
      change ((0:B),(e' i).2 + x i • v • a'.2) ∈ S
      rw [q]
      exact e'S i) n
    refine ⟨w,hw,?_⟩
    have q : w • ((0:B),n) = (0,w • n) := Prod.ext (by simp) rfl
    rw [q]
    exact m
  have one : ((1:B),(0:N)) ∈ h3cl hU S := by
    apply h3cl_smul hU hv
    have q : v • ((1:B),(0:N)) = f - (0,f.2) := Prod.ext (by simp [f1]) (by simp)
    rw [q]
    exact Submodule.sub_mem _ (h3le hU fS) (tail _)
  intro n
  have q : n = n.1 • ((1:B),(0:N)) + (0,n.2) := Prod.ext (by simp) (by simp)
  rw [q]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ one) (tail _)

private lemma h3step (h : RangeU B U) {m : ℕ} (hm : 2 ≤ m) (g : h3Good hU N m) :
    h3Good hU (B × N) (m+1) := by
  intro j hj a c t
  obtain ⟨j,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  obtain ⟨y,hy⟩ := h3base hU h (j+1) (by omega) a.1 (fun i => (c i).1) (by
    intro S ha hc n
    obtain ⟨u,hu,w⟩ := t (S.comap (LinearMap.fst B B N)) ha hc (n,0)
    exact ⟨u,hu,w⟩)
  obtain ⟨x,hx⟩ := h3aux hU h hm g (by omega : m ≤ j) a (fun i => c i + y i • a)
    (fun S ha hc => t S ha (fun i => by
      simpa only [add_sub_cancel_right] using S.sub_mem (hc i) (S.smul_mem (y i) ha)))
    (fun S hS => hy S hS)
  refine ⟨fun i => y i + x i,fun S hS => hx S (fun i => ?_)⟩
  have := hS i
  rwa [add_smul,← add_assoc] at this

private lemma h3equiv {N' : Type} [AddCommGroup N'] [Module B N'] (e : N ≃ₗ[B] N') {m : ℕ}
    (g : h3Good hU N m) : h3Good hU N' m := by
  intro j hj a c t
  obtain ⟨x,hx⟩ := g j hj (e.symm a) (fun i => e.symm (c i)) (by
    intro S ha hc n
    obtain ⟨u,hu,w⟩ := t (S.comap e.symm.toLinearMap) ha hc (e n)
    exact ⟨u,hu,by simpa using w⟩)
  refine ⟨x,fun S hS n => ?_⟩
  obtain ⟨u,hu,w⟩ := hx (S.comap e.toLinearMap) (fun i => by simpa using hS i) (e.symm n)
  exact ⟨u,hu,by simpa using w⟩

private lemma h3rows (h : RangeU B U) (r : ℕ) : h3Good hU (Fin (r+1) → B) (r+2) := by
  induction r with
  | zero => exact h3equiv hU (LinearEquiv.funUnique (Fin 1) B B).symm (h3base hU h)
  | succ r ih =>
    exact h3equiv hU (Fin.consLinearEquiv B (fun _ : Fin (r+2) => B)) (h3step hU h (by omega) ih)

private lemma h3multi {m : ℕ} (g : h3Good hU N m) (s : ℕ) : ∀ (a : Fin s → N) (J : Type) [Fintype J]
    (_ : m ≤ Fintype.card J) (c : J → N),
    (∀ S : Submodule B N, (∀ i, a i ∈ S) → (∀ i, c i ∈ S) → ∀ n, n ∈ h3cl hU S) →
    ∃ t : J → N, (∀ i, t i ∈ Submodule.span B (Set.range a)) ∧
      ∀ S : Submodule B N, (∀ i, c i + t i ∈ S) → ∀ n, n ∈ h3cl hU S := by
  induction s with
  | zero =>
    intro a J _ _ c h
    exact ⟨fun _ => 0,fun _ => Submodule.zero_mem _,fun S hS => h S (fun i => i.elim0)
      (fun i => by simpa using hS i)⟩
  | succ s ih =>
    intro a J _ hm c h
    let e := Fintype.equivFin (Fin s ⊕ J)
    let d : Fin s ⊕ J → N := Sum.elim (fun i => a i.succ) c
    obtain ⟨x,hx⟩ := g (Fintype.card (Fin s ⊕ J)) (by rw [Fintype.card_sum]; omega) (a 0)
      (fun i => d (e.symm i)) (fun S ha hd => h S
        (Fin.cases ha (fun i => by simpa [d] using hd (e (inl i))))
        (fun i => by simpa [d] using hd (e (inr i))))
    obtain ⟨t,ht,w⟩ := ih (fun i => a i.succ + x (e (inl i)) • a 0) J hm
      (fun i => c i + x (e (inr i)) • a 0) (fun S ha hc => hx S (fun i => by
        obtain ⟨k,rfl⟩ := e.surjective i
        rw [e.symm_apply_apply]
        cases k with
        | inl k => exact ha k
        | inr k => exact hc k))
    have mem (i) : a i ∈ Submodule.span B (Set.range a) := Submodule.subset_span ⟨i,rfl⟩
    refine ⟨fun i => x (e (inr i)) • a 0 + t i,fun i => ?_,fun S hS => w S (fun i => ?_)⟩
    · refine Submodule.add_mem _ (Submodule.smul_mem _ _ (mem 0)) (Submodule.span_le.mpr ?_ (ht i))
      rintro _ ⟨k,rfl⟩
      exact Submodule.add_mem _ (mem _) (Submodule.smul_mem _ _ (mem 0))
    · rw [add_assoc]
      exact hS i

private lemma h3common {S : Submodule B N} {I : Type} (n : I → N) (h : ∀ i, n i ∈ h3cl hU S)
    (s : Finset I) : ∃ u ∈ U, ∀ i ∈ s, u • n i ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,U.one_mem,by simp⟩
  | insert i s _ ih =>
    obtain ⟨u,hu,w⟩ := ih
    obtain ⟨v,hv,z⟩ := h i
    refine ⟨u*v,U.mul_mem hu hv,fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl|hk
    · rw [mul_smul]; exact S.smul_mem u z
    · rw [(hU u hu v).eq,mul_smul]; exact S.smul_mem v (w k hk)

include hU in
theorem h3mat (h : RangeU B U) {r : ℕ} (hr : 0 < r) {j : ℕ} (hj : 2 ≤ j)
    (a : Matrix (Fin r) (Fin r) B) (c : Fin j → Matrix (Fin r) (Fin r) B)
    (H : ∃ u ∈ U, ∃ (l : Matrix (Fin r) (Fin r) B) (b : Fin j → Matrix (Fin r) (Fin r) B),
      l * a + ∑ i, b i * c i = Matrix.scalar (Fin r) u) :
    ∃ x : Fin j → Matrix (Fin r) (Fin r) B, ∃ u ∈ U, ∃ b : Fin j → Matrix (Fin r) (Fin r) B,
      ∑ i, b i * (c i + x i * a) = Matrix.scalar (Fin r) u := by
  obtain ⟨u,hu,l,b,eq⟩ := H
  obtain ⟨r,rfl⟩ : ∃ i, r = i+1 := ⟨r-1,by omega⟩
  obtain ⟨t,ht,w⟩ := h3multi hU (h3rows hU h r) (r+1) (fun p => a p) (Fin j × Fin (r+1))
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; nlinarith)
    (fun k => c k.1 k.2) (by
      intro S ha hc n
      have single (p) : (Pi.single p 1 : Fin (r+1) → B) ∈ h3cl hU S := by
        refine ⟨u,hu,?_⟩
        have q : u • (Pi.single p 1 : Fin (r+1) → B) =
            ∑ q, l p q • a q + ∑ i, ∑ q, b i p q • c i q := by
          funext s
          have := congrFun (congrFun eq p) s
          simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply] at this
          simp only [Pi.smul_apply,Pi.add_apply,Finset.sum_apply,smul_eq_mul,this]
          simp [Matrix.diagonal_apply,Pi.single_apply,eq_comm]
        rw [q]
        exact S.add_mem (S.sum_mem fun q _ => S.smul_mem _ (ha q))
          (S.sum_mem fun i _ => S.sum_mem fun q _ => S.smul_mem _ (hc (i,q)))
      rw [← Finset.univ_sum_single n]
      refine Submodule.sum_mem _ fun p _ => ?_
      have q : (Pi.single p (n p) : Fin (r+1) → B) = n p • Pi.single p 1 := by
        funext s; simp [Pi.single_apply]
      rw [q]
      exact Submodule.smul_mem _ _ (single p))
  choose X hX using fun k => (Submodule.mem_span_range_iff_exists_fun B).mp (ht k)
  let S := Submodule.span B (Set.range fun k : Fin j × Fin (r+1) => c k.1 k.2 + t k)
  obtain ⟨v,hv,z⟩ := h3common hU (S := S) (fun p => (Pi.single p 1 : Fin (r+1) → B))
    (fun p => w S (fun k => Submodule.subset_span ⟨k,rfl⟩) _) Finset.univ
  choose d hd using fun p => (Submodule.mem_span_range_iff_exists_fun B).mp (z p (Finset.mem_univ p))
  refine ⟨fun i => Matrix.of fun q s => X (i,q) s,v,hv,fun i => Matrix.of fun p q => d p (i,q),?_⟩
  ext p s
  have e := congrFun (hd p) s
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Fintype.sum_prod_type] at e
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.add_apply,Matrix.of_apply]
  have f (i q) : t (i,q) s = ∑ y, X (i,q) y * a y s := by
    rw [← hX (i,q)]
    simp [Finset.sum_apply]
  simp only [← f]
  rw [e]
  simp [Matrix.diagonal_apply,Pi.single_apply,eq_comm]

end H3Matrix

section H3Tower
variable {S Q : Type} [Ring S] [Ring Q] {r : ℕ}

private lemma h3choose {A : Type} [Ring A] (P : ℕ → A → Prop) (N : ℕ) (h : ∀ m, ∃ x, P m x)
    (z : ∀ m, N ≤ m → P m 0) : ∃ p : Polynomial A, ∀ m, P m (p.coeff m) := by
  choose f hf using h
  refine ⟨∑ m ∈ Finset.range N, monomial m (f m),fun m => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]
  split_ifs with l
  · exact hf m
  · exact z m (by omega)

private lemma h3coeffCentral {A : Type} [Ring A] {w : Polynomial A} (h : ∀ y, Commute w y)
    (m : ℕ) (y : A) : Commute (w.coeff m) y := by
  have := congrArg (fun p => p.coeff m) (h (C y)).eq
  simp only [coeff_mul_C,coeff_C_mul] at this
  exact this

private lemma h3polyCentral {A : Type} [Ring A] {w : Polynomial A}
    (h : ∀ m y, Commute (w.coeff m) y) (y : Polynomial A) : Commute w y := by
  show w * y = y * w
  ext m
  rw [coeff_mul,coeff_mul,← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun i _ => (h _ _).eq

/-- `ρ` is onto, its kernel is generated by `π`, and it is onto on centres. -/
private def h3Red (r : ℕ) (ρ : S →+* Matrix (Fin r) (Fin r) Q) (π : S) : Prop :=
  Function.Surjective ρ ∧ (∀ s, ρ s = 0 ↔ ∃ t, s = π * t) ∧
    ∀ w : Q, (∀ y, Commute w y) → ∃ z : S, (∀ y, Commute z y) ∧ ρ z = Matrix.scalar (Fin r) w

private lemma h3poly (ρ : S →+* Matrix (Fin r) (Fin r) Q) :
    ∃ σ : Polynomial S →+* Matrix (Fin r) (Fin r) (Polynomial Q),
      ∀ p i j m, ((σ p) i j).coeff m = ρ (p.coeff m) i j := by
  let f : S →+* Matrix (Fin r) (Fin r) (Polynomial Q) :=
    (C : Q →+* Polynomial Q).mapMatrix.comp ρ
  have cx (s : S) : Commute (f s) (Matrix.scalar (Fin r) (X : Polynomial Q)) :=
    (Matrix.scalar_commute X (fun y => commute_X y) _).symm
  refine ⟨eval₂RingHom' f _ cx,?_⟩
  intro p i j m
  change ((eval₂ f _ p) i j).coeff m = _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add,Matrix.add_apply,coeff_add,hp,hq,coeff_add,map_add,Matrix.add_apply]
  | monomial n s =>
    rw [eval₂_monomial,← map_pow,Matrix.scalar_apply,Matrix.mul_diagonal,coeff_monomial]
    change (C (ρ s i j) * X ^ n).coeff m = _
    rw [coeff_C_mul_X_pow]
    by_cases e : m = n
    · rw [if_pos e,if_pos e.symm]
    · rw [if_neg e,if_neg (fun h => e h.symm),map_zero,Matrix.zero_apply]

private lemma h3redPoly {ρ : S →+* Matrix (Fin r) (Fin r) Q} {π : S} (h : h3Red r ρ π)
    {σ : Polynomial S →+* Matrix (Fin r) (Fin r) (Polynomial Q)}
    (e : ∀ p i j m, ((σ p) i j).coeff m = ρ (p.coeff m) i j) : h3Red r σ (C π) := by
  obtain ⟨sur,ker,cen⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro W
    obtain ⟨p,hp⟩ := h3choose (fun m x => ρ x = Matrix.of fun i j => (W i j).coeff m)
      ((∑ i, ∑ j, (W i j).natDegree) + 1) (fun m => sur _) (by
        intro m hm
        ext i j
        rw [map_zero,Matrix.zero_apply,Matrix.of_apply,coeff_eq_zero_of_natDegree_lt]
        have a : (W i j).natDegree ≤ ∑ j, (W i j).natDegree :=
          Finset.single_le_sum (f := fun j => (W i j).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have b : ∑ j, (W i j).natDegree ≤ ∑ i, ∑ j, (W i j).natDegree :=
          Finset.single_le_sum (f := fun i => ∑ j, (W i j).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega)
    refine ⟨p,?_⟩
    ext i j m
    rw [e,hp,Matrix.of_apply]
  · intro p
    constructor
    · intro hp
      obtain ⟨t,ht⟩ := h3choose (fun m x => p.coeff m = π * x) (p.natDegree + 1)
        (fun m => (ker _).mp (by
          ext i j
          rw [← e,hp,Matrix.zero_apply,coeff_zero,Matrix.zero_apply]))
        (fun m hm => by rw [mul_zero,coeff_eq_zero_of_natDegree_lt (by omega)])
      refine ⟨t,?_⟩
      ext m
      rw [coeff_C_mul,ht]
    · rintro ⟨t,rfl⟩
      ext i j m
      rw [e,coeff_C_mul,(ker _).mpr ⟨_,rfl⟩,Matrix.zero_apply,Matrix.zero_apply,coeff_zero]
  · intro w hw
    obtain ⟨p,hp⟩ := h3choose (fun m x => (∀ y, Commute x y) ∧ ρ x = Matrix.scalar (Fin r) (w.coeff m))
      (w.natDegree + 1) (fun m => cen _ (h3coeffCentral hw m)) (fun m hm => ⟨fun y => Commute.zero_left y,by
        rw [map_zero,coeff_eq_zero_of_natDegree_lt (by omega),map_zero]⟩)
    refine ⟨p,h3polyCentral fun m => (hp m).1,?_⟩
    ext i j m
    rw [e,(hp m).2]
    simp only [Matrix.scalar_apply,Matrix.diagonal_apply]
    split_ifs <;> simp

private lemma h3tower {ρ : S →+* Matrix (Fin r) (Fin r) Q} {π : S} (h : h3Red r ρ π) (k : ℕ) :
    ∃ σ : CentralPolynomial S k →+* Matrix (Fin r) (Fin r) (CentralPolynomial Q k),
      h3Red r σ (towerConst S k π) := by
  induction k with
  | zero => exact ⟨ρ,h⟩
  | succ k ih =>
    obtain ⟨σ,hσ⟩ := ih
    obtain ⟨τ,e⟩ := h3poly σ
    exact ⟨τ,h3redPoly hσ e⟩

private lemma h3scalar (hr : 0 < r) {ρ : S →+* Matrix (Fin r) (Fin r) Q}
    (sur : Function.Surjective ρ) {z : S} (hz : ∀ y, Commute z y) :
    ∃ w : Q, (∀ y, Commute w y) ∧ ρ z = Matrix.scalar (Fin r) w := by
  have cz (M : Matrix (Fin r) (Fin r) Q) : Commute (ρ z) M := by
    obtain ⟨s,rfl⟩ := sur M
    exact (hz s).map ρ
  haveI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨w,hw⟩ := Matrix.mem_range_scalar_of_commute_single (M := ρ z)
    (fun i j _ => (cz (Matrix.single i j 1)).symm)
  refine ⟨w,fun y => ?_,hw.symm⟩
  have := cz (Matrix.scalar (Fin r) y)
  rw [← hw] at this
  apply (Matrix.scalar_inj (n := Fin r)).mp
  rw [map_mul,map_mul]
  exact this.eq

theorem h3transfer {P : Type} [Ring P] [NoZeroDivisors P] (hr : 0 < r)
    {ρ : P →+* Matrix (Fin r) (Fin r) Q} {π : P} (pc : ∀ y, Commute π y) (p0 : π ≠ 0)
    (h : h3Red r ρ π) (M : Ideal (Subring.center P)) [mm : M.IsMaximal]
    (pM : (⟨π,Subring.mem_center_iff.mpr fun y => (pc y).eq.symm⟩ : Subring.center P) ∈ M)
    (L : Loc Q)
    {j : ℕ} (hj : 2 ≤ j) (a : Polynomial P) (c : Fin j → Polynomial P)
    (H : ∃ u ∈ outside P M, ∃ (l : Polynomial P) (b : Fin j → Polynomial P), l * a + ∑ i, b i * c i = u) :
    ∃ x : Fin j → Polynomial P, ∃ u ∈ outside P M,
      ∃ (s : Polynomial P) (b : Fin j → Polynomial P), ∑ i, b i * (c i + x i * a) + C π * s = u := by
  haveI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have com (z : Subring.center P) (y : P) : Commute z.val y := (Subring.mem_center_iff.mp z.property y).symm
  have ex (z : Subring.center P) : ∃ w : Subring.center Q, ρ z.val = Matrix.scalar (Fin r) w.val := by
    obtain ⟨w,hw,e⟩ := h3scalar hr h.1 (com z)
    exact ⟨⟨w,Subring.mem_center_iff.mpr fun y => (hw y).eq.symm⟩,e⟩
  choose f hf using ex
  have inj {v w : Subring.center Q} (e : Matrix.scalar (Fin r) v.val = Matrix.scalar (Fin r) w.val) :
      v = w := Subtype.ext (Matrix.scalar_inj.mp e)
  let θ : Subring.center P →+* Subring.center Q :=
    { toFun := f
      map_one' := inj (by rw [← hf]; simp only [Subring.coe_one,map_one])
      map_zero' := inj (by rw [← hf]; simp only [Subring.coe_zero,map_zero])
      map_mul' := fun v w => inj (by rw [← hf]; simp only [Subring.coe_mul,map_mul,hf])
      map_add' := fun v w => inj (by rw [← hf]; simp only [Subring.coe_add,map_add,hf]) }
  have hθ (z : Subring.center P) : ρ z.val = Matrix.scalar (Fin r) (θ z).val := hf z
  have θs : Function.Surjective θ := by
    intro w
    obtain ⟨z,hz,e⟩ := h.2.2 w.val fun y => (Subring.mem_center_iff.mp w.property y).symm
    refine ⟨⟨z,Subring.mem_center_iff.mpr fun y => (hz y).eq.symm⟩,inj ?_⟩
    rw [← hθ,e]
  have θk (z : Subring.center P) (e : θ z = 0) : z ∈ M := by
    obtain ⟨t,ht⟩ := (h.2.1 z.val).mp (by rw [hθ,e]; simp)
    have ct (y : P) : t * y = y * t := by
      apply mul_left_cancel₀ p0
      rw [← mul_assoc,← ht,(com z y).eq,ht,← mul_assoc,← (pc y).eq,mul_assoc]
    have : z = ⟨π,Subring.mem_center_iff.mpr fun y => (pc y).eq.symm⟩ *
        ⟨t,Subring.mem_center_iff.mpr fun y => (ct y).symm⟩ := Subtype.ext ht
    rw [this]
    exact M.mul_mem_right _ pM
  have back (z : Subring.center P) (e : θ z ∈ M.map θ) : z ∈ M := by
    obtain ⟨m,hm,q⟩ := (Ideal.mem_map_iff_of_surjective θ θs).mp e
    have := M.add_mem (θk (z - m) (by rw [map_sub,q,sub_self])) hm
    rwa [sub_add_cancel] at this
  haveI : (M.map θ).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective θ θs mm).resolve_left fun t => ?_
    exact mm.ne_top ((Ideal.eq_top_iff_one _).mpr (back 1 (by rw [t]; trivial)))
  obtain ⟨σ,e⟩ := h3poly ρ
  have hσ := h3redPoly h e
  have σC (z : Subring.center P) : σ (C z.val) = Matrix.scalar (Fin r) (C (θ z).val) := by
    ext i j m
    rw [e,coeff_C]
    simp only [Matrix.scalar_apply,Matrix.diagonal_apply]
    split_ifs with h1 h2 h2 <;> simp [hθ,coeff_C,h1,h2]
  obtain ⟨u,⟨z,hz,rfl⟩,l,b,eq⟩ := H
  have cU : ∀ u ∈ outside Q (M.map θ), ∀ b, Commute u b := by
    rintro _ ⟨w,_,rfl⟩ b
    refine h3polyCentral (fun m y => ?_) b
    change Commute ((C w.val).coeff m) y
    rw [coeff_C]
    split_ifs
    · exact (Subring.mem_center_iff.mp w.property y).symm
    · exact Commute.zero_left y
  obtain ⟨x,_,⟨w,hw,rfl⟩,d,q⟩ := h3mat cU (L (M.map θ)) hr hj (σ a) (fun i => σ (c i))
    ⟨_,⟨θ z,fun t => hz (back z t),rfl⟩,σ l,fun i => σ (b i),by
      have := congrArg σ eq
      simp only [map_add,map_sum,map_mul] at this
      rw [this]
      exact σC z⟩
  obtain ⟨v,rfl⟩ := θs w
  choose x' hx using fun i => hσ.1 (x i)
  choose d' hd using fun i => hσ.1 (d i)
  obtain ⟨s,hs⟩ := (hσ.2.1 (C v.val - ∑ i, d' i * (c i + x' i * a))).mp (by
    simp only [map_sub,map_add,map_sum,map_mul,hx,hd]
    rw [q,σC]
    exact sub_self _)
  refine ⟨x',C v.val,⟨v,fun t => hw (Ideal.mem_map_of_mem θ t),rfl⟩,s,d',?_⟩
  rw [← hs]
  abel

end H3Tower

section H3Prime

private lemma h3centStep {A F : Type} [Ring A] [CommRing F] (f : F →+* Subring.center A)
    (hf : f.FiniteType) : ∃ g : F →+* Subring.center (Polynomial A), g.FiniteType := by
  have com (z : Subring.center A) (y : A) : Commute z.val y := (Subring.mem_center_iff.mp z.property y).symm
  have cc (z : Subring.center A) : (C z.val : Polynomial A) ∈ Subring.center (Polynomial A) := by
    refine Subring.mem_center_iff.mpr fun y => (h3polyCentral (fun m y => ?_) y).eq.symm
    rw [coeff_C]
    split_ifs
    · exact com z y
    · exact Commute.zero_left y
  have cx : (X : Polynomial A) ∈ Subring.center (Polynomial A) :=
    Subring.mem_center_iff.mpr fun y => (commute_X y).eq.symm
  let ι : Subring.center A →+* Subring.center (Polynomial A) :=
    ((C : A →+* Polynomial A).comp (Subring.center A).subtype).codRestrict _ cc
  let Φ : Polynomial (Subring.center A) →+* Subring.center (Polynomial A) :=
    eval₂RingHom ι ⟨X,cx⟩
  have Φs : Function.Surjective Φ := by
    intro w
    have hw (m) : w.val.coeff m ∈ Subring.center A := Subring.mem_center_iff.mpr fun y =>
      (h3coeffCentral (fun y => (Subring.mem_center_iff.mp w.property y).symm) m y).eq.symm
    refine ⟨∑ m ∈ Finset.range (w.val.natDegree+1), C (⟨w.val.coeff m,hw m⟩ : Subring.center A) * X^m,
      Subtype.ext ?_⟩
    conv_rhs => rw [w.val.as_sum_range_C_mul_X_pow]
    rw [map_sum,AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Φ,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X]
    rfl
  have Cf : (C : Subring.center A →+* Polynomial (Subring.center A)).FiniteType := by
    rw [← Polynomial.algebraMap_eq]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact ⟨Φ.comp (C.comp f),(Cf.comp hf).comp_surjective Φs⟩

private lemma h3centType (D : Type) [DivisionRing D] (k : ℕ) :
    ∃ g : Subring.center D →+* Subring.center (CentralPolynomial (Polynomial D) k), g.FiniteType := by
  induction k with
  | zero => exact h3centStep (RingHom.id _) (RingHom.FiniteType.id _)
  | succ k ih =>
    obtain ⟨g,hg⟩ := ih
    exact h3centStep g hg

set_option maxHeartbeats 1000000 in
private lemma h3order (D : Type) [DivisionRing D] [Finite (Subring.center D)] (k : ℕ)
    (M : Ideal (Subring.center (CentralPolynomial (Polynomial D) k))) [mm : M.IsMaximal]
    (t : Subring.center (CentralPolynomial (Polynomial D) k)) (ht : t ∉ M) :
    ∃ m : ℕ, 1 ≤ m ∧ t^m - 1 ∈ M := by
  obtain ⟨g,hg⟩ := h3centType D k
  letI : Field (Subring.center (CentralPolynomial (Polynomial D) k) ⧸ M) := Ideal.Quotient.field M
  let q := (Ideal.Quotient.mk M).comp g
  have hq : q.FiniteType := hg.comp_surjective Ideal.Quotient.mk_surjective
  letI : Algebra (Subring.center D) (Subring.center (CentralPolynomial (Polynomial D) k) ⧸ M) := q.toAlgebra
  haveI : Algebra.FiniteType (Subring.center D) (Subring.center (CentralPolynomial (Polynomial D) k) ⧸ M) := hq
  haveI : Module.Finite (Subring.center D) (Subring.center (CentralPolynomial (Polynomial D) k) ⧸ M) :=
    finite_of_finite_type_of_isJacobsonRing _ _
  haveI : Finite (Subring.center (CentralPolynomial (Polynomial D) k) ⧸ M) :=
    Module.finite_of_finite (Subring.center D)
  have nz : Ideal.Quotient.mk M t ≠ 0 := fun e => ht (Ideal.Quotient.eq_zero_iff_mem.mp e)
  let u := Units.mk0 _ nz
  refine ⟨Nat.card (Subring.center (CentralPolynomial (Polynomial D) k) ⧸ M)ˣ,Nat.card_pos,?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have := congrArg Units.val (pow_card_eq_one' (x := u))
  rw [Units.val_pow_eq_pow_val,Units.val_one] at this
  rw [map_sub,map_pow,map_one,sub_eq_zero]
  first
  | exact this
  | convert this using 1

private lemma h3constCentral {S : Type} [Ring S] (k : ℕ) {z : S} (h : z ∈ Subring.center S) :
    towerConst S k z ∈ Subring.center (CentralPolynomial S k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    refine Subring.mem_center_iff.mpr fun y => (h3polyCentral (fun m y => ?_) y).eq.symm
    change Commute ((C (towerConst S k z)).coeff m) y
    rw [coeff_C]
    split_ifs
    · exact (Subring.mem_center_iff.mp ih y).symm
    · exact Commute.zero_left y

private lemma h3constInj {S : Type} [Ring S] (k : ℕ) : Function.Injective (towerConst S k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih => exact Polynomial.C_injective.comp ih

private lemma h3noZero (S : Type) [Ring S] [NoZeroDivisors S] (k : ℕ) :
    NoZeroDivisors (CentralPolynomial S k) := by
  induction k with
  | zero => exact inferInstanceAs (NoZeroDivisors S)
  | succ k ih =>
    haveI := ih
    exact inferInstanceAs (NoZeroDivisors (Polynomial (CentralPolynomial S k)))

private lemma h3unique {D : Type} [Ring D] {π p q r p' q' : Polynomial D} (hπ : π.Monic)
    (h : r + π * q = p) (d : r.degree < π.degree) (h' : p' + π * q' = p) (d' : p'.degree < π.degree) :
    r = p' ∧ q = q' := by
  have a := div_modByMonic_unique q r hπ ⟨h,d⟩
  have b := div_modByMonic_unique q' p' hπ ⟨h',d'⟩
  exact ⟨a.2.symm.trans b.2,a.1.symm.trans b.1⟩

private lemma h3ofConst {D : Type} [Ring D] {w : Polynomial D} (h : ∀ d : D, C d * w = w * C d) :
    w ∈ Subring.center (Polynomial D) := by
  refine Subring.mem_center_iff.mpr fun y => (h3polyCentral (fun m d => ?_) y).eq.symm
  have := congrArg (fun p => p.coeff m) (h d)
  simp only [coeff_mul_C,coeff_C_mul] at this
  exact this.symm

private lemma h3divide {D : Type} [DivisionRing D] {π t : Polynomial D} (mo : π.Monic)
    (pc : ∀ y, y * π = π * y) (tc : ∀ y, y * t = t * y) :
    ∃ r ∈ Subring.center (Polynomial D), ∃ q ∈ Subring.center (Polynomial D),
      r + π * q = t ∧ r.degree < π.degree := by
  have eq := modByMonic_add_div t π
  have dr := degree_modByMonic_lt t mo
  generalize t %ₘ π = r at eq dr
  generalize t /ₘ π = q at eq
  have key (d : D) : C d * r = r * C d ∧ C d * q = q * C d := by
    apply h3unique (p := C d * t) mo
    · rw [← eq,mul_add,← mul_assoc,← mul_assoc,pc]
    · refine lt_of_le_of_lt ((degree_mul_le _ _).trans ?_) dr
      calc (C d).degree + r.degree ≤ 0 + r.degree := by gcongr; exact degree_C_le
        _ = r.degree := zero_add _
    · rw [tc,← eq,add_mul,mul_assoc]
    · refine lt_of_le_of_lt ((degree_mul_le _ _).trans ?_) dr
      calc r.degree + (C d).degree ≤ r.degree + 0 := by gcongr; exact degree_C_le
        _ = r.degree := add_zero _
  exact ⟨r,h3ofConst fun d => (key d).1,q,h3ofConst fun d => (key d).2,eq,dr⟩

private lemma h3monic {D : Type} [DivisionRing D] {r : Polynomial D}
    (rc : r ∈ Subring.center (Polynomial D)) (r0 : r ≠ 0) :
    ∃ s ∈ Subring.center (Polynomial D), (s * r).Monic ∧ (s * r).natDegree = r.natDegree := by
  have l0 : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr r0
  have lc (y : D) : Commute y r.leadingCoeff := (h3coeffCentral
    (fun y => (Subring.mem_center_iff.mp rc y).symm) _ y).symm
  refine ⟨C r.leadingCoeff⁻¹,h3ofConst fun d => ?_,
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ l0),natDegree_C_mul (inv_ne_zero l0)⟩
  rw [← C_mul,← C_mul,(lc d).inv_right₀.eq]

set_option maxHeartbeats 1000000 in
/-- A prime of the centre of `D[y]` with torsion quotient has a monic generator. -/
private lemma h3gen (D : Type) [DivisionRing D] (m : Ideal (Subring.center (Polynomial D)))
    (ord : ∀ t, t ∉ m → ∃ n : ℕ, 1 ≤ n ∧ t^n - 1 ∈ m) :
    ∃ π : Subring.center (Polynomial D), π.val.Monic ∧ π ∈ m ∧ ∀ t ∈ m, ∃ q, t = π * q := by
  classical
  have cx : (X : Polynomial D) ∈ Subring.center (Polynomial D) :=
    Subring.mem_center_iff.mpr fun y => (commute_X y).eq.symm
  have ne : ∃ n : ℕ, ∃ z : Subring.center (Polynomial D), z.val.Monic ∧ z ∈ m ∧ z.val.natDegree = n := by
    by_cases h : (⟨X,cx⟩ : Subring.center (Polynomial D)) ∈ m
    · exact ⟨(X : Polynomial D).natDegree,⟨X,cx⟩,monic_X,h,rfl⟩
    · obtain ⟨n,hn,e⟩ := ord _ h
      refine ⟨_,(⟨X,cx⟩ : Subring.center (Polynomial D))^n - 1,?_,e,rfl⟩
      have mon : ((X : Polynomial D)^n - 1).Monic := by
        have := monic_X_pow_sub_C (1:D) (show n ≠ 0 by omega)
        rwa [C_1] at this
      first
      | rw [AddSubgroupClass.coe_sub,SubmonoidClass.coe_pow,OneMemClass.coe_one]
        exact mon
      | push_cast
        exact mon
      | exact mon
  obtain ⟨π,mo,hm,dπ⟩ := Nat.find_spec ne
  refine ⟨π,mo,hm,fun t ht => ?_⟩
  obtain ⟨r,rc,q,qc,eq,dr⟩ := h3divide mo (Subring.mem_center_iff.mp π.property)
    (Subring.mem_center_iff.mp t.property)
  have e : (⟨r,rc⟩ : Subring.center (Polynomial D)) + π * ⟨q,qc⟩ = t := by
    apply Subtype.ext
    rw [Subring.coe_add,Subring.coe_mul]
    exact eq
  have rm : (⟨r,rc⟩ : Subring.center (Polynomial D)) ∈ m := by
    rw [eq_sub_iff_add_eq.mpr e]
    exact m.sub_mem ht (m.mul_mem_right _ hm)
  by_cases r0 : r = 0
  · refine ⟨⟨q,qc⟩,Subtype.ext ?_⟩
    have h : π.val * q = t.val := by rw [← eq,r0,zero_add]
    rw [Subring.coe_mul]
    exact h.symm
  exfalso
  obtain ⟨s,sc,sm,sd⟩ := h3monic rc r0
  refine Nat.find_min ne (m := r.natDegree) ?_ ⟨⟨s,sc⟩ * ⟨r,rc⟩,?_,m.mul_mem_left _ rm,?_⟩
  rotate_left
  · rw [Subring.coe_mul]; exact sm
  · rw [Subring.coe_mul]; exact sd
  rw [← dπ]
  exact natDegree_lt_natDegree r0 dr

private lemma h3fac (D : Type) [DivisionRing D] (m : Ideal (Subring.center (Polynomial D)))
    [pm : m.IsPrime] {π : Subring.center (Polynomial D)} (mo : π.val.Monic) (hm : π ∈ m)
    (gen : ∀ t ∈ m, ∃ q, t = π * q) (n : ℕ) : ∀ g : Subring.center (Polynomial D), g ≠ 0 →
      g.val.natDegree = n → ∃ (e : ℕ) (h : Subring.center (Polynomial D)), g = π^e * h ∧ h ∉ m := by
  have pos : 0 < π.val.natDegree := by
    by_contra h
    have := (Polynomial.Monic.natDegree_eq_zero mo).mp (by omega)
    exact pm.ne_top ((Ideal.eq_top_iff_one _).mpr ((show π = 1 from Subtype.ext this) ▸ hm))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g g0 hn
    by_cases h : g ∈ m
    · obtain ⟨q,rfl⟩ := gen g h
      have q0 : q ≠ 0 := by rintro rfl; exact g0 (mul_zero _)
      have qv : q.val ≠ 0 := fun h => q0 (Subtype.ext h)
      have d : (π * q).val.natDegree = π.val.natDegree + q.val.natDegree :=
        natDegree_mul mo.ne_zero qv
      obtain ⟨e,g',hq,hh⟩ := ih q.val.natDegree (by omega) q q0 rfl
      exact ⟨e+1,g',by rw [hq,pow_succ',mul_assoc],hh⟩
    · exact ⟨0,g,by rw [pow_zero,one_mul],h⟩

end H3Prime

section H3Quotient

theorem h3mod (D : Type) [DivisionRing D] [Infinite D] [Finite (Subring.center D)]
    {π : Polynomial D} (mo : π.Monic) (pc : ∀ y, Commute π y)
    (one : ∀ q, 1 ≠ π * q)
    (ord : ∀ t : Polynomial D, (∀ y, Commute t y) → (¬ ∃ q, t = π * q) →
      ∃ n : ℕ, 1 ≤ n ∧ ∃ q, t^n - 1 = π * q) :
    ∃ (r : ℕ) (_ : 0 < r) (D' : Type) (_ : DivisionRing D') (_ : Infinite D')
      (_ : Finite (Subring.center D')) (ρ : Polynomial D →+* Matrix (Fin r) (Fin r) D'),
      h3Red r ρ π := by
  classical
  let I : Ideal (Polynomial D) := Ideal.span {π}
  have memI (x) : x ∈ I ↔ ∃ q, x = π * q := by
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨q,rfl⟩; exact ⟨q,(pc q).eq.symm⟩
    · rintro ⟨q,rfl⟩; exact ⟨q,(pc q).eq.symm⟩
  haveI two : I.IsTwoSided := ⟨by
    intro x b hx
    obtain ⟨q,rfl⟩ := (memI _).mp hx
    exact (memI _).mpr ⟨q*b,mul_assoc _ _ _⟩⟩
  let κ := Ideal.Quotient.mk I
  have κ0 (x) : κ x = 0 ↔ ∃ q, x = π * q := Ideal.Quotient.eq_zero_iff_mem.trans (memI x)
  have κs : Function.Surjective κ := Ideal.Quotient.mk_surjective
  have p1 : π ≠ 1 := fun h => one 1 (by rw [h,mul_one])
  haveI nt : Nontrivial (Polynomial D ⧸ I) := ⟨⟨1,0,fun h => by
    obtain ⟨q,e⟩ := (κ0 1).mp (by rw [map_one]; exact h)
    exact one q e⟩⟩
  haveI sim : IsSimpleRing (Polynomial D ⧸ I) := by
    refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨nt,fun J hJ => ?_⟩
    by_cases h : ∀ t ∈ J.comap κ, (∀ y, Commute t y) → t ∈ I
    · left
      have rt : ∀ t ∈ J.comap κ, ∀ y : Polynomial D, t*y ∈ J.comap κ := fun t ht y => by
        change κ (t*y) ∈ J
        rw [map_mul]
        exact J.mul_mem_right _ ht
      have := towerCenter D 1 (J.comap κ) I rt h
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      obtain ⟨y,rfl⟩ := κs x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (this hx)
    · right
      push Not at h
      obtain ⟨t,tj,tc,ti⟩ := h
      obtain ⟨n,hn,q,e⟩ := ord t tc (fun h => ti ((memI t).mpr h))
      have k : κ t ^ n = 1 := by
        have := (κ0 (t^n-1)).mpr ⟨q,e⟩
        rwa [map_sub,map_pow,map_one,sub_eq_zero] at this
      rw [Ideal.eq_top_iff_one]
      cases n with
      | zero => omega
      | succ n =>
        rw [← k,pow_succ]
        exact J.mul_mem_left _ tj
  have act (d : D) (x : Polynomial D) : d • κ x = κ (C d * x) := by
    rw [← smul_eq_C_mul]
    rfl
  haveI : IsScalarTower D (Polynomial D ⧸ I) (Polynomial D ⧸ I) := ⟨fun d x y => by
    obtain ⟨x,rfl⟩ := κs x
    obtain ⟨y,rfl⟩ := κs y
    rw [act,smul_eq_mul,smul_eq_mul,← map_mul,← map_mul,act,mul_assoc]⟩
  have rep (x : Polynomial D) : κ (x %ₘ π) = κ x := by
    conv_rhs => rw [← modByMonic_add_div x π]
    rw [map_add,(κ0 (π * _)).mpr ⟨_,rfl⟩,add_zero]
  have small (x : Polynomial D) (h : x.degree < π.degree) (e : κ x = 0) : x = 0 := by
    obtain ⟨q,hq⟩ := (κ0 x).mp e
    exact (h3unique (p := x) (r := x) (q := 0) (p' := 0) (q' := q) mo (by rw [mul_zero,add_zero]) h
      (by rw [zero_add,hq]) (by rw [degree_zero]; exact bot_le.trans_lt h)).1
  haveI : Module.Finite D (Polynomial D ⧸ I) := by
    refine Module.Finite.of_surjective
      (Fintype.linearCombination D (fun i : Fin π.natDegree => κ (X^i.val))) fun x => ?_
    obtain ⟨y,rfl⟩ := κs x
    refine ⟨fun i => (y %ₘ π).coeff i.val,?_⟩
    rw [← rep y,Fintype.linearCombination_apply]
    conv_rhs => rw [(y %ₘ π).as_sum_range_C_mul_X_pow' (natDegree_modByMonic_lt y mo p1)]
    rw [map_sum,Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => act _ _
  haveI : IsArtinianRing (Polynomial D ⧸ I) := isArtinian_of_tower D inferInstance
  obtain ⟨r,hr,D',dD,⟨e⟩⟩ := IsSimpleRing.exists_ringEquiv_matrix_divisionRing (Polynomial D ⧸ I)
  let ρ : Polynomial D →+* Matrix (Fin r) (Fin r) D' := e.toRingHom.comp κ
  have ρ0 (x) : ρ x = 0 ↔ κ x = 0 := map_eq_zero_iff e e.injective
  have ρs : Function.Surjective ρ := e.surjective.comp κs
  have cen (w : D') (hw : ∀ y, Commute w y) : ∃ z : Polynomial D, (∀ y, Commute z y) ∧
      ρ z = Matrix.scalar (Fin r) w ∧ z.natDegree < π.natDegree := by
    obtain ⟨x,hx⟩ := ρs (Matrix.scalar (Fin r) w)
    have hz : ρ (x %ₘ π) = Matrix.scalar (Fin r) w := by
      rw [← hx]
      exact congrArg e (rep x)
    have dz := degree_modByMonic_lt x mo
    refine ⟨x %ₘ π,?_,hz,natDegree_modByMonic_lt x mo p1⟩
    have := h3ofConst (w := x %ₘ π) fun d => by
      rw [← sub_eq_zero]
      apply small
      · refine lt_of_le_of_lt ((degree_sub_le _ _).trans (max_le ?_ ?_)) dz
        · refine (degree_mul_le _ _).trans ((add_le_add_left degree_C_le _).trans ?_)
          rw [zero_add]
        · refine (degree_mul_le _ _).trans ((add_le_add_right degree_C_le _).trans ?_)
          rw [add_zero]
      · rw [← ρ0,map_sub,map_mul,map_mul,hz,sub_eq_zero]
        exact (Matrix.scalar_commute w hw _).eq.symm
    exact fun y => (Subring.mem_center_iff.mp this y).symm
  haveI : Nonempty (Fin r) := ⟨⟨0,Nat.pos_of_ne_zero hr.out⟩⟩
  refine ⟨r,Nat.pos_of_ne_zero hr.out,D',dD,?_,?_,ρ,ρs,fun s => (ρ0 s).trans (κ0 s),fun w hw => ?_⟩
  · by_contra h
    haveI : Finite D' := not_infinite_iff_finite.mp h
    haveI : Finite (Matrix (Fin r) (Fin r) D') := inferInstanceAs (Finite (Fin r → Fin r → D'))
    exact not_finite_iff_infinite.mpr ‹Infinite D› (Finite.of_injective _ (ρ.comp C).injective)
  · choose z zc zs zd using fun w : Subring.center D' => cen w.val
      (fun y => (Subring.mem_center_iff.mp w.property y).symm)
    refine Finite.of_injective (β := Fin π.natDegree → Subring.center D) (fun w i =>
      ⟨(z w).coeff i.val,Subring.mem_center_iff.mpr fun y => (h3coeffCentral (zc w) i.val y).eq.symm⟩) ?_
    intro v w h
    have : z v = z w := by
      ext i
      by_cases l : i < π.natDegree
      · exact congrArg Subtype.val (congrFun h ⟨i,l⟩)
      · rw [coeff_eq_zero_of_natDegree_lt ((zd v).trans_le (by omega)),
          coeff_eq_zero_of_natDegree_lt ((zd w).trans_le (by omega))]
    apply Subtype.ext
    apply (Matrix.scalar_inj (n := Fin r)).mp
    rw [← zs,← zs,this]
  · obtain ⟨z,a,b,_⟩ := cen w hw
    exact ⟨z,a,b⟩

end H3Quotient

section H3Residue

theorem h3Residue (D : Type) [DivisionRing D] [Infinite D] [Finite (Subring.center D)] (k : ℕ)
    (ih : ∀ (D' : Type) [DivisionRing D'] [Infinite D'] [Finite (Subring.center D')],
      Loc (CentralPolynomial D' k))
    (M : Ideal (Subring.center (CentralPolynomial (Polynomial D) k))) [mm : M.IsMaximal] :
    ∃ π : Polynomial D, (∀ y, Commute π y) ∧ (∀ h, π * h ≠ 1) ∧
      (∀ g : Polynomial D, g ≠ 0 → (∀ y, Commute g y) → ∃ (e : ℕ) (g' : Polynomial D), g = π^e * g' ∧
        baseC D k g' ∈ outside (CentralPolynomial (Polynomial D) k) M) ∧
      (∀ j : ℕ, 2 ≤ j → ∀ (a : Polynomial (CentralPolynomial (Polynomial D) k))
        (c : Fin j → Polynomial (CentralPolynomial (Polynomial D) k)),
        (∃ u ∈ outside (CentralPolynomial (Polynomial D) k) M,
          ∃ (l : Polynomial (CentralPolynomial (Polynomial D) k))
            (b : Fin j → Polynomial (CentralPolynomial (Polynomial D) k)),
            l * a + ∑ i, b i * c i = u) →
        ∃ x : Fin j → Polynomial (CentralPolynomial (Polynomial D) k),
          ∃ u ∈ outside (CentralPolynomial (Polynomial D) k) M,
          ∃ (r : Polynomial (CentralPolynomial (Polynomial D) k))
            (b : Fin j → Polynomial (CentralPolynomial (Polynomial D) k)),
          ∑ i, b i * (c i + x i * a) + baseC D k π * r = u) := by
  let κ : Subring.center (Polynomial D) →+* Subring.center (CentralPolynomial (Polynomial D) k) :=
    ((towerConst (Polynomial D) k).comp (Subring.center (Polynomial D)).subtype).codRestrict _
      (fun z => h3constCentral k z.property)
  let m := M.comap κ
  haveI pm : m.IsPrime := Ideal.comap_isPrime κ M
  have ord (t) (ht : t ∉ m) : ∃ n : ℕ, 1 ≤ n ∧ t^n - 1 ∈ m := by
    obtain ⟨n,hn,e⟩ := h3order D k M (κ t) ht
    refine ⟨n,hn,?_⟩
    change κ (t^n - 1) ∈ M
    rwa [map_sub,map_pow,map_one]
  obtain ⟨π,mo,hm,gen⟩ := h3gen D m ord
  have pc (y) : Commute π.val y := (Subring.mem_center_iff.mp π.property y).symm
  -- a central multiple of `π` lies in `m`
  have multi (t : Subring.center (Polynomial D)) (h : ∃ q, t.val = π.val * q) : t ∈ m := by
    obtain ⟨q,hq⟩ := h
    have cq (y : Polynomial D) : y * q = q * y := by
      apply mul_left_cancel₀ mo.ne_zero
      rw [← mul_assoc,(pc y).eq,mul_assoc,← hq,Subring.mem_center_iff.mp t.property y,hq,mul_assoc]
    have : t = π * ⟨q,Subring.mem_center_iff.mpr cq⟩ := Subtype.ext hq
    rw [this]
    exact m.mul_mem_right _ hm
  have one (q) : 1 ≠ π.val * q := fun h =>
    pm.ne_top ((Ideal.eq_top_iff_one _).mpr (multi 1 ⟨q,h⟩))
  refine ⟨π.val,pc,fun h e => one h e.symm,?_,?_⟩
  · intro g g0 gc
    obtain ⟨e,h,q,hh⟩ := h3fac D m mo hm gen _ ⟨g,Subring.mem_center_iff.mpr fun y => (gc y).eq.symm⟩
      (fun h => g0 (congrArg Subtype.val h)) rfl
    exact ⟨e,h.val,congrArg Subtype.val q,κ h,hh,rfl⟩
  · intro j hj a c H
    obtain ⟨r,hr,D',dD,iD,fD,ρ,red⟩ := h3mod D mo pc one (fun t tc ht => by
      obtain ⟨n,hn,e⟩ := ord ⟨t,Subring.mem_center_iff.mpr fun y => (tc y).eq.symm⟩ (fun h => by
        obtain ⟨q,hq⟩ := gen _ h
        exact ht ⟨q.val,congrArg Subtype.val hq⟩)
      obtain ⟨q,hq⟩ := gen _ e
      exact ⟨n,hn,q.val,congrArg Subtype.val hq⟩)
    obtain ⟨σ,hσ⟩ := h3tower red k
    haveI := h3noZero (Polynomial D) k
    exact h3transfer hr (fun y => (Subring.mem_center_iff.mp (κ π).property y).symm)
      (fun h => mo.ne_zero (h3constInj k (h.trans (map_zero _).symm))) hσ M hm (ih D') hj a c H

end H3Residue

section H3Shift

private lemma h3cenMap {A B : Type} [Ring A] [Ring B] (e : A ≃+* B) {z : A}
    (h : z ∈ Subring.center A) : e z ∈ Subring.center B := by
  rw [Subring.mem_center_iff] at h ⊢
  intro g
  obtain ⟨y,rfl⟩ := e.surjective g
  rw [← map_mul,h,map_mul]

/-- `Loc` only depends on the ring up to isomorphism. -/
theorem h3locIso {A B : Type} [Ring A] [Ring B] (e : A ≃+* B) (h : Loc A) : Loc B := by
  intro M mm j hj a c H
  let κ : Subring.center A →+* Subring.center B :=
    (e.toRingHom.comp (Subring.center A).subtype).codRestrict (Subring.center B)
      (fun z => h3cenMap e z.property)
  have κv (z) : (κ z).val = e z.val := rfl
  have κs : Function.Surjective κ := fun w =>
    ⟨⟨e.symm w.val,h3cenMap e.symm w.property⟩,Subtype.ext (e.apply_symm_apply _)⟩
  haveI : (M.comap κ).IsMaximal := Ideal.comap_isMaximal_of_surjective κ κs
  let E : Polynomial A ≃+* Polynomial B := Polynomial.mapEquiv e
  have EC (z : A) : E (C z) = C (e z) := by simp [E]
  obtain ⟨u,⟨w,hw,rfl⟩,l,b,eq⟩ := H
  obtain ⟨z,rfl⟩ := κs w
  obtain ⟨x,_,⟨v,hv,rfl⟩,d,q⟩ := h (M.comap κ) j hj (E.symm a) (fun i => E.symm (c i))
    ⟨C z.val,⟨z,hw,rfl⟩,E.symm l,fun i => E.symm (b i),by
      apply E.injective
      simp only [map_add,map_sum,map_mul,E.apply_symm_apply,EC]
      exact eq⟩
  refine ⟨fun i => E (x i),C (e v.val),⟨κ v,hv,rfl⟩,fun i => E (d i),?_⟩
  have := congrArg E q
  simp only [map_add,map_sum,map_mul,E.apply_symm_apply] at this
  rw [this]
  exact EC _

private noncomputable def h3shiftIso (D : Type) [Ring D] :
    (k : ℕ) → CentralPolynomial (Polynomial D) k ≃+* CentralPolynomial D (k+1)
  | 0 => RingEquiv.refl (Polynomial D)
  | k+1 => Polynomial.mapEquiv (h3shiftIso D k)

theorem h3Shift (D : Type) [Ring D] (k : ℕ) (h : Loc (CentralPolynomial (Polynomial D) k)) :
    Loc (CentralPolynomial D (k+1)) :=
  h3locIso (h3shiftIso D k) h

theorem h3Base (D : Type) [DivisionRing D] : Loc (CentralPolynomial D 0) := by
  change Loc D
  intro M mm j hj a c H
  have m0 (z : Subring.center D) : z ∉ M ↔ z.val ≠ 0 := by
    constructor
    · intro h e
      exact h (by rw [show z = 0 from Subtype.ext e]; exact M.zero_mem)
    · intro h e
      have hi : z.val⁻¹ ∈ Subring.center D := by
        rw [Subring.mem_center_iff]
        intro g
        have cz : Commute g z.val := Subring.mem_center_iff.mp z.property g
        exact cz.inv_right₀.eq
      apply mm.ne_top
      rw [Ideal.eq_top_iff_one]
      have := M.mul_mem_left ⟨z.val⁻¹,hi⟩ e
      rwa [show (⟨z.val⁻¹,hi⟩ : Subring.center D) * z = 1 from Subtype.ext (inv_mul_cancel₀ h)] at this
  obtain ⟨u,⟨z,hz,rfl⟩,l,b,eq⟩ := H
  replace hz := (m0 z).mp hz
  replace eq : l * a + ∑ i, b i * c i = C z.val := eq
  have sr : Shortens (Polynomial D) (Fin 1) (Fin j) := by
    letI := towerNoetherian D 1
    exact shorten (R := CentralPolynomial D 1) (towerCenter D 1) (levelGrow (towerLevel D 1) hj)
  obtain ⟨x,y,e⟩ := sr (Matrix.of fun _ _ => a) (Matrix.of fun i _ => c i)
    ⟨Matrix.of fun _ _ => C z.val⁻¹ * l,Matrix.of fun _ i => C z.val⁻¹ * b i,by
      ext i k
      rw [Subsingleton.elim i 0,Subsingleton.elim k 0]
      have : C z.val⁻¹ * (l * a + ∑ i, b i * c i) = 1 := by
        rw [eq,← C_mul,inv_mul_cancel₀ hz,C_1]
      simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.of_apply,Finset.univ_unique,
        Finset.sum_singleton,Matrix.one_apply_eq]
      rw [← this,mul_add,Finset.mul_sum]
      simp only [mul_assoc]⟩
  refine ⟨fun i => x i 0,1,⟨1,(m0 1).mpr one_ne_zero,by simp⟩,fun i => y 0 i,?_⟩
  have := congrFun (congrFun e 0) 0
  simpa [Matrix.mul_apply] using this

end H3Shift

section H1Patch
variable {Z R S : Type} [CommRing Z] [Ring R] [Ring S] [Algebra Z R] [Algebra Z S]
  {U : Submonoid Z} {f : R →+* S}

private lemma h1Scale (ctx : PatchData U f) {d : Z} {x : Polynomial S} {y : Polynomial R}
    (e : x * cz S d = Polynomial.mapRingHom f y) (d' : Z) :
    x * cz S (d * d') = Polynomial.mapRingHom f (y * cz R d') := by
  rw [map_mul (cz S),← mul_assoc,e,map_mul,mapCZ f d' ctx.compat]

private lemma h1DenAll (ctx : PatchData U f) {ι : Type} [Fintype ι] (x : ι → Polynomial S) :
    ∃ d ∈ U, ∃ y : ι → Polynomial R, ∀ i, x i * cz S d = Polynomial.mapRingHom f (y i) := by
  classical
  suffices h : ∀ s : Finset ι, ∃ d ∈ U, ∃ y : ι → Polynomial R, ∀ i ∈ s,
      x i * cz S d = Polynomial.mapRingHom f (y i) by
    obtain ⟨d,hd,y,h⟩ := h Finset.univ
    exact ⟨d,hd,y,fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,U.one_mem,fun _ => 0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d,hd,y,h⟩ := ih
    obtain ⟨d2,hd2,y2,e2⟩ := polyDen f U ctx.clear ctx.compat (x i)
    refine ⟨d*d2,U.mul_mem hd hd2,fun k => if k = i then y2 * cz R d else y k * cz R d2,?_⟩
    intro k hk
    by_cases ki : k = i
    · subst ki
      dsimp only
      rw [if_pos rfl,mul_comm d d2]
      exact h1Scale ctx e2 d
    · dsimp only
      rw [if_neg ki]
      exact h1Scale ctx (h k ((Finset.mem_insert.mp hk).resolve_left ki)) d2

private lemma h1LocShort (ctx : PatchData U f) (j : ℕ)
    (V : Submonoid (Polynomial R)) (hV : ∀ d ∈ U, cz R d ∈ V) (hVc : ∀ v ∈ V, ∃ d ∈ U, v = cz R d)
    (sh : ShortU (Polynomial R) V j) : Shortens (Polynomial S) (Fin 1) (Fin j) := by
  rintro a c ⟨l,z,v⟩
  have e := congrArg (fun M : Matrix (Fin 1) (Fin 1) (Polynomial S) => M 0 0) v
  simp [Matrix.mul_apply] at e
  obtain ⟨d1,hd1,A0,eA⟩ := polyDen f U ctx.clear ctx.compat (a 0 0)
  obtain ⟨d2,hd2,P1,eP⟩ := h1DenAll ctx (fun i => c i 0)
  obtain ⟨e1,he1,L0,eL⟩ := polyDen f U ctx.clear ctx.compat (l 0 0)
  obtain ⟨e2,he2,B1,eB⟩ := h1DenAll ctx (fun i => z 0 i)
  have hA : a 0 0 * cz S (d1 * d2) = Polynomial.mapRingHom f (A0 * cz R d2) := h1Scale ctx eA d2
  have hP (i : Fin j) : c i 0 * cz S (d1 * d2) = Polynomial.mapRingHom f (P1 i * cz R d1) := by
    rw [mul_comm d1 d2]
    exact h1Scale ctx (eP i) d1
  have hL : l 0 0 * cz S (e1 * e2) = Polynomial.mapRingHom f (L0 * cz R e2) := h1Scale ctx eL e2
  have hB (i : Fin j) : z 0 i * cz S (e1 * e2) = Polynomial.mapRingHom f (B1 i * cz R e1) := by
    rw [mul_comm e1 e2]
    exact h1Scale ctx (eB i) e1
  have inj : Function.Injective (Polynomial.mapRingHom f) := Polynomial.map_injective f ctx.mono
  have t : l 0 0 * cz S (e1 * e2) * (a 0 0 * cz S (d1 * d2)) +
      ∑ i, z 0 i * cz S (e1 * e2) * (c i 0 * cz S (d1 * d2)) = cz S (e1 * e2 * (d1 * d2)) := by
    rw [map_mul (cz S) (e1 * e2) (d1 * d2),← one_mul (cz S (e1 * e2) * cz S (d1 * d2)),← e,add_mul,
      Finset.sum_mul]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · rw [mul_assoc (l 0 0),← mul_assoc (cz S (e1 * e2)) (a 0 0),czCentral (e1 * e2) (a 0 0)]
      simp only [mul_assoc]
    · rw [mul_assoc (z 0 i),← mul_assoc (cz S (e1 * e2)) (c i 0),czCentral (e1 * e2) (c i 0)]
      simp only [mul_assoc]
  have eq0 : (L0 * cz R e2) * (A0 * cz R d2) + ∑ i, (B1 i * cz R e1) * (P1 i * cz R d1) =
      cz R (e1 * e2 * (d1 * d2)) := by
    apply inj
    rw [map_add,map_sum,map_mul,mapCZ f _ ctx.compat,← t,← hL,← hA]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => by rw [map_mul,← hB i,← hP i])
  obtain ⟨x0,u,hu,b0,hb⟩ := sh (A0 * cz R d2) (fun i => P1 i * cz R d1)
    ⟨_,hV _ (U.mul_mem (U.mul_mem he1 he2) (U.mul_mem hd1 hd2)),_,_,eq0⟩
  obtain ⟨t,ht,rfl⟩ := hVc u hu
  have unit : IsUnit (cz S t) := (ctx.units t ht).map C
  let w : Polynomial S := ↑(unit.unit⁻¹)
  have hw : w * cz S t = 1 := unit.unit.inv_mul
  have img := congrArg (Polynomial.mapRingHom f) hb
  rw [map_sum,mapCZ f t ctx.compat] at img
  beta_reduce at img
  have term (i : Fin j) : Polynomial.mapRingHom f (b0 i * (P1 i * cz R d1 + x0 i * (A0 * cz R d2))) =
      Polynomial.mapRingHom f (b0 i) * cz S (d1 * d2) *
        (c i 0 + Polynomial.mapRingHom f (x0 i) * a 0 0) := by
    rw [map_mul,map_add,map_mul (Polynomial.mapRingHom f) (x0 i),← hP i,← hA,
      mul_assoc (Polynomial.mapRingHom f (b0 i)),czCentral,add_mul,
      mul_assoc (Polynomial.mapRingHom f (x0 i))]
  have key : ∑ i, (w * Polynomial.mapRingHom f (b0 i) * cz S (d1 * d2)) *
      (c i 0 + Polynomial.mapRingHom f (x0 i) * a 0 0) = 1 := by
    rw [← hw,← img,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [term i]
    simp only [mul_assoc]
  refine ⟨Matrix.of fun i _ => Polynomial.mapRingHom f (x0 i),
    Matrix.of fun _ i => w * Polynomial.mapRingHom f (b0 i) * cz S (d1 * d2),?_⟩
  apply Matrix.ext
  intro i k
  fin_cases i
  fin_cases k
  simpa [Matrix.mul_apply] using key

end H1Patch

section H1PatchMain
open scoped TensorProduct

private lemma h1BasedE (D : Type) [DivisionRing D] (k m : ℕ) (hm : 3 ≤ m)
    (loc : Loc (CentralPolynomial D k))
    (N : Matrix (Fin m) (Fin m) (Polynomial (CentralPolynomial D k))) (v : IsUnit N)
    (b : Based N) : E N := by
  letI := towerNoZero D k
  apply patchAll (Subring.center (CentralPolynomial D k)) N (basedEq.mp b)
  intro M maximal
  letI : M.IsPrime := maximal.isPrime
  have ctx := tensorData (R := CentralPolynomial D k) M (fun x y h => Subtype.ext h)
  apply patchOutside ctx (by simpa using hm)
  refine rangeDrop (m := 3) ?_ (by norm_num) (by simpa using hm) _
    (seMap _ (basedStable D k _ (Fin m) N rfl v b))
  intro j hj
  exact h1LocShort ctx j (outside (CentralPolynomial D k) M)
    (fun d hd => Submonoid.mem_map.mpr ⟨d,hd,rfl⟩)
    (fun w hw => by obtain ⟨d,hd,rfl⟩ := Submonoid.mem_map.mp hw; exact ⟨d,hd,rfl⟩)
    (loc M j (by omega))

end H1PatchMain

theorem h1Patch (loc : ∀ (k : ℕ) (D : Type) [DivisionRing D] [Infinite D]
    [Finite (Subring.center D)], Loc (CentralPolynomial D k)) :
    type_of% @OMA.S_mo_258124.main := by
  apply finiteCenterReduction.mpr
  intro D _ fg sm dim n m hn hm hi X
  haveI := sm
  haveI : Infinite D := by
    by_contra h
    haveI := not_infinite_iff_finite.mp h
    exact dim inferInstance
  have gen : ∀ k : ℕ, GoodRank D k m := by
    intro k
    induction k with
    | zero => exact divisionGE D m
    | succ k ih =>
      intro A u
      change Matrix (Fin m) (Fin m) (Polynomial (CentralPolynomial D k)) at A
      exact liftGE A u (ih _ (u.map constantCoeff.mapMatrix))
        (fun N v b => h1BasedE D k m hm (loc k D) N v b)
  exact rankResult D n m (gen n) X

section FinalStep

private lemma outsideCentral (A : Type) [Ring A] (M : Ideal (Subring.center A)) [M.IsPrime]
    (u : Polynomial A) (h : u ∈ outside A M) (y : Polynomial A) : Commute u y := by
  obtain ⟨z,_,rfl⟩ := h
  show C z.val * y = y * C z.val
  ext n
  rw [coeff_C_mul,coeff_mul_C]
  exact (Subring.mem_center_iff.mp z.property _).symm

private lemma outsideNZ (A : Type) [Ring A] (M : Ideal (Subring.center A)) [M.IsPrime] :
    (0 : Polynomial A) ∉ outside A M := by
  rintro ⟨z,hz,e⟩
  have e' : C z.val = (0 : Polynomial A) := e
  have : z = 0 := Subtype.ext (C_eq_zero.mp e')
  exact hz (this ▸ M.zero_mem)

private lemma locStep (D : Type) [DivisionRing D] [Infinite D] [Finite (Subring.center D)] (k : ℕ)
    (ih : ∀ (D' : Type) [DivisionRing D'] [Infinite D'] [Finite (Subring.center D')],
      Loc (CentralPolynomial D' k)) : Loc (CentralPolynomial (Polynomial D) k) := by
  intro M mm j hj a c hu
  obtain ⟨π,πc,πu,fac,res⟩ := h3Residue D k ih M
  have cen := outsideCentral (CentralPolynomial (Polynomial D) k) M
  have U0 := outsideNZ (CentralPolynomial (Polynomial D) k) M
  obtain ⟨x0,u0,hu0,r,b0,e0⟩ := res j hj a c hu
  obtain ⟨u,hU,l,b,e⟩ := hu
  by_cases pz : π = 0
  · refine ⟨x0,u0,hu0,b0,?_⟩
    rw [pz,map_zero,zero_mul,add_zero] at e0
    exact e0
  have πC : ∀ y, Commute (baseC D k π) y := by
    intro y
    have t := h3constCentral (S := Polynomial D) k (Subring.mem_center_iff.mpr fun g => (πc g).eq.symm)
    show C (towerConst (Polynomial D) k π) * y = y * C (towerConst (Polynomial D) k π)
    ext n
    rw [coeff_C_mul,coeff_mul_C]
    exact (Subring.mem_center_iff.mp t _).symm
  set w := baseC D k π with hw
  let p : Fin j → Polynomial (CentralPolynomial (Polynomial D) k) := fun i => c i + x0 i * a
  have e1 : (l - ∑ i, b i * x0 i) * a + ∑ i, b i * p i = u := by
    rw [← e]
    simp only [p,mul_add,Finset.sum_add_distrib,sub_mul,Finset.sum_mul,mul_assoc]
    abel
  have e2 : (l - ∑ i, b i * x0 i) * (w * a) + ∑ i, (w * b i) * p i = w * u := by
    rw [← e1,mul_add,Finset.mul_sum,← mul_assoc,← (πC _).eq]
    simp only [mul_assoc]
  obtain ⟨s,f,fn,N,q,hq⟩ := h1Step D k j hj (w*a) _ p _ (w*u)
    (fun y => (πC y).mul_left (cen u hU y)) e2
  let p' : Fin j → Polynomial (CentralPolynomial (Polynomial D) k) :=
    fun i => p i + baseC D k (s i) * (w * a)
  obtain ⟨x,v,hv,d,hd⟩ := h2Tower D k (outside (CentralPolynomial (Polynomial D) k) M) cen U0 π πc πu fac hj a p'
    ⟨u,hU,l - ∑ i, b i * x0 i - ∑ i, b i * (baseC D k (s i) * w),b,by
      rw [← e1]
      simp only [p',mul_add,Finset.sum_add_distrib,sub_mul,Finset.sum_mul,mul_assoc]
      abel⟩
    ⟨u^N,Submonoid.pow_mem _ hU N,f*π^N,mul_ne_zero fn (pow_ne_zero N pz),q,by
      change ∑ i, q i * (p i + baseC D k (s i) * (w * a)) = _
      rw [hq,(πC u).mul_pow,map_mul,map_pow,← hw,← mul_assoc]
      exact ((cen _ (Submonoid.pow_mem _ hU N)) _).eq.symm⟩
    ⟨u0,hu0,r - ∑ i, b0 i * (baseC D k (s i) * a),b0,by
      rw [← hw,← e0]
      have t : ∀ i, b0 i * (baseC D k (s i) * (w * a)) = w * (b0 i * (baseC D k (s i) * a)) := by
        intro i
        rw [← mul_assoc (baseC D k (s i)),← (πC (baseC D k (s i))).eq,mul_assoc,← mul_assoc (b0 i),
          ← (πC (b0 i)).eq,mul_assoc]
      simp only [p',mul_add,Finset.sum_add_distrib,mul_sub,Finset.mul_sum,t,p]
      abel⟩
  refine ⟨fun i => x0 i + baseC D k (s i) * w + x i,v,hv,d,?_⟩
  rw [← hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [p',p,add_mul,mul_assoc,add_assoc]

theorem finalLoc (k : ℕ) : ∀ (D : Type) [DivisionRing D] [Infinite D] [Finite (Subring.center D)],
    Loc (CentralPolynomial D k) := by
  induction k with
  | zero => exact fun D _ _ _ => h3Base D
  | succ k ih => exact fun D _ _ _ => h3Shift D k (locStep D k ih)

end FinalStep
end Generation

theorem OMA.solution : type_of% @OMA.S_mo_258124.main :=
  Generation.h1Patch Generation.finalLoc
