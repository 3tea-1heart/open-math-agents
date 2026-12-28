import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R3.H4.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R3.H4
-- Credit: @William7743

/-!
# Ordered incidences and two marked slots

A conditional reduction. H1, H2 and H3 remain to be established.
The original statement is by @Hennyrick. The preceding reductions are
by @zxcipo753, @Falcury and @William7743. For the calculation of the
boundary of a pushforward see also the W863 material of @tharunekam
used in the proof of R3.H2.R1.H3.R2.H2.R1.H2.

H1 is ordinary finite rank. H2 is rational transfer for the projection
of an ordered incidence onto its base, including over singular closed
subsets. The ordered fibres are single permutation orbits with arbitrary
stabilizers. One expects H2 by averaging over permutations in a small
chain model of the compact neighbourhood retracts.

H3 is the geometric part. It asks for scalar moments of two marked slots
on actual cycles of compact incidences over simply connected varieties.
For an input of Hodge type the projection must have a representative of
Hodge type. No map back from a base is specified. The condition on small
sets concerns point images of the ordered tuples. The cycle and even
the incidence can change with both the input and the integer parameter.

The intended example in dimension at least two is the sum fibre over the
Albanese in the parent reduction. Take t+2 slots. Pull back the ordered
tuples along sections of the cover of the resolved unordered fibre.
Averaging should lift a class on a section. Cutting with G+sH and
interpolating in s should recover the pairing with the exponential of
the sum H of the slot polarizations. In the even exterior algebra of
invariant forms, write 1+q for the normalized unmarked integral, with
augmentation ideal J. The two marks on one slot give f(x). Distinct
slots give the product of two single-mark integrals, with scalar parts
l(x) and f(e) and positive parts U(x) and V(f). There are t+1 other
slots for the second mark. The top trace of q^g should be nonzero by
degree-one hard Lefschetz. This motivates H3 and is not used as a proof.

The following argument is formalized here. Restriction of H2 to a small
support and subtraction in the kernel give descent of the ordered trace.
We test attainable rank-one operators by arbitrary annihilators. Taking
g+1 differences in the moment identity at e first kills f(e). Subtract
a multiple of e to kill l(x) as well. Now the cross term lies in J^2,
so g differences force f(x)=0. This also covers g=0. Finally split the
flag of Hodge and smooth cycles and assemble a finite sum by H1. This
gives the identity modulo boundaries, so the parent exponent can be zero.
-/

noncomputable section
namespace Route04.Orbit
open Set Module Submodule Function OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical


section
variable {A : Type} [CommRing A] [Algebra ℚ A]

omit [Algebra ℚ A] in
lemma mark_diff (q u v : A) (t : ℕ) :
    (u*(1+q)^(t+2) + ((t:A)+2)*v*(1+q)^(t+1)) -
      (u*(1+q)^(t+1) + ((t:A)+1)*v*(1+q)^t) =
    (u*q+v)*(1+q)^(t+1) + ((t:A)+1)*(v*q)*(1+q)^t := by
  rw [pow_succ (1+q) (t+1),pow_succ (1+q) t]
  ring

lemma mark_step (f : A →ₗ[ℚ] ℚ) (q u v : A) (N : ℕ)
    (h : ∀ t ≥ N, f (u*(1+q)^(t+1) + ((t:A)+1)*v*(1+q)^t) = 0) :
    ∀ t ≥ N, f ((u*q+v)*(1+q)^(t+1) + ((t:A)+1)*(v*q)*(1+q)^t) = 0 := by
  intro t b
  have z := h (t+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one,add_assoc (t:A),one_add_one_eq_two] at z
  rw [← mark_diff,map_sub,z,h t b,sub_zero]

lemma mark_iter (f : A →ₗ[ℚ] ℚ) (q u v : A) (N : ℕ)
    (h : ∀ t ≥ N, f (u*(1+q)^(t+1) + ((t:A)+1)*v*(1+q)^t) = 0) (g : ℕ) :
    ∀ t ≥ N, f ((u*q^(g+1)+((g:A)+1)*v*q^g)*(1+q)^(t+1) +
      ((t:A)+1)*(v*q^(g+1))*(1+q)^t) = 0 := by
  induction g with
  | zero => simpa using mark_step f q u v N h
  | succ g ih =>
    have z := mark_step f q _ _ N ih
    intro t b
    rw [← z t b]
    congr 1
    rw [Nat.cast_succ,pow_succ q (g+1),pow_succ q g]
    ring

omit [Algebra ℚ A] in
lemma fixed_power (q x : A) (a : x*q=0) (t : ℕ) : x*(1+q)^t=x := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ,← mul_assoc,ih,mul_add,mul_one,a,add_zero]

end

section
variable {A : Type} [CommRing A] [Algebra ℚ A]
lemma upper (f : A →ₗ[ℚ] ℚ) (q u v : A) (g N : ℕ) (w : q^(g+1)=0)
    (h : ∀ t ≥ N, f (u*(1+q)^(t+1) + ((t:A)+1)*v*(1+q)^t) = 0) :
    f (v*q^g)=0 := by
  have a := mark_iter f q u v N h g N le_rfl
  have c : (v*q^g)*q=0 := by rw [mul_assoc,← pow_succ,w,mul_zero]
  rw [w,mul_zero,zero_add,mul_zero,mul_zero,zero_mul,add_zero,
    mul_assoc ((g:A)+1),mul_assoc ((g:A)+1),fixed_power _ _ c] at a
  have z : (↑g+1:A)*(v*q^g) = (g+1) • (v*q^g) := by
    rw [nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [z,map_nsmul,nsmul_eq_mul] at a
  exact (mul_eq_zero.mp a).resolve_left (by positivity)

lemma lower (f : A →ₗ[ℚ] ℚ) (q u v : A) (g N : ℕ) (w : q^(g+1)=0)
    (y : v*q^(g-1)=0)
    (h : ∀ t ≥ N, f (u*(1+q)^(t+1) + ((t:A)+1)*v*(1+q)^t) = 0) :
    f (u*q^g)=0 := by
  have c : (u*q^g)*q=0 := by rw [mul_assoc,← pow_succ,w,mul_zero]
  cases g with
  | zero =>
    simp only [Nat.zero_sub,pow_zero,mul_one] at y
    have a := h N le_rfl
    rw [y,mul_zero,zero_mul,add_zero] at a
    simp only [pow_zero,mul_one] at c ⊢
    rwa [fixed_power _ _ c] at a
  | succ g =>
    rw [Nat.add_sub_cancel] at y
    have e : v*q^(g+1)=0 := by rw [pow_succ,← mul_assoc,y,zero_mul]
    have a := mark_iter f q u v N h g N le_rfl
    rw [e,mul_zero,zero_mul,add_zero,mul_assoc ((g:A)+1),y,mul_zero,add_zero,fixed_power _ _ c] at a
    exact a
end

section
variable {V : Type} [AddCommGroup V] [Module ℚ V] {W Z B : Submodule ℚ V}
  {K : Submodule ℚ (Module.End ℚ V)} {x : V}

lemma pull_id (Z : Submodule ℚ V) :
    ∃ P : Module.End ℚ V, (∀ x, P x ∈ Z) ∧ ∀ x ∈ Z, P x=x := by
  obtain ⟨T,h⟩ := (LinearMap.id (R:=ℚ) (M:=↥Z)).exists_extend
  exact ⟨Z.subtype.comp T,fun x => (T x).property,
    fun x b => congrArg Subtype.val (LinearMap.congr_fun h ⟨x,b⟩)⟩

lemma separate_span (B G : Submodule ℚ V) (x : V)
    (h : ∀ f : Dual ℚ V, B ≤ f.ker → G ≤ f.ker → f x=0) : x ∈ B ⊔ G := by
  by_contra no
  obtain ⟨f,p,q⟩ := Submodule.exists_le_ker_of_notMem no
  exact p (h f (le_sup_left.trans q) (le_sup_right.trans q))

lemma assemble (finite : Module.Finite ℚ ↥(Z.map B.mkQ))
    (D : Module.End ℚ V) (rangeD : ∀ x, D x ∈ Z) (kill : W ≤ D.ker)
    (rank_one : ∀ z ∈ Z, ∀ f : Dual ℚ V, W ≤ f.ker →
      ∃ T ∈ K, ∀ x, f x • z - T x ∈ B) :
    ∃ T ∈ K, ∀ x, D x - T x ∈ B := by
  let G := Z.map B.mkQ
  letI : Module.Finite ℚ ↥G := finite
  let L := (B.mkQ.comp D).codRestrict G fun x => ⟨D x,rangeD x,rfl⟩
  let e := Module.finBasis ℚ ↥G
  let f := fun i => (e.coord i).comp L
  have lift (i) : ∃ z ∈ Z, B.mkQ z = (e i).val := (e i).property
  choose z hz he using lift
  have test (i) : W ≤ (f i).ker := by
    intro x b
    have g : L x=0 := by
      apply Subtype.ext
      change B.mkQ (D x) = 0
      rw [LinearMap.mem_ker.mp (kill b),map_zero]
    change e.coord i (L x)=0
    rw [g,map_zero]
  choose T tk t using fun i => rank_one (z i) (hz i) (f i) (test i)
  refine ⟨∑ i, T i,K.sum_mem fun i _ => tk i,?_⟩
  intro x
  have a := congrArg G.subtype (e.sum_repr (L x))
  rw [map_sum] at a
  apply (Submodule.Quotient.eq B).mp
  change G.subtype (L x) = B.mkQ ((∑ i, T i) x)
  rw [← a,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change f i x • (e i).val = B.mkQ (T i x)
  rw [← he,← map_smul]
  exact (Submodule.Quotient.eq B).mpr (t i x)

lemma flags (finite : Module.Finite ℚ ↥(Z.map B.mkQ)) (w : W ≤ Z)
    (first : ∀ z ∈ W, ∀ f : Dual ℚ V, ∃ T ∈ K, ∀ x, f x • z - T x ∈ B)
    (second : ∀ z ∈ Z, ∀ f : Dual ℚ V, W ≤ f.ker →
      ∃ T ∈ K, ∀ x, f x • z - T x ∈ B) :
    ∃ T ∈ K, ∀ x ∈ Z, x - T x ∈ B := by
  obtain ⟨P,h,p⟩ := pull_id W
  obtain ⟨Q,g,q⟩ := pull_id Z
  have a := Submodule.map_mono (f:=B.mkQ) w
  have b : Module.Finite ℚ ↥(W.map B.mkQ) :=
    Module.Finite.of_injective (Submodule.inclusion a) (Submodule.inclusion_injective a)
  obtain ⟨L,l,d⟩ := assemble b P h (bot_le : (⊥ : Submodule ℚ V) ≤ P.ker)
    (fun z r f _ => first z r f)
  have c : W ≤ (Q-P).ker := by
    intro x t
    rw [LinearMap.mem_ker,LinearMap.sub_apply,q x (w t),p x t,sub_self]
  obtain ⟨M,m,r⟩ := assemble finite (Q-P) (fun x => Z.sub_mem (g x) (w (h x))) c second
  refine ⟨L+M,K.add_mem l m,?_⟩
  intro x t
  have u := B.add_mem (d x) (r x)
  rw [LinearMap.sub_apply,q x t] at u
  rw [LinearMap.add_apply]
  convert u using 1
  abel
end

end Route04.Orbit
end


noncomputable section
namespace Route04.Orbit
open Set Module Submodule Function OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical


section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {j : ℕ}
    {U : Set E} {V : Set F}

lemma moves {f : C(E,F)} (h : MapsTo f U V) {c : Chain j E} (i : ChainIn U c) :
    ChainIn V (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => f.comp s) c) := by
  intro s z
  rw [Finsupp.lmapDomain_apply] at z
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr z))
  exact fun y => h (i x (Finsupp.mem_support_iff.mp hx) y)

lemma move_edge (f : C(E,F)) (c : Chain (j+1) E) :
    boundary j (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (j+1) E => f.comp s) c) =
      Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => f.comp s) (boundary j c) := by
  have a : (boundary j).comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (j+1) E => f.comp s)) =
      (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => f.comp s)).comp (boundary j) := by
    have g (k : ℕ) (s : Simplex k E) (r : ℚ) :
        Finsupp.lmapDomain ℚ ℚ (fun t : Simplex k E => f.comp t) (Finsupp.single s r) =
        Finsupp.single (f.comp s) r := Finsupp.mapDomain_single
    apply Finsupp.lhom_ext
    intro s r
    simp only [LinearMap.comp_apply,g,boundary,Finsupp.linearCombination_single,map_smul,map_sum] <;> rfl
  exact LinearMap.congr_fun a c

lemma move_closed (f : C(E,F)) {c : Chain j E} (z : IsCycle c) :
    IsCycle (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => f.comp s) c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c=0 at z
    change boundary j _=0
    rw [move_edge,z,map_zero]

end

section
variable {E U V : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup U] [Module ℚ U]
  [AddCommGroup V] [Module ℚ V]

lemma trace_descent (Z : Submodule ℚ E) (P : E →ₗ[ℚ] U) (T : E →ₗ[ℚ] V)
    (B : Submodule ℚ U) (C : Submodule ℚ V) (G : Set U)
    (vanish : ∀ x ∈ Z, P x ∈ B → T x ∈ C)
    (lift : ∀ z ∈ G, ∃ x ∈ Z, P x-z ∈ B ∧ T x ∈ C)
    (a : E) (b : a∈Z) (c : P a ∈ B ⊔ span ℚ G) : T a∈C := by
  let Q := (Z ⊓ C.comap T).map P
  have incl : B ⊔ span ℚ G ≤ B ⊔ Q := by
    refine sup_le le_sup_left ?_
    apply span_le.mpr
    intro z i
    obtain ⟨x,m,u,o⟩ := lift z i
    exact Submodule.mem_sup.mpr ⟨z-P x,by simpa using B.neg_mem u,P x,show P x∈Q from ⟨x,⟨m,o⟩,rfl⟩,by abel⟩
  obtain ⟨v,i,_,⟨x,⟨j,h⟩,rfl⟩,g⟩ := Submodule.mem_sup.mp (incl c)
  have t := vanish (a-x) (Z.sub_mem b j) (by rw [map_sub,← g,add_sub_cancel_right];exact i)
  rw [map_sub] at t
  simpa using C.add_mem t (show T x ∈ C from h)

lemma send_one (S : Submodule ℚ U) (C : Submodule ℚ V) {y : U} {v : V}
    (b : y ≠ 0) (g : y ∈ S → v ∈ C) :
    ∃ P : U →ₗ[ℚ] V, (∀ a ∈ S, P a ∈ C) ∧ P y=v := by
  have a : ∃ f : Dual ℚ U, f y≠0 ∧ (∀ u ∈ S, f u=0 ∨ v∈C) := by
    by_cases t : y∈S
    · obtain ⟨f,j,_⟩ := Submodule.exists_le_ker_of_notMem
        (show y ∉ (⊥ : Submodule ℚ U) from b)
      exact ⟨f,j,fun _ _ => Or.inr (g t)⟩
    obtain ⟨f,j,h⟩ := Submodule.exists_le_ker_of_notMem t
    exact ⟨f,j,fun _ z => Or.inl (LinearMap.mem_ker.mp (h z))⟩
  obtain ⟨f,z,h⟩ := a
  refine ⟨f.smulRight ((f y)⁻¹ • v),?_,by rw [LinearMap.smulRight_apply,smul_smul,mul_inv_cancel₀ z,one_smul]⟩
  intro x k
  rw [LinearMap.smulRight_apply]
  rcases h x k with w|w
  · rw [w,zero_smul]; exact C.zero_mem
  exact C.smul_mem _ (C.smul_mem _ w)

lemma dual_reach (K : Submodule ℚ (Module.End ℚ V)) (B : Submodule ℚ V)
    (x : V) (l : Dual ℚ V)
    (h : ∀ f : Dual ℚ V, B ≤ f.ker → (∀ v, l.smulRight v ∈ K → f v=0) → f x=0) :
    ∃ T ∈ K, ∀ y, l y • x - T y ∈ B := by
  let M : V →ₗ[ℚ] Module.End ℚ V :=
    { toFun := fun v => l.smulRight v
      map_add' := by intros;ext; simp [smul_add]
      map_smul' := by
        intro c v
        ext y
        exact smul_comm (l y) c v }
  have u := separate_span B (K.comap M) x (fun f b c =>
    h f b (fun v j => LinearMap.mem_ker.mp (c j)))
  obtain ⟨w,p,v,q,rfl⟩ := Submodule.mem_sup.mp u
  refine ⟨M v,q,?_⟩
  intro y
  change l y • (w+v) - l y • v ∈ B
  rw [smul_add,add_sub_cancel_right]
  exact B.smul_mem _ p

lemma enumerate {ι : Type} (f : ι → V) {x : V} (h : x ∈ span ℚ (Set.range f)) :
    ∃ (r : ℕ) (p : Fin r → ι) (u : Fin r → ℚ), x = ∑ i, u i • f (p i) := by
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  let e := c.support.equivFin.symm
  refine ⟨_,fun i => e i,fun i => c (e i),?_⟩
  change (∑ i ∈ c.support, c i • f i) = _
  rw [← Finset.sum_attach]
  exact (e.sum_comp fun i => c i • f i).symm

end

section
variable {A : Type} [CommRing A] [Algebra ℚ A] {J : Ideal A} {q a b : A}
    {V : Type} [AddCommGroup V] [Module ℚ V] {g : ℕ}

/-- One further positive-degree factor vanishes above the top slot. -/
lemma beyond (p : q ∈ J) (j : J^(g+1) = ⊥) (a₀ : a∈J) : a*q^g=0 := by
  have w := Ideal.mul_mem_mul a₀ (Ideal.pow_mem_pow p g)
  rwa [← pow_succ',j,Ideal.mem_bot] at w

lemma two_beyond (p : q ∈ J) (j : J^(g+1) = ⊥) (a₀ : a∈J) (b₀ : b∈J) :
    a*b*q^(g-1)=0 := by
  cases g with
  | zero =>
    rw [pow_one] at j
    rw [j,Ideal.mem_bot] at a₀
    rw [a₀,zero_mul,zero_mul]
  | succ g =>
    rw [Nat.add_sub_cancel]
    have w := Ideal.mul_mem_mul (Ideal.mul_mem_mul a₀ b₀) (Ideal.pow_mem_pow p g)
    rw [← pow_two,← pow_add,show 2+g=g+1+1 by omega,j] at w
    exact Ideal.mem_bot.mp w

lemma leading (p : q∈J) (j : J^(g+1)=⊥) (τ : A →ₗ[ℚ] ℚ) (h : τ (q^g) ≠ 0)
    (N : ℕ) (e : V) (D : Submodule ℚ V) (eD : e∈D) (l f : Dual ℚ V) (l₀ : l e≠0)
    (U : V →ₗ[ℚ] ↥J) (v : ↥J)
    (w : ∀ x ∈ D, ∀ t ≥ N,
      τ (algebraMap ℚ A (f x)*(1+q)^(t+1) +
        ((t:A)+1)*((algebraMap ℚ A (l x) + (U x).val) * (algebraMap ℚ A (f e)+v.val))*(1+q)^t) = 0) :
    D ≤ f.ker := by
  have z : q^(g+1)=0 := by
    have t := Ideal.pow_mem_pow p (g+1)
    rwa [j,Ideal.mem_bot] at t
  have c := upper τ q _ _ g N z (w e eD)
  rw [mul_assoc _ _ (q^g),add_mul _ v.val (q^g),beyond p j v.property,add_zero,
      add_mul,← mul_assoc (U e).val,mul_comm (U e).val,mul_assoc _ (U e).val,
      beyond p j (U e).property,mul_zero,add_zero,← Algebra.smul_def,← Algebra.smul_def,
      map_smul,map_smul,smul_eq_mul,smul_eq_mul] at c
  have b : f e=0 := (mul_eq_zero.mp ((mul_eq_zero.mp c).resolve_left l₀)).resolve_right h
  intro x u
  let y := x - (l x / l e) • e
  have i : y∈D := D.sub_mem u (D.smul_mem _ eD)
  have a : l y=0 := by simp [y,div_mul_cancel₀ _ l₀]
  have g₀ := w y i
  simp only [a,b,map_zero,zero_add] at g₀
  have d := lower τ q _ _ g N z (two_beyond p j (U y).property v.property) g₀
  rw [← Algebra.smul_def,map_smul,smul_eq_mul] at d
  have t := (mul_eq_zero.mp d).resolve_right h
  rw [LinearMap.mem_ker]
  simpa [y,b] using t
end

end Route04.Orbit
end

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1
open Set Module Submodule Function OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical

/-- Finiteness for smooth cycles modulo arbitrary continuous boundaries. -/
def H1 : Prop :=
  ∀ n d (X : Set (HSpace n)), SmoothProj n d X → ∀ k ≤ d,
    let C := Chain (2*k) (HSpace n)
    let B := span ℚ {c : C | ∃ b, ChainIn X b ∧ boundary (2*k) b=c}
    let Z := span ℚ {c : C | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    Module.Finite ℚ (Z.map B.mkQ)

/-- Rational cycles lift through a finite permutation quotient of compact
neighbourhood retracts, and the invariant trace kills the homology kernel. -/
def H2 : Prop :=
  ∀ n k : ℕ,
  let B := fun N (Y : Set (HSpace N)) =>
    span ℚ {c : Chain (2*k) (HSpace N) | ∃ b, ChainIn Y b ∧ boundary (2*k) b=c}
  let near := fun (E : Type) [TopologicalSpace E] (L : Set E) =>
    IsCompact L ∧ ∃ O, IsOpen O ∧ L ⊆ O ∧ ∃ r : E → E, ContinuousOn r O ∧
      MapsTo r O L ∧ ∀ x ∈ L, r x=x
  let orbit := fun N r (Y : Set (HSpace N)) (T : Set (HSpace N × (Fin r → HSpace n))) =>
    (∀ a ∈ T, a.1 ∈ Y) ∧ ∀ y ∈ Y, ∃ z : Fin r → HSpace n, ∀ u,
      (y,u) ∈ T ↔ ∃ e : Equiv.Perm (Fin r), u=z ∘ e
  let point := fun N r =>
    let E := HSpace N × (Fin r → HSpace n)
    Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) E =>
      (⟨Prod.fst,continuous_fst⟩ : C(E,HSpace N)).comp s)
  let images := fun N r =>
    let E := HSpace N × (Fin r → HSpace n)
    ∑ i : Fin r, Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) E =>
      (⟨fun u => u.2 i,(continuous_apply i).comp continuous_snd⟩ : C(E,HSpace n)).comp s)
  ∀ N r (Y : Set (HSpace N)) (T : Set (HSpace N × (Fin r → HSpace n))),
    0 < r → near _ Y → near _ T → orbit N r Y T →
    (∀ b, ChainIn Y b → IsCycle b → ∃ a, ChainIn T a ∧ IsCycle a ∧
      point N r a - b ∈ B N Y) ∧
    ∀ X : Set (HSpace n), (∀ a ∈ T, ∀ i, a.2 i ∈ X) →
    ∀ a ∈ span ℚ {c : Chain (2*k) (HSpace N × (Fin r → HSpace n)) |
      ChainIn T c ∧ IsCycle c}, point N r a ∈ B N Y → images N r a ∈ B n X

/-- Realize numerical moments by cycles on ordered incidence sets.
The cycles need not be chosen linearly or compatibly as the input varies. -/
def H3 : Prop :=
  ∀ n d (X : Set (HSpace n)), SmoothProj n d X → ∀ k ≤ d,
  let L := Chain (2*k) (HSpace n)
  let B := fun N (Y : Set (HSpace N)) =>
    span ℚ {c : Chain (2*k) (HSpace N) | ∃ b, ChainIn Y b ∧ boundary (2*k) b=c}
  let near := fun (E : Type) [TopologicalSpace E] (D : Set E) =>
    IsCompact D ∧ ∃ O, IsOpen O ∧ D ⊆ O ∧ ∃ r : E → E,
      ContinuousOn r O ∧ MapsTo r O D ∧ ∀ x ∈ D, r x=x
  let W := fun N (Y : Set (HSpace N)) =>
    span ℚ {c : Chain (2*k) (HSpace N) | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ η, OffDiagonalTest Y d k η → period η c=0}
  let Z := span ℚ {c : L | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let inc := fun x : L => {v : L | ∃ (N r : ℕ) (Y : Set (HSpace N)),
    let E := HSpace N × (Fin r → HSpace n)
    let push := fun m (f : C(E,HSpace m)) =>
      Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) E => f.comp s)
    ∃ T : Set E, 0 < r ∧ SmoothProj N d Y ∧ SimplyConnectedSpace (↥Y) ∧
      near _ Y ∧ near _ T ∧ ((∀ a ∈ T, a.1 ∈ Y) ∧ ∀ y ∈ Y, ∃ z : Fin r → HSpace n, ∀ u,
        (y,u) ∈ T ↔ ∃ e : Equiv.Perm (Fin r), u=z ∘ e) ∧
      (∀ a ∈ T, ∀ i, a.2 i ∈ X) ∧ (∀ U ⊆ Y, SmallSupport N k U →
        near _ U ∧ near _ {a ∈ T | a.1 ∈ U} ∧
        ∃ V ⊆ X, SmallSupport n k V ∧ ∀ a ∈ T, a.1 ∈ U → ∀ i, a.2 i ∈ V) ∧
      ∃ a, ChainIn T a ∧ IsCycle a ∧
        (x ∈ W n X → ∃ b ∈ W N Y, push N ⟨Prod.fst,continuous_fst⟩ a-b ∈ B N Y) ∧
        (∑ i : Fin r, push n ⟨fun u => u.2 i,(continuous_apply i).comp continuous_snd⟩) a=v}
  ∃ (g t₀ : ℕ) (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (J : Ideal A)
    (q : A) (τ : A →ₗ[ℚ] ℚ) (e : L) (l : Dual ℚ L)
    (U : L →ₗ[ℚ] ↥J) (V : Dual ℚ L →ₗ[ℚ] ↥J),
    e ∈ W n X ∧ l e ≠ 0 ∧ q ∈ J ∧ J^(g+1)=⊥ ∧ τ (q^g) ≠ 0 ∧
    ∀ x ∈ Z, ∀ t ≥ t₀, ∃ a ∈ span ℚ (inc x), ∀ f : Dual ℚ L, B n X ≤ f.ker →
      f a = τ (algebraMap ℚ A (f x)*(1+q)^(t+1) +
        ((t:A)+1)*((algebraMap ℚ A (l x)+(U x).val)*(algebraMap ℚ A (f e)+(V f).val))*(1+q)^t)

section
set_option maxHeartbeats 2300000 in
lemma transfer (h : H2) (n d k : ℕ) (X : Set (HSpace n)) :
  let B := fun N (Y : Set (HSpace N)) =>
    span ℚ {c : Chain (2*k) (HSpace N) | ∃ b, ChainIn Y b ∧ boundary (2*k) b=c}
  let near := fun (E : Type) [TopologicalSpace E] (L : Set E) =>
    IsCompact L ∧ ∃ O, IsOpen O ∧ L ⊆ O ∧ ∃ r : E → E, ContinuousOn r O ∧
      MapsTo r O L ∧ ∀ x ∈ L, r x=x
  let orbit := fun N r (Y : Set (HSpace N)) (T : Set (HSpace N × (Fin r → HSpace n))) =>
    (∀ a ∈ T, a.1 ∈ Y) ∧ ∀ y ∈ Y, ∃ z : Fin r → HSpace n, ∀ u,
      (y,u) ∈ T ↔ ∃ e : Equiv.Perm (Fin r), u=z ∘ e
  let point := fun N r =>
    let E := HSpace N × (Fin r → HSpace n)
    Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) E =>
      (⟨Prod.fst,continuous_fst⟩ : C(E,HSpace N)).comp s)
  let images := fun N r =>
    let E := HSpace N × (Fin r → HSpace n)
    ∑ i : Fin r, Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) E =>
      (⟨fun u => u.2 i,(continuous_apply i).comp continuous_snd⟩ : C(E,HSpace n)).comp s)
  let W := fun N (Y : Set (HSpace N)) =>
    span ℚ {c : Chain (2*k) (HSpace N) | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ η, OffDiagonalTest Y d k η → period η c=0}
  let Z := span ℚ {c : Chain (2*k) (HSpace n) | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let inc := fun y : Chain (2*k) (HSpace n) =>
    {v : Chain (2*k) (HSpace n) | ∃ (N r : ℕ) (Y : Set (HSpace N))
      (T : Set (HSpace N × (Fin r → HSpace n))), 0 < r ∧ SmoothProj N d Y ∧
      SimplyConnectedSpace (↥Y) ∧ near _ Y ∧ near _ T ∧ orbit N r Y T ∧
      (∀ a ∈ T, ∀ i, a.2 i ∈ X) ∧
      (∀ U ⊆ Y, SmallSupport N k U →
        near _ U ∧ near _ {a ∈ T | a.1 ∈ U} ∧
        ∃ V ⊆ X, SmallSupport n k V ∧ ∀ a ∈ T, a.1 ∈ U → ∀ i, a.2 i ∈ V) ∧
      ∃ a, ChainIn T a ∧ IsCycle a ∧
        (y ∈ W n X → ∃ b ∈ W N Y, point N r a - b ∈ B N Y) ∧ images N r a = v}
  let S := fun N (Y : Set (HSpace N)) => B N Y ⊔
    span ℚ {c : Chain (2*k) (HSpace N) |
      ∃ R ⊆ Y, SmallSupport N k R ∧ ChainIn R c ∧ IsCycle c}
  ∀ x v, v ∈ inc x → ∃ (N : ℕ) (Y : Set (HSpace N)) (y : Chain (2*k) (HSpace N)),
    SmoothProj N d Y ∧ SimplyConnectedSpace (↥Y) ∧ (x ∈ W n X → y ∈ W N Y) ∧
    (y ∈ S N Y → v ∈ S n X) ∧ (y=0 → v ∈ B n X) := by
  intro B near orbit point images W Z inc S x v hv
  obtain ⟨N,r,Y,T,pos,s,c,m,t,o,b,G,a,i,u,l,rfl⟩ := hv
  let M := HSpace N × (Fin r → HSpace n)
  let R := span ℚ {w : Chain (2*k) M | ChainIn T w ∧ IsCycle w}
  have y₀ : ∃ y, (x∈W n X → y∈W N Y) ∧ point N r a - y ∈ B N Y := by
    by_cases e : x∈W n X
    · obtain ⟨y,h₁,h₂⟩ := l e
      exact ⟨y,fun _ => h₁,h₂⟩
    exact ⟨_,fun z => (e z).elim,show point N r a - point N r a ∈ B N Y from by simp⟩
  obtain ⟨y,j,f⟩ := y₀
  have aa : a∈R := Submodule.subset_span ⟨i,u⟩
  have kill := (h n k N r Y T pos m t o).2 X b
  refine ⟨N,Y,y,s,c,j,?_,fun e => kill a aa (by rw [e,sub_zero] at f; exact f)⟩
  intro z
  have k₀ : point N r a ∈ S N Y := by
    have g : point N r a - y ∈ S N Y := Submodule.mem_sup_left f
    simpa using (S N Y).add_mem g z
  refine Route04.Orbit.trace_descent R (point N r) (images N r) (B N Y) (S n X)
    {w | ∃ U ⊆ Y, SmallSupport N k U ∧ ChainIn U w ∧ IsCycle w}
    (fun w t₀ e => Submodule.mem_sup_left (kill w t₀ e)) ?_ a aa k₀
  rintro w ⟨U,iU,rU,tU,vU⟩
  let D := {a ∈ T | a.1 ∈ U}
  obtain ⟨m₁,m₂,V,v₁,v₂,v₃⟩ := G U iU rU
  have o' : orbit N r U D := by
    refine ⟨fun a e => e.2,?_⟩
    intro y p
    obtain ⟨q,e⟩ := o.2 y (iU p)
    exact ⟨q,fun u => ⟨fun j => (e u).mp j.1,fun j => ⟨(e u).mpr j,p⟩⟩⟩
  obtain ⟨a',a₁,a₂,a₃⟩ := (h n k N r U D pos m₁ m₂ o').1 w tU vU
  have sub : B N U ≤ B N Y := by
    apply span_le.mpr
    rintro _ ⟨q,e,rfl⟩
    exact Submodule.subset_span ⟨q,fun a t z => iU (e a t z),rfl⟩
  refine ⟨a',Submodule.subset_span ⟨fun a t z => (a₁ a t z).1,a₂⟩,sub a₃,?_⟩
  unfold images
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro j _
  let g : C(M,HSpace n) := ⟨fun u => u.2 j,(continuous_apply j).comp continuous_snd⟩
  have g₀ : MapsTo g D V := fun a p => v₃ a p.1 p.2 j
  apply Submodule.mem_sup_right
  exact Submodule.subset_span ⟨V,v₁,v₂,Route04.Orbit.moves g₀ a₁,Route04.Orbit.move_closed g a₂⟩

end

set_option maxHeartbeats 4800000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3.H4 := by
  intro h₁ h₂ h₃ n d X s k l
  let B := fun N (Y : Set (HSpace N)) =>
      span ℚ {c : Chain (2*k) (HSpace N) | ∃ b, ChainIn Y b ∧ boundary (2*k) b=c}
  let near := fun (E : Type) [TopologicalSpace E] (L : Set E) =>
      IsCompact L ∧ ∃ O, IsOpen O ∧ L ⊆ O ∧ ∃ r : E → E, ContinuousOn r O ∧
        MapsTo r O L ∧ ∀ x ∈ L, r x=x
  let orbit := fun N r (Y : Set (HSpace N)) (T : Set (HSpace N × (Fin r → HSpace n))) =>
    (∀ a ∈ T, a.1 ∈ Y) ∧ ∀ y ∈ Y, ∃ z : Fin r → HSpace n, ∀ u,
      (y,u) ∈ T ↔ ∃ e : Equiv.Perm (Fin r), u=z ∘ e
  let point := fun N r =>
    let E := HSpace N × (Fin r → HSpace n)
    Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) E =>
      (⟨Prod.fst,continuous_fst⟩ : C(E,HSpace N)).comp s)
  let images := fun N r =>
    let E := HSpace N × (Fin r → HSpace n)
    ∑ i : Fin r, Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) E =>
      (⟨fun u => u.2 i,(continuous_apply i).comp continuous_snd⟩ : C(E,HSpace n)).comp s)
  let W := fun N (Y : Set (HSpace N)) =>
      span ℚ {c : Chain (2*k) (HSpace N) | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
        ∀ η, OffDiagonalTest Y d k η → period η c=0}
  let Z := span ℚ {c : Chain (2*k) (HSpace n) | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let inc := fun y : Chain (2*k) (HSpace n) =>
      {v : Chain (2*k) (HSpace n) | ∃ (N r : ℕ) (Y : Set (HSpace N))
        (T : Set (HSpace N × (Fin r → HSpace n))), 0 < r ∧ SmoothProj N d Y ∧
        SimplyConnectedSpace (↥Y) ∧ near _ Y ∧ near _ T ∧ orbit N r Y T ∧
        (∀ a ∈ T, ∀ i, a.2 i ∈ X) ∧
        (∀ U ⊆ Y, SmallSupport N k U →
          near _ U ∧ near _ {a ∈ T | a.1 ∈ U} ∧
          ∃ V ⊆ X, SmallSupport n k V ∧ ∀ a ∈ T, a.1 ∈ U → ∀ i, a.2 i ∈ V) ∧
        ∃ a, ChainIn T a ∧ IsCycle a ∧
          (y ∈ W n X → ∃ b ∈ W N Y, point N r a - b ∈ B N Y) ∧ images N r a = v}
  let S := fun N (Y : Set (HSpace N)) => B N Y ⊔
      span ℚ {c : Chain (2*k) (HSpace N) |
        ∃ R ⊆ Y, SmallSupport N k R ∧ ChainIn R c ∧ IsCycle c}
  let E := Chain (2*k) (HSpace n)
  let good := {T : Module.End ℚ E |
    ∃ (N : ℕ) (Y : Set (HSpace N)) (I : E →ₗ[ℚ] Chain (2*k) (HSpace N))
      (P : Chain (2*k) (HSpace N) →ₗ[ℚ] E),
    SmoothProj N d Y ∧ SimplyConnectedSpace (↥Y) ∧
      (∀ x ∈ W n X, I x ∈ W N Y) ∧ (∀ y ∈ S N Y, P y ∈ S n X) ∧ T=P.comp I}
  let K := span ℚ good
  obtain ⟨g,t₀,A,ca,al,J,q,τ,e,l₀,U,V,ue,nn,p,nil,tau,moment⟩ := h₃ n d X s k l
  have cover (D : Submodule ℚ E) (dw : W n X ≤ D) (dz : D ≤ Z)
      (f : Dual ℚ E) (ok : ∀ x ∈ D, x ∈ W n X ∨ W n X ≤ f.ker)
      (x : E) (hx : x ∈ D) :
      ∃ T ∈ K, ∀ y, f y • x - T y ∈ B n X := by
    apply Route04.Orbit.dual_reach
    intro u ub test
    apply LinearMap.mem_ker.mp
    refine Route04.Orbit.leading p nil τ tau t₀ e D (dw ue) l₀ u nn U (V u) ?_ hx
    intro w hw t ht
    obtain ⟨a,i,b⟩ := moment w (dz hw) t ht
    rw [← b u ub]
    have holds : span ℚ (inc w) ≤ u.ker := by
      apply span_le.mpr
      intro v j
      obtain ⟨N,Y,y,sY,c,qY,aY,kY⟩ := transfer h₂ n d k X w v j
      by_cases z : y=0
      · exact ub (kY z)
      obtain ⟨P,hP,pY⟩ := Route04.Orbit.send_one (S N Y) (S n X) z aY
      let I := f.smulRight y
      have hI (b : E) (r : b∈W n X) : I b∈W N Y := by
        change f b • y ∈ W N Y
        rcases ok w hw with e|e
        · exact (W N Y).smul_mem _ (qY e)
        rw [LinearMap.mem_ker.mp (e r),zero_smul]
        exact (W N Y).zero_mem
      apply LinearMap.mem_ker.mpr
      apply test
      apply Submodule.subset_span
      refine ⟨N,Y,I,P,sY,c,hI,hP,?_⟩
      apply LinearMap.ext
      intro a
      change f a • v = P (f a • y)
      rw [map_smul,pY]
    exact LinearMap.mem_ker.mp (holds i)
  have iz : W n X ≤ Z := by
    apply span_le.mpr
    exact fun _ h => Submodule.subset_span ⟨h.1,h.2.1,h.2.2.1⟩
  have fi : Module.Finite ℚ ↥(Z.map (B n X).mkQ) := h₁ n d X s k l
  obtain ⟨D,m,h⟩ := Route04.Orbit.flags fi iz
    (fun x hx f => cover (W n X) le_rfl iz f (fun _ a => Or.inl a) x hx)
    (fun x hx f e => cover Z iz le_rfl f (fun _ _ => Or.inr e) x hx)
  have r₀ : Set.range (fun y : ↥good => y.val) = good := by
    ext y; exact ⟨by rintro ⟨u,rfl⟩; exact u.property,fun u => ⟨⟨_,u⟩,rfl⟩⟩
  obtain ⟨r,j,u,H⟩ := Route04.Orbit.enumerate (fun y : ↥good => y.val) (x:=D)
    (by rw [r₀]; exact m)
  choose N Y I P a using fun i => (j i).property
  have eq (i) : (j i).val=(P i).comp (I i) := (a i).2.2.2.2
  refine ⟨0,fun _ => 0,fun _ => ⟨r,N,Y,I,fun i => u i • P i,?_,?_,?_,?_⟩⟩
  · exact fun i => ⟨(a i).1,(a i).2.1⟩
  · exact fun i => (a i).2.2.1
  · intro i y t
    exact (S n X).smul_mem _ ((a i).2.2.2.1 y t)
  intro x i r z
  have b := h x (Submodule.subset_span ⟨i,r,z⟩)
  simpa only [pow_zero,one_smul,Finset.range_zero,Finset.sum_empty,add_zero,H,
    LinearMap.sum_apply,LinearMap.smul_apply,eq,LinearMap.comp_apply] using b

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1
