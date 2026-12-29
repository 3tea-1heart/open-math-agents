import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1
-- Credit: @William7743

/-!
# Divisor support and numerical detection in odd dimensions

This conditional descent uses the first power in #327251. In a smooth
2t-fold in the prescribed elliptic power it asks for relative Hodge
classes to lift from smooth (2t-1)-folds mapping into divisors. It does
not ask that those lifts come from t-dimensional supports. The second
hypothesis tests homological nonvanishing of algebraic (t-1)-cycles by
algebraic t-cycles on those odd-dimensional varieties. Both geometric
conditions are open. No general algebraicity result is claimed.

The two comparison inputs state a hyperplane duality property and a
transfer without increasing the dimension. On an odd-dimensional T
the functional on upper Hodge homology is represented on a smooth
section X of dimension one less. In dimension one a point suffices.
Its representing class has zero projective image when the functional
kills supported cycles. Transfer is required only in that case.
The first and last faces in hit are the Alexander-Whitney cap product.
The top cycle need not be normalized. All pairings use the same cycle.

The induction index drops from t to t-1. The last application of divisor
support uses the actual one-fold Segre coordinates of both Y and A.
Statement by @Hennyrick, reductions by @zxcipo753, @Falcury and
@William7743. This argument is by @William7743.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1
open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped Classical BigOperators

set_option maxHeartbeats 2000000 in
def H1 : Prop :=
  let r := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest X d k η → period η x = 0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b = x}
    (W,B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x},B)
  let sg := fun n (X : Set (HSpace n)) (m : ℕ) =>
    let N := (n+1)^m-1
    let e : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ q, x q (e i q,e j q)}
  let E := {x : HSpace 2 | ∃ z : Fin 3 → ℂ,
    z ≠ 0 ∧ projPt z = x ∧ z 0^3 + z 1^3 + z 2^3 = 0}
  let push := fun j n N (F : C(HSpace n,HSpace N)) =>
    Finsupp.lmapDomain ℚ ℚ (fun v : Simplex j (HSpace n) => F.comp v)
  let generated := fun p N (Y A : Set (HSpace N)) =>
    let V := r N (2*(p+1)) (p+1) Y
    V.1 ⊓ (r N 0 (p+1) A).2.2 ≤ V.2.2 ⊔
      Submodule.span ℚ {v : Chain (2*(p+1)) (HSpace N) |
        ∃ (n : ℕ) (T : Set (HSpace n)), SmoothProj n (2*p+1) T ∧
        ∃ (F : C(HSpace n,HSpace N)) (Z : Set (HSpace N)), Z ⊆ Y ∧
          SmallSupport N (2*p+1) Z ∧ MapsTo F T Z ∧
          (∀ a ∈ (r n (2*p+1) (p+1) T).2.1, push (2*(p+1)) n N F a ∈ V.2.1) ∧
          ∃ b ∈ (r n (2*p+1) (p+1) T).1, push (2*(p+1)) n N F b = v}
  ∀ p : ℕ,
    let t := p+1
    let A := sg 2 E (4*t+1)
    let N := 3^(4*t+1)-1
    ∀ Y ⊆ A, SmoothProj N (2*t) Y →
      generated p N Y A ∧ generated p _ (sg N Y 1) (sg N A 1)

set_option maxHeartbeats 2000000 in
def H2 : Prop :=
  let r := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest X d k η → period η x = 0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b = x}
    (W,B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x},B)
  let hit := fun n p (a : Chain (2*(p+1)+2*p) (HSpace n))
      (q : Dual ℚ (Chain (2*p) (HSpace n))) =>
    let b := 2*p
    let d := 2*(p+1)
    let face := fun j (u : Fin (j+1) → Fin (d+b+1)) =>
      (⟨_root_.stdSimplex.map u,_root_.stdSimplex.continuous_map u⟩ : C(BarySimplex j,BarySimplex (d+b)))
    let i := face b (fun i => ⟨i.val,by omega⟩)
    let j := face d (fun i => ⟨b+i.val,by omega⟩)
    Finsupp.linearCombination ℚ (fun s : Simplex (d+b) (HSpace n) =>
      Finsupp.single (s.comp j) (q (Finsupp.single (s.comp i) 1))) a
  ∀ n p T, SmoothProj n (2*p+1) T →
    let V := r n (2*p+1) p T
    let U := r n (2*p+1) (p+1) T
    ∀ a : Chain (2*(p+1)+2*p) (HSpace n), ChainIn T a → IsCycle a →
      (¬ ∃ b, ChainIn T b ∧ boundary (2*(p+1)+2*p) b = a) →
      ∀ v ∈ V.2.1, v ∉ V.2.2 → ∃ q : Dual ℚ (Chain (2*p) (HSpace n)), V.2.2 ≤ q.ker ∧ q v ≠ 0 ∧
        hit n p a q ∈ (U.1 ⊓ U.2.1) ⊔ U.2.2

set_option maxHeartbeats 2000000 in
def H3 : Prop :=
  let r := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest X d k η → period η x = 0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b = x}
    (W,B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x},B)
  let hit := fun n p (a : Chain (2*(p+1)+2*p) (HSpace n))
      (q : Dual ℚ (Chain (2*p) (HSpace n))) =>
    let b := 2*p
    let d := 2*(p+1)
    let face := fun j (u : Fin (j+1) → Fin (d+b+1)) =>
      (⟨_root_.stdSimplex.map u,_root_.stdSimplex.continuous_map u⟩ : C(BarySimplex j,BarySimplex (d+b)))
    let i := face b (fun i => ⟨i.val,by omega⟩)
    let j := face d (fun i => ⟨b+i.val,by omega⟩)
    Finsupp.linearCombination ℚ (fun s : Simplex (d+b) (HSpace n) =>
      Finsupp.single (s.comp j) (q (Finsupp.single (s.comp i) 1))) a
  let primitive := fun n p (X : Set (HSpace n)) (x : Chain (2*p) (HSpace n)) =>
    let m := 4*p+1
    let P := {w : HSpace m | ∃ z : HChartSpace (m+1), z ≠ 0 ∧ projPt z = w}
    ∀ J : HChartSpace (n+1) →L[ℂ] HChartSpace (m+1),
      (∀ z, z ≠ 0 → projPt z ∈ X → J z ≠ 0) →
      ∀ F : C(HSpace n,HSpace m), (∀ z, z ≠ 0 → projPt z ∈ X → F (projPt z) = projPt (J z)) →
        Finsupp.mapDomain (fun s : Simplex (2*p) (HSpace n) => F.comp s) x ∈ (r m 0 p P).2.2
  ∀ n p T, SmoothProj n (2*p+1) T →
    let V := r n (2*p+1) p T
    let U := r n (2*p+1) (p+1) T
    ∀ f : Dual ℚ (Chain (2*(p+1)) (HSpace n)), U.2.2 ≤ f.ker → ¬ U.1 ≤ f.ker →
      ∃ a : Chain (2*(p+1)+2*p) (HSpace n), ChainIn T a ∧ IsCycle a ∧
      (¬ ∃ b, ChainIn T b ∧ boundary (2*(p+1)+2*p) b = a) ∧
      ∃ X ⊆ T, SmoothProj n (2*p) X ∧
      ∃ v ∈ (r n (2*p) p X).1, v ∉ V.2.2 ∧
        (∀ q, V.2.2 ≤ LinearMap.ker q → hit n p a q ∈ U.1 ⊔ U.2.2 → f (hit n p a q) = q v) ∧
        (U.2.1 ≤ f.ker → primitive n p X v)

set_option maxHeartbeats 2000000 in
def H4 : Prop :=
  let r := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest X d k η → period η x = 0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b = x}
    (W,B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x},B)
  let sg := fun n (X : Set (HSpace n)) (m : ℕ) =>
    let N := (n+1)^m-1
    let e : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ q, x q (e i q,e j q)}
  let E := {x : HSpace 2 | ∃ z : Fin 3 → ℂ,
    z ≠ 0 ∧ projPt z = x ∧ z 0^3 + z 1^3 + z 2^3 = 0}
  let push := fun j n N (F : C(HSpace n,HSpace N)) =>
    Finsupp.lmapDomain ℚ ℚ (fun v : Simplex j (HSpace n) => F.comp v)
  let primitive := fun n p (X : Set (HSpace n)) (x : Chain (2*p) (HSpace n)) =>
    let m := 4*p+1
    let P := {w : HSpace m | ∃ z : HChartSpace (m+1), z ≠ 0 ∧ projPt z = w}
    ∀ J : HChartSpace (n+1) →L[ℂ] HChartSpace (m+1),
      (∀ z, z ≠ 0 → projPt z ∈ X → J z ≠ 0) →
      ∀ F : C(HSpace n,HSpace m), (∀ z, z ≠ 0 → projPt z ∈ X → F (projPt z) = projPt (J z)) →
        push (2*p) n m F x ∈ (r m 0 p P).2.2
  ∀ n p X, SmoothProj n (2*p) X →
    let V := r n (2*p) p X
    ∀ v ∈ V.1, primitive n p X v →
    (p = 0 ∧ SmallSupport n p X) ∨
    0 < p ∧
    let A := sg 2 E (4*p+1)
    let N := 3^(4*p+1)-1
    ∃ Y ⊆ A, SmoothProj N (2*p) Y ∧
      let U := r N (2*p) p Y
      ∃ F : C(HSpace N,HSpace n), MapsTo F Y X ∧
        (∀ y ∈ U.2.1, push (2*p) N n F y ∈ V.2.1) ∧
        ∃ y ∈ U.1 ⊓ (r N 0 p A).2.2, push (2*p) N n F y - v ∈ V.2.2

set_option maxHeartbeats 7000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2.H1 := by
  intro weak test slice lift
  let r := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest X d k η → period η x = 0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b = x}
    (W,B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x},B)
  let push := fun j n N (F : C(HSpace n,HSpace N)) =>
    Finsupp.lmapDomain ℚ ℚ (fun v : Simplex j (HSpace n) => F.comp v)
  let generated := fun p N (Y A : Set (HSpace N)) =>
    let V := r N (2*(p+1)) (p+1) Y
    V.1 ⊓ (r N 0 (p+1) A).2.2 ≤ V.2.2 ⊔
      Submodule.span ℚ {v : Chain (2*(p+1)) (HSpace N) |
        ∃ (n : ℕ) (T : Set (HSpace n)), SmoothProj n (2*p+1) T ∧
        ∃ (F : C(HSpace n,HSpace N)) (Z : Set (HSpace N)), Z ⊆ Y ∧
          SmallSupport N (2*p+1) Z ∧ MapsTo F T Z ∧
          (∀ a ∈ (r n (2*p+1) (p+1) T).2.1, push (2*(p+1)) n N F a ∈ V.2.1) ∧
          ∃ b ∈ (r n (2*p+1) (p+1) T).1, push (2*(p+1)) n N F b = v}
  have fromOdd (p : ℕ) (odd : ∀ n T, SmoothProj n (2*p+1) T →
        (r n (2*p+1) (p+1) T).1 ≤ (r n (2*p+1) (p+1) T).2.1)
      (N : ℕ) (Y A : Set (HSpace N)) (g : generated p N Y A) :
      (r N (2*(p+1)) (p+1) Y).1 ⊓ (r N 0 (p+1) A).2.2 ≤
        (r N (2*(p+1)) (p+1) Y).2.1 := by
    refine le_trans g (sup_le le_sup_left (Submodule.span_le.mpr ?_))
    rintro _ ⟨n,T,s,F,Z,_,_,_,carry,b,hb,rfl⟩
    exact carry b (odd n T s hb)
  have odd : ∀ p n T, SmoothProj n (2*p+1) T →
      (r n (2*p+1) (p+1) T).1 ≤ (r n (2*p+1) (p+1) T).2.1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro n T s x hx
      by_contra bad
      let U := r n (2*p+1) (p+1) T
      let V := r n (2*p+1) p T
      have nz : U.2.1.mkQ x ≠ 0 := fun e => bad ((Submodule.Quotient.mk_eq_zero U.2.1).mp e)
      obtain ⟨L,l⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℚ _).mp nz)
      let f := L.comp U.2.1.mkQ
      have kills : U.2.1 ≤ f.ker := by
        intro z hz
        apply LinearMap.mem_ker.mpr
        have e : U.2.1.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero U.2.1).mpr hz
        rw [LinearMap.comp_apply,e,map_zero]
      have detects : ¬ U.1 ≤ f.ker := fun k => l (LinearMap.mem_ker.mp (k hx))
      obtain ⟨a,ia,za,na,X,i,sx,v,hv,nv,pair,proj⟩ :=
        slice n p T s f (le_trans le_sup_left kills) detects
      have supported : v ∈ (r n (2*p) p X).2.1 := by
        rcases lift n p X sx v hv (proj kills) with h0 | h
        · have e : (r n (2*p) p X).1 ≤ (r n (2*p) p X).2.1 := by
            apply Submodule.span_le.mpr
            rintro c ⟨ic,_,zc,_⟩
            exact Submodule.mem_sup_right (Submodule.subset_span ⟨X,Subset.rfl,h0.2,ic,zc⟩)
          exact e hv
        obtain ⟨pos,Y,sub,sy,F,_,carry,y,hy,back⟩ := h
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
        have small := fromOdd k (ih k (Nat.lt_succ_self k)) _ _ _ (weak k Y sub sy).1 hy
        have b : push (2*(k+1)) _ n F y - v ∈ (r n (2*(k+1)) (k+1) X).2.1 :=
          Submodule.mem_sup_left back
        have c : push (2*(k+1)) _ n F y ∈ (r n (2*(k+1)) (k+1) X).2.1 := carry y small
        simpa only [sub_sub_cancel] using
          (r n (2*(k+1)) (k+1) X).2.1.sub_mem c b
      have mono : (r n (2*p) p X).2.1 ≤ V.2.1 := by
        refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨b,hb,rfl⟩
          exact Submodule.mem_sup_left (Submodule.subset_span
            ⟨b,fun q hq t => i (hb q hq t),rfl⟩)
        · rintro c ⟨Z,j,sz,ic,zc⟩
          exact Submodule.mem_sup_right (Submodule.subset_span
            ⟨Z,j.trans i,sz,ic,zc⟩)
      obtain ⟨q,hq,nq,b⟩ := test n p T s a ia za na v (mono supported) nv
      have relax : (U.1 ⊓ U.2.1) ⊔ U.2.2 ≤ U.1 ⊔ U.2.2 :=
        sup_le_sup_right inf_le_left _
      have strong : (U.1 ⊓ U.2.1) ⊔ U.2.2 ≤ U.2.1 := sup_le inf_le_right le_sup_left
      exact nq ((pair q hq (relax b)).symm.trans (LinearMap.mem_ker.mp (kills (strong b))))
  intro t ht A N Y sub sy z h
  refine ⟨1,by decide,?_⟩
  intro u recu
  have zero : u 0 = 1 := by simpa [h] using (recu 0).symm
  have small : (z 1).1 ⊓ (z 1).2.2.1 ≤ (z 1).2.1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    let sg := fun n (X : Set (HSpace n)) (m : ℕ) =>
      let N := (n+1)^m-1
      let e : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
        (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
      {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
        ∀ i j, y (i,j) = ∏ q, x q (e i q,e j q)}
    have once (d j : ℕ) (ed : d = 2*(k+1)) (ej : j = k+1) :
        (r _ d j (sg N Y 1)).1 ⊓ (r _ 0 j (sg N A 1)).2.2 ≤
          (r _ d j (sg N Y 1)).2.1 := by
      subst d
      subst j
      exact fromOdd k (odd k) _ _ _ (weak k Y sub sy).2
    exact once (1*(2*k.succ)) (1*k.succ) (one_mul _) (one_mul _)
  have b : ((z 1).1 ⊓ (z 1).2.2.1).map (z 1).2.1.mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨c,hc,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (z 1).2.1).mpr (small hc)
  rw [b,finrank_bot,recu 1]
  norm_num [Finset.sum_range_succ,zero]

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1
