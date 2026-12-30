import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2
-- Credit: @William7743

/-!
# Moving supported middle cycles to hyperplanes

A conditional reduction of the odd-dimensional numerical detection step.
The original problem is by @Hennyrick. Earlier reductions are by
@zxcipo753, @Falcury and @William7743. This argument is by @William7743.
All four geometric inputs below are explicit hypotheses. In particular
the mobility problem H3 remains open. No numerical equivalence conjecture
or Hodge conjecture is claimed here.

For T of dimension 2p+1 let h(k) be the dimension of the space of rational
classes carried by k-dimensional supports, modulo the original continuous
boundaries. Let G(l) be the span of cycles carried on such supports that
also lie inside the hyperplane l. The chain spaces and boundary maps are
the registered ones.

H1 uses the projective bundle formula on T times an even projective space
in the specified Segre coordinates. Only two adjacent dimensions enter.
H2 asks for a dense set of hyperplanes such that the span of their combined
images has dimension at most h(p+1). It concerns classes already carried
on the sections. The intended proof uses the countably many relative
Hilbert schemes of cycles in the universal hyperplane. For a very general
section only dominating components occur. Spread a cycle over a generically
finite multisection and divide by its degree. On the incidence projective
bundle over T, terms with a positive power of the dual hyperplane class
restrict to zero on a fixed section. The remaining term should come from
a cycle on T. Its image in T is a hyperplane intersection. This explains
why one expects the same bound even on the combined span.

H3 asks for each supported cycle to have representatives on a nonempty
open set of hyperplanes. The open set depends on the individual cycle.
There is no continuous choice, no specified family and no inverse operator.
One must actually move the class. Hyperplanes containing its original fixed
support usually form a proper linear subspace and do not suffice.

H4 collects the comparison of supported homology with a polarized
Lefschetz space. In the intended model the map f is the homology class
on cycles, extended linearly, L is hyperplane intersection and P is the
intersection pairing. The injectivity and primitive anisotropy clauses
are the indicated parts of hard Lefschetz and the Hodge-Riemann relations.
The cap comparison asks to realize the intersection functional of a given
supported upper class, allowing the nonzero top cycle to have arbitrary
normalization. It supplies no nonzero evaluation on a lower input.

The proof first intersects each open set with the common dense set.
This gives h(p) ≤ h(p+1). Applying the result on T times projective
2r-space cancels every term except h(p-r) and h(p+r+1). The complementary
rank inequalities turn the injective Lefschetz powers into surjections.
If a lower class pairs trivially with every supported upper class, lift it
successively. At level r, choose w with L^(2r+3) w = L^(2r+2) u. The
primitive difference u-Lw pairs to zero with its complementary translate,
by self-adjointness and the radical hypothesis. Anisotropy forces u=Lw.
The last primitive component vanishes at the top, a contradiction.
-/

noncomputable section
namespace Route04.Mobility
open Set Module Submodule OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators


lemma window (s : ℕ → ℕ) (p r : ℕ) (h : r ≤ p)
    (k : (∑ i ∈ Finset.range (2*r+1), s (p+r-i)) ≤
      (∑ i ∈ Finset.range (2*r+1), s (p+r+1-i))) : s (p-r) ≤ s (p+r+1) := by
  rw [Finset.sum_range_succ,Finset.sum_range_succ' (fun i => s (p+r+1-i))] at k
  simp only [Nat.add_sub_add_right, Nat.sub_zero, show p+r-2*r=p-r by omega] at k
  exact Nat.le_of_add_le_add_left k

section
variable {E F : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]

lemma ranks (S B : Submodule ℚ E) (f : E →ₗ[ℚ] F)
    (h : f.ker ⊓ S=B) : finrank ℚ (S.map f)=finrank ℚ (S.map B.mkQ) := by
  have e : (f.comp S.subtype).ker=(B.mkQ.comp S.subtype).ker := by
    rw [LinearMap.ker_comp,LinearMap.ker_comp,Submodule.ker_mkQ]
    ext x
    rw [Submodule.mem_comap,Submodule.mem_comap,← h,Submodule.mem_inf]
    exact ⟨fun z => ⟨z,x.property⟩,fun z => z.1⟩
  have v := (f.comp S.subtype).quotKerEquivRange.finrank_eq
  rw [e,(B.mkQ.comp S.subtype).quotKerEquivRange.finrank_eq] at v
  rw [LinearMap.range_comp,LinearMap.range_comp,Submodule.range_subtype] at v
  exact v.symm

lemma onto (A B : Submodule ℚ E) [Module.Finite ℚ B] (f : Module.End ℚ E)
    (save : ∀ x∈A, f x∈B) (inj : ∀ x∈A, f x=0 → x=0)
    (cmp : finrank ℚ B ≤ finrank ℚ A) :
    ∀ y∈B, ∃ x∈A, f x=y := by
  have e : Function.Injective (f.comp A.subtype) := by
    intro a b h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply inj _ (A.sub_mem a.property b.property)
    exact (map_sub f _ _).trans (sub_eq_zero.mpr h)
  have v := LinearMap.finrank_range_of_inj e
  rw [LinearMap.range_comp,Submodule.range_subtype] at v
  have g : A.map f ≤ B := by
    rintro _ ⟨x,i,rfl⟩
    exact save x i
  have l := Submodule.eq_of_le_of_finrank_le g (v.symm ▸ cmp)
  intro y a
  exact Submodule.mem_map.mp (show y∈A.map f from l.symm ▸ a)

lemma steps (A : ℕ → Submodule ℚ E) (L : Module.End ℚ E)
    (h : ∀ k, (A (k+1)).map L ≤ A k) (m k : ℕ) (x : E) (t : x∈A (k+m)) :
    (L^m) x∈A k := by
  induction m generalizing x with
  | zero => simpa using t
  | succ m ih =>
    rw [pow_succ,Module.End.mul_apply]
    exact ih _ (h (k+m) (Submodule.mem_map_of_mem t))

lemma adjoint_power (L : Module.End ℚ E) (P : E →ₗ[ℚ] Dual ℚ E)
    (h : ∀ x y, P (L x) y=P x (L y)) (m : ℕ) (x y : E) :
    P ((L^m) x) y=P x ((L^m) y) := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ' L m,Module.End.mul_apply,h,ih,← Module.End.mul_apply,
      ← pow_succ,← pow_succ']

lemma split_primitive (L : Module.End ℚ E) (P : E →ₗ[ℚ] Dual ℚ E)
    (h : ∀ x y, P (L x) y=P x (L y)) (r : ℕ) (u w : E)
    (b : (L^(2*r+3)) w=(L^(2*r+2)) u)
    (z : P ((L^r) (u-L w)) ((L^(r+1)) u)=0) :
    (L^(2*r+2)) (u-L w)=0 ∧ P ((L^r) (u-L w)) ((L^(r+1)) (u-L w))=0 := by
  have d : (L^(2*r+2)) (u-L w)=0 := by
    rw [map_sub,← Module.End.mul_apply,← pow_succ,b,sub_self]
  refine ⟨d,?_⟩
  rw [map_sub (L^(r+1)),map_sub,z,← Module.End.mul_apply,← pow_succ,
    ← adjoint_power L P h,← Module.End.mul_apply,← pow_add,
    show r+1+1+r=2*r+2 by omega,d,map_zero,LinearMap.zero_apply,sub_zero]
end


variable {E : Type} [AddCommGroup E] [Module ℚ E]

set_option maxHeartbeats 1600000 in
lemma detects (p : ℕ) (A : ℕ → Submodule ℚ E) (L : Module.End ℚ E)
    (P : E →ₗ[ℚ] Dual ℚ E) (fin : ∀ k, Module.Finite ℚ (A k))
    (lower : ∀ k, (A (k+1)).map L ≤ A k)
    (top : ∀ x∈A (2*p+1), (L^(2*p+2)) x=0)
    (adj : ∀ x y, P (L x) y=P x (L y))
    (hard : ∀ r ≤ p, ∀ x∈A (p+r+1), (L^(2*r+1)) x=0 → x=0)
    (sign : ∀ r ≤ p, ∀ x∈A (p+r+1), (L^(2*r+2)) x=0 →
      P ((L^r) x) ((L^(r+1)) x)=0 → x=0)
    (h : ∀ r ≤ p, finrank ℚ (A (p-r)) ≤ finrank ℚ (A (p+r+1)))
    (v : E) (hv : v∈A p) (nz : v ≠ 0) : ∃ x∈A (p+1), P x v ≠ 0 := by
  have lift (r) (i : r ≤ p) :
      ∀ y∈A (p-r), ∃ x∈A (p+r+1), (L^(2*r+1)) x=y := by
    letI := fin (p-r)
    apply onto _ _ _ _ (hard r i) (h r i)
    intro x e
    exact steps A L lower _ _ _ (by rwa [show p-r+(2*r+1)=p+r+1 by omega])
  have descent (m : ℕ) : ∀ r ≤ p, p-r=m → ∀ u∈A (p+r+1),
      (∀ x∈A (p+1), P x ((L^(r+1)) u)=0) → u=0 := by
    induction m with
    | zero =>
      intro r i t u hu b
      have e : r=p := by omega
      subst r
      apply sign p le_rfl u hu
      · exact top u (by rwa [show 2*p+1=p+p+1 by omega])
      exact b _ (steps A L lower p (p+1) u (by rwa [show p+1+p=p+p+1 by omega]))
    | succ m ih =>
      intro r i t u hu b
      have hr : r+1 ≤ p := by omega
      have above : (L^(2*r+2)) u∈A (p-(r+1)) :=
        steps A L lower _ _ _ (by rwa [show p-(r+1)+(2*r+2)=p+r+1 by omega])
      obtain ⟨w,hw,e⟩ := lift _ hr _ above
      rw [show 2*(r+1)+1=2*r+3 by omega] at e
      have sw : L w ∈ A (p+r+1) := by
        apply lower
        apply Submodule.mem_map_of_mem
        rwa [show p+r+1+1=p+(r+1)+1 by omega]
      have g := (A (p+r+1)).sub_mem hu sw
      have z := b _ (steps A L lower r (p+1) (u-L w) (by rwa [show p+1+r=p+r+1 by omega]))
      obtain ⟨c,d⟩ := split_primitive L P adj r u w e z
      have l : u=L w := sub_eq_zero.mp (sign r i _ g c d)
      have q : w=0 := by
        apply ih _ hr (by omega) _ hw
        intro x f
        rw [pow_succ,Module.End.mul_apply,← l]
        exact b _ f
      rw [l,q,map_zero]
  by_contra! bad
  obtain ⟨u,hu,e⟩ := lift 0 (Nat.zero_le p) v hv
  apply nz
  rw [← e]
  have u₀ := descent p 0 (Nat.zero_le p) (by omega) u hu (fun x t => by
    rw [show (0:ℕ)+1=2*0+1 by omega,e]
    exact bad _ t)
  rw [u₀,map_zero]

end Route04.Mobility
end

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1
open Set Module Submodule OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators

/-- The projective bundle formula on supported homology for two
adjacent degrees. The auxiliary factor is an even projective space. -/
def H1 : Prop :=
  let B := fun n k (T : Set (HSpace n)) =>
    span ℚ {c : Chain (2*k) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*k) b=c}
  let S := fun n k (T : Set (HSpace n)) => B n k T ⊔
    span ℚ {c : Chain (2*k) (HSpace n) | ∃ Z ⊆ T, SmallSupport n k Z ∧ ChainIn Z c ∧ IsCycle c}
  let h := fun n k (T : Set (HSpace n)) => finrank ℚ ((S n k T).map (B n k T).mkQ)
  ∀ n p T, SmoothProj n (2*p+1) T → ∀ r ≤ p,
    let N := (n+1)*(2*r+1)-1
    let e : Fin (N+1) ≃ (Fin (n+1) × Fin (2*r+1)) := Fintype.equivOfCardEq (by
      simp only [N,Fintype.card_fin,Fintype.card_prod]
      exact Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega)))
    let Y := {u : HSpace N | ∃ x ∈ T, ∃ z : Fin (2*r+1) → ℂ, z≠0 ∧
      ∀ i j, u (i,j) = x ((e i).1,(e j).1) * projPt z ((e i).2,(e j).2)}
    SmoothProj N (2*(p+r)+1) Y ∧
    h N (p+r) Y = ∑ i ∈ Finset.range (2*r+1), h n (p+r-i) T ∧
    h N (p+r+1) Y = ∑ i ∈ Finset.range (2*r+1), h n (p+r+1-i) T

/-- A common bound for the span of images from hyperplanes in a
dense set. This asks about classes carried by those sections. -/
def H2 : Prop :=
  let B := fun n k (T : Set (HSpace n)) =>
    span ℚ {c : Chain (2*k) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*k) b=c}
  let S := fun n k (T : Set (HSpace n)) => B n k T ⊔
    span ℚ {c : Chain (2*k) (HSpace n) | ∃ Z ⊆ T, SmallSupport n k Z ∧ ChainIn Z c ∧ IsCycle c}
  let h := fun n k (T : Set (HSpace n)) => finrank ℚ ((S n k T).map (B n k T).mkQ)
  let H := fun n (l : Fin (n+1) → ℂ) => {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x ∧
    ∑ i, l i * z i=0}
  let G := fun n p (T : Set (HSpace n)) (l : Fin (n+1) → ℂ) =>
    span ℚ {c : Chain (2*p) (HSpace n) |
      ∃ Z ⊆ T ∩ H n l, SmallSupport n p Z ∧ ChainIn Z c ∧ IsCycle c}
  ∀ n p T, SmoothProj n (2*p+1) T →
    ∃ D : Set (Fin (n+1) → ℂ), Dense D ∧
      finrank ℚ ((⨆ l ∈ D, G n p T l).map (B n p T).mkQ) ≤ h n (p+1) T

/-- Hyperplane mobility. For each supported cycle there is a nonempty
open set of hyperplanes on which it has a supported representative. -/
def H3 : Prop :=
  let B := fun n k (T : Set (HSpace n)) =>
    span ℚ {c : Chain (2*k) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*k) b=c}
  let H := fun n (l : Fin (n+1) → ℂ) => {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x ∧
    ∑ i, l i * z i=0}
  let G := fun n p (T : Set (HSpace n)) (l : Fin (n+1) → ℂ) =>
    span ℚ {c : Chain (2*p) (HSpace n) |
      ∃ Z ⊆ T ∩ H n l, SmallSupport n p Z ∧ ChainIn Z c ∧ IsCycle c}
  ∀ n p T, SmoothProj n (2*p+1) T → ∀ Z ⊆ T, SmallSupport n p Z →
    ∀ c : Chain (2*p) (HSpace n), ChainIn Z c → IsCycle c →
      ∃ U : Set (Fin (n+1) → ℂ), IsOpen U ∧ U.Nonempty ∧
        ∀ l∈U, ∃ b∈G n p T l, c-b∈B n p T

/-- Comparison with the supported part of a polarized Lefschetz space,
including the registered first and last face evaluation. -/
def H4 : Prop :=
  ∀ n p T, SmoothProj n (2*p+1) T →
  let B := fun k => span ℚ {x : Chain (2*k) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*k) b=x}
  let S := fun k => B k ⊔ span ℚ {x : Chain (2*k) (HSpace n) |
    ∃ Z ⊆ T, SmallSupport n k Z ∧ ChainIn Z x ∧ IsCycle x}
  let W := span ℚ {x : Chain (2*(p+1)) (HSpace n) | ChainIn T x ∧ IsSmoothChain x ∧ IsCycle x ∧
    ∀ η, OffDiagonalTest T (2*p+1) (p+1) η → period η x=0}
  let b := 2*p
  let d := 2*(p+1)
  let face := fun j (u : Fin (j+1) → Fin (d+b+1)) =>
    (⟨_root_.stdSimplex.map u,_root_.stdSimplex.continuous_map u⟩ : C(BarySimplex j,BarySimplex (d+b)))
  let i := face b (fun i => ⟨i.val,by omega⟩)
  let j := face d (fun i => ⟨b+i.val,by omega⟩)
  ∀ a : Chain (d+b) (HSpace n), ChainIn T a → IsCycle a →
    (¬ ∃ b', ChainIn T b' ∧ boundary (d+b) b'=a) →
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E)
      (f : ∀ k, Chain (2*k) (HSpace n) →ₗ[ℚ] E) (L : Module.End ℚ E) (P : E →ₗ[ℚ] Dual ℚ E),
    let A := fun k => (S k).map (f k)
    (∀ k, (f k).ker ⊓ S k=B k ∧ Module.Finite ℚ (A k)) ∧
    (∀ k, (A (k+1)).map L ≤ A k) ∧ (∀ v∈A (2*p+1), (L^(2*p+2)) v=0) ∧
    (∀ x y, P (L x) y=P x (L y)) ∧
    (∀ r ≤ p, ∀ x∈A (p+r+1), (L^(2*r+1)) x=0 → x=0) ∧
    (∀ r ≤ p, ∀ x∈A (p+r+1), (L^(2*r+2)) x=0 →
      P ((L^r) x) ((L^(r+1)) x)=0 → x=0) ∧
    ∀ u∈A (p+1), ∃ q : Dual ℚ (Chain (2*p) (HSpace n)), B p ≤ q.ker ∧
      (∀ v∈S p, q v=P u (f p v)) ∧
      Finsupp.linearCombination ℚ (fun s : Simplex (d+b) (HSpace n) =>
        Finsupp.single (s.comp j) (q (Finsupp.single (s.comp i) 1))) a ∈ (W ⊓ S (p+1)) ⊔ B (p+1)

section
set_option maxHeartbeats 2000000 in
lemma middle (spread : H2) (move : H3) :
  let B := fun n k (T : Set (HSpace n)) =>
    span ℚ {c : Chain (2*k) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*k) b=c}
  let S := fun n k (T : Set (HSpace n)) => B n k T ⊔
    span ℚ {c : Chain (2*k) (HSpace n) | ∃ Z ⊆ T, SmallSupport n k Z ∧ ChainIn Z c ∧ IsCycle c}
  let h := fun n k (T : Set (HSpace n)) => finrank ℚ ((S n k T).map (B n k T).mkQ)
  ∀ n p T, SmoothProj n (2*p+1) T → h n p T ≤ h n (p+1) T := by
  intro B S h n p T sm
  let H := fun n (l : Fin (n+1) → ℂ) => {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x ∧
    ∑ i, l i * z i=0}
  let G := fun n p (T : Set (HSpace n)) (l : Fin (n+1) → ℂ) =>
    span ℚ {c : Chain (2*p) (HSpace n) |
      ∃ Z ⊆ T ∩ H n l, SmallSupport n p Z ∧ ChainIn Z c ∧ IsCycle c}
  obtain ⟨D,d,g⟩ := spread n p T sm
  let A := ⨆ l∈D, G n p T l
  have sub : A ≤ S n p T := by
    apply iSup_le
    intro l
    apply iSup_le
    intro _
    refine le_sup_of_le_right (span_le.mpr ?_)
    rintro c ⟨Z,u,b,i,z⟩
    exact Submodule.subset_span ⟨Z,fun x a => (u a).1,b,i,z⟩
  have cover : S n p T ≤ B n p T ⊔ A := by
    refine sup_le le_sup_left (span_le.mpr ?_)
    rintro c ⟨Z,u,b,i,z⟩
    obtain ⟨V,o,w,m⟩ := move n p T sm Z u b c i z
    obtain ⟨l,t,k⟩ := d.inter_open_nonempty V o w
    obtain ⟨a,e,f⟩ := m l t
    have l₀ : G n p T l ≤ A := le_iSup₂ (f:=fun l (_ : l∈D) => G n p T l) l k
    exact Submodule.mem_sup.mpr ⟨c-a,f,a,l₀ e,sub_add_cancel _ _⟩
  have eq : (S n p T).map (B n p T).mkQ=A.map (B n p T).mkQ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr ?_) (Submodule.map_mono sub)
    rw [Submodule.comap_map_mkQ]
    exact cover
  unfold h
  rw [eq]
  exact g
end

set_option maxHeartbeats 4800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1.H2 := by
  intro h₁ h₂ h₃ h₄ n p T sm V U a i z o v t nz
  let B := fun k => span ℚ {x : Chain (2*k) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*k) b=x}
  let S := fun k => B k ⊔ span ℚ {x : Chain (2*k) (HSpace n) |
    ∃ Z ⊆ T, SmallSupport n k Z ∧ ChainIn Z x ∧ IsCycle x}
  let h := fun k => finrank ℚ ((S k).map (B k).mkQ)
  have inequality (r : ℕ) (hr : r ≤ p) : h (p-r) ≤ h (p+r+1) := by
    obtain ⟨b,g,w⟩ := h₁ n p T sm r hr
    have bound := middle h₂ h₃ _ (p+r) _ b
    exact Route04.Mobility.window h p r hr (g.ge.trans (bound.trans w.le))
  obtain ⟨E,c,m,f,L,P,e,b,q,l,g,u,j⟩ := h₄ n p T sm a i z o
  let A := fun k => (S k).map (f k)
  have eq (k) : finrank ℚ (A k)=h k := Route04.Mobility.ranks _ _ _ (e k).1
  have w (r : ℕ) (hr : r ≤ p) : finrank ℚ (A (p-r)) ≤ finrank ℚ (A (p+r+1)) := by
    rw [eq,eq]
    exact inequality _ hr
  have i₀ : v∈S p := t
  have nonzero : f p v ≠ 0 := by
    intro a₀
    apply nz
    change v∈B p
    have ce : (f p).ker ⊓ S p=B p := (e p).1
    rw [← ce]
    exact ⟨LinearMap.mem_ker.mpr a₀,i₀⟩
  obtain ⟨x,x₀,y⟩ := Route04.Mobility.detects p A L P (fun k => (e k).2) b q l g u w
    (f p v) (Submodule.mem_map_of_mem i₀) nonzero
  obtain ⟨r,k,s,d⟩ := j x x₀
  exact ⟨r,k,fun h => y ((s v i₀).symm.trans h),d⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1
