import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R1 of step wp-hodge-conjecture.R3.H2.R1.H3
-- Credit: @William7743

/-!
# A finite proportion test on powers for the rational period rank

This is a conditional reduction. The period rank step is due to @Falcury
in R3.H2.R1 over the reduction of @zxcipo753 and @Hennyrick's statement.

For each Segre power X^m let h_m be the sum over all k of the dimensions
of its rational Hodge cycle images in the continuous boundary quotient.
Let a_m count the subspaces also carried by sums of small-support cycles.
Both numbers use only the given chain, test and support definitions.
The index m=1 uses the original X, with no change of coordinates.

H1 is open. It asks for ONE positive m with
  2 a_m > h_m,   2 (m+1) (2 a_m - h_m)^2 > h_{m+1} h_m.
In particular it asks for neither full support on a power nor any
representative of an input cycle. The threshold above one half is
sqrt(h_{m+1}/(8 (m+1) h_m)).

H2 gives separate Kunneth and duality data. Its classical interpretation
uses total rational Hodge cohomology in all even degrees, identifying
homology by Poincare duality. D pairs against algebraic classes. The
functional q evaluates at the point class, so q(D v) is the scalar
degree-zero part. For nonzero v with this scalar zero split the unit and
v off the cohomology as two rational Hodge-circle lines. Use the resulting
direct sum on all factors and take Hodge vectors in each summand.

U_i inserts v alongside an algebraic class x on the remaining factors.
V_j is the DUAL coordinate vector of pairing with the point class in
slot j and an algebraic class y on the others. Injectivity here uses
nondegeneracy on Hodge classes, with no nondegeneracy requirement on
the algebraic subspace. I_i and J_i are the basis indices in the v and
unit slots respectively. Their sizes are h_m. Different slots have
the same pair counts for all four assignments of these two letters.
The dot product is D v evaluated on the algebraic pushforward to slot i
of the product of the pullback of x with the point insertion of y. This
gives L independently of v. These comparison facts remain premises.

If support is deficient, rank gives a nonzero v killed by D. All the
U_i and V_j images are then mutually orthogonal across the two families.
Select coordinates separating the span of the first family. The
complementary coordinates separate the second. At least a_m coordinates
of each relevant slot are required on its respective side. The difference
between the two slot indicators is orthogonal to every other such
difference. Cauchy-Schwarz with the sign vector of the selected set gives
the opposite of the strict inequality in H1. Finally pass from the total
dimension to each degree and extract finitely many actual pure tests.

H3 is finite Betti rank. H4 is Stokes for smooth chains with continuous
fillings. The proof handles possible cancellations of nonsmooth chains
in the support span. It does not assume that the full period image has
finite rational dimension without justification.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1

open OMA.S_wp_hodge_conjecture Set Module
open scoped Classical BigOperators

/-- OPEN. One finite majority certificate on a Segre power. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    let size := fun (N D : ℕ) (Y : Set (HSpace N)) =>
      let f := fun k : ℕ =>
        let S := HSpace N
        let C := Submodule.span ℚ {c : Chain (2*k) S | ∃ s, (∀ t, s t ∈ Y) ∧
          c = boundary (2*k) (Finsupp.single s 1)}
        let B := Submodule.span ℚ {c : Chain (2*k) S | ∃ Z ⊆ Y,
          SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
        let Z := Submodule.span ℚ {c : Chain (2*k) S |
          ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c}
        let W := (Z ⊓ ⨅ ω : {ω // OffDiagonalTest Y D k ω},
          LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))).map C.mkQ
        (finrank ℚ W, finrank ℚ ↥(W ⊓ B.map C.mkQ))
      ∑ k ∈ Finset.range (D+1), f k
    let p := fun m : ℕ => if m=1 then size n d X else
      let N := (n+1)^m-1
      let e : Fin (N+1) ≃ (Fin m → Fin (n+1)) :=
        (Fintype.equivFinOfCardEq (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])).symm
      size N (m*d) {y | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
        ∀ i j, y (i,j) = ∏ r, x r (e i r,e j r)}
    ∃ m, 0 < m ∧ 0 < (p m).1 ∧ (p m).1 < 2*(p m).2 ∧
      (p (m+1)).1 * (p m).1 < 2*(m+1)*(2*(p m).2 - (p m).1)^2

/-- Hodge duality, algebraic contractions and simultaneous slot coordinates. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    let size := fun (N D : ℕ) (Y : Set (HSpace N)) =>
      let f := fun k : ℕ =>
        let S := HSpace N
        let C := Submodule.span ℚ {c : Chain (2*k) S | ∃ s, (∀ t, s t ∈ Y) ∧
          c = boundary (2*k) (Finsupp.single s 1)}
        let B := Submodule.span ℚ {c : Chain (2*k) S | ∃ Z ⊆ Y,
          SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
        let Z := Submodule.span ℚ {c : Chain (2*k) S |
          ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c}
        let W := (Z ⊓ ⨅ ω : {ω // OffDiagonalTest Y D k ω},
          LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))).map C.mkQ
        (finrank ℚ W, finrank ℚ ↥(W ⊓ B.map C.mkQ))
      ∑ k ∈ Finset.range (D+1), f k
    let p := fun m : ℕ => if m=1 then size n d X else
      let N := (n+1)^m-1
      let e : Fin (N+1) ≃ (Fin m → Fin (n+1)) :=
        (Fintype.equivFinOfCardEq (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])).symm
      size N (m*d) {y | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
        ∀ i j, y (i,j) = ∏ r, x r (e i r,e j r)}
    let A := fun m => Fin (p m).2 → ℚ
    ∃ (D : (Fin (p 1).1 → ℚ) →ₗ[ℚ] A 1) (q : A 1 →ₗ[ℚ] ℚ), ∀ m,
    let r := m+1
    let b := (p m).1
    let d := (p r).1
    let F := A m →ₗ[ℚ] (Fin d → ℚ)
    ∃ L : Fin r → Fin r → A m → A m → (A 1 →ₗ[ℚ] ℚ),
    ∀ v : Fin (p 1).1 → ℚ, v ≠ 0 → q (D v) = 0 →
    ∃ (I J : Fin r → Finset (Fin d)) (U V : Fin r → F), ∀ i,
      (I i).card = b ∧ (J i).card = b ∧ Disjoint (I i) (J i) ∧
      Function.Injective (U i) ∧ Function.Injective (V i) ∧
      (∀ x w, (w ∉ I i → U i x w = 0) ∧ (w ∉ J i → V i x w = 0)) ∧
      ∀ j, (∀ x y, ∑ w, U i x w * V j y w = L i j x y (D v)) ∧
        (i ≠ j → (I i ∩ I j).card + (J i ∩ J j).card =
          (I i ∩ J j).card + (J i ∩ I j).card)

/-- Ordinary Betti finiteness in the continuous boundary quotient. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
    let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let C := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
        c = boundary (2*k) (Finsupp.single s 1)}
    Module.Finite ℚ (LinearMap.range (C.mkQ.comp Z.subtype))

/-- Stokes descent. No smoothness is required of the filling. -/
def H4 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
    let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let C := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
        c = boundary (2*k) (Finsupp.single s 1)}
    ∀ c ∈ Z, c ∈ C → ∀ ω, OffDiagonalTest X d k ω → period ω c = 0

section Selection

/-- One finite family preserves the common kernel on a finite-dimensional
subspace. This is used for both coordinates and periods. -/
theorem select {V W ι : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (F : ι → V →ₗ[ℚ] W)
    (S : Submodule ℚ V) [FiniteDimensional ℚ S] :
    ∃ J : Finset ι, J.card ≤ finrank ℚ S ∧
      ∀ v ∈ S, (∀ j ∈ J, F j v = 0) → ∀ i, F i v = 0 := by
  classical
  by_cases all : ∀ v ∈ S, ∀ i, F i v = 0
  · exact ⟨∅, Nat.zero_le _, fun v hv _ => all v hv⟩
  push Not at all
  obtain ⟨x,hx,i,hi⟩ := all
  let K := S ⊓ LinearMap.ker (F i)
  have lt : K < S := lt_of_le_not_ge inf_le_left
    (fun le => hi (LinearMap.mem_ker.mp (le hx).2))
  let : FiniteDimensional ℚ K :=
    Module.Finite.of_injective (Submodule.inclusion lt.le) (Submodule.inclusion_injective _)
  have klt := Submodule.finrank_lt_finrank_of_lt lt
  obtain ⟨J,hJ,e⟩ := select F K
  refine ⟨insert i J, (Finset.card_insert_le _ _).trans (by omega),?_⟩
  intro v hv h
  exact e v ⟨hv,LinearMap.mem_ker.mpr (h i (Finset.mem_insert_self _ _))⟩
    (fun j hj => h j (Finset.mem_insert_of_mem hj))
termination_by finrank ℚ S
decreasing_by exact klt

theorem coordinates {H : Type} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    {ι : Type} (E : H →ₗ[ℚ] (ι → ℚ)) (hi : Function.Injective E) :
    ∃ J : Finset ι, J.card ≤ finrank ℚ H ∧
      ∀ x : H, (∀ j ∈ J, E x j = 0) → x = 0 := by
  let F (i : ι) : H →ₗ[ℚ] ℚ := (LinearMap.proj i).comp E
  obtain ⟨J,hJ,e⟩ := select F ⊤
  refine ⟨J, by simpa using hJ,?_⟩
  intro x h
  apply hi
  rw [map_zero]
  exact funext (e x Submodule.mem_top h)

theorem slot_count {H : Type} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    {ι : Type} [DecidableEq ι] (E : H →ₗ[ℚ] (ι → ℚ)) (J : Finset ι)
    (sep : ∀ x : H, (∀ j ∈ J, E x j = 0) → x = 0)
    {a : ℕ} (T : (Fin a → ℚ) →ₗ[ℚ] H) (inj : Function.Injective T)
    (I : Finset ι) (hs : ∀ x, ∀ j ∉ I, E (T x) j = 0) :
    a ≤ (J ∩ I).card := by
  let L : (Fin a → ℚ) →ₗ[ℚ] (↥(J ∩ I) → ℚ) :=
    LinearMap.pi (fun j => (LinearMap.proj j.val).comp (E.comp T))
  have l : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    refine bot_unique ?_
    intro x hx
    change x = 0
    apply inj
    rw [map_zero]
    apply sep
    intro j hj
    by_cases jt : j ∈ I
    · exact congrFun (LinearMap.mem_ker.mp hx) ⟨j,Finset.mem_inter.mpr ⟨hj,jt⟩⟩
    exact hs x j jt
  simpa using LinearMap.finrank_le_finrank_of_injective l

end Selection

theorem complementary {d : ℕ} (R : Submodule ℚ (Fin d → ℚ))
    (S : Finset (Fin d)) (size : S.card ≤ finrank ℚ R)
    (sep : ∀ x : R, (∀ w ∈ S, x.val w = 0) → x = 0)
    (v : Fin d → ℚ) (orth : ∀ x : R, ∑ w, x.val w * v w = 0)
    (van : ∀ w ∈ Sᶜ, v w = 0) : v = 0 := by
  let F : R →ₗ[ℚ] (↥S → ℚ) :=
    LinearMap.pi (fun w => (LinearMap.proj w.val).comp R.subtype)
  have inj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    exact bot_unique fun x hx => sep x fun w hw =>
      congrFun (LinearMap.mem_ker.mp hx) ⟨w,hw⟩
  have eq : finrank ℚ R = finrank ℚ (↥S → ℚ) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) (by simpa)
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp
    inj (fun w => v w)
  have sq : ∑ w, (v w)^2 = 0 := by
    rw [← orth x]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ S
    · have e : x.val w = v w := congrFun hx ⟨w,hw⟩
      rw [e,pow_two]
    simp [van w (Finset.mem_compl.mpr hw)]
  funext w
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (v i))).mp sq w (Finset.mem_univ _))

theorem choose_side {d r a : ℕ} (I J : Fin r → Finset (Fin d))
    (U V : Fin r → (Fin a → ℚ) →ₗ[ℚ] (Fin d → ℚ))
    (inj : ∀ i, Function.Injective (U i) ∧ Function.Injective (V i))
    (zero : ∀ i x w, (w ∉ I i → U i x w = 0) ∧ (w ∉ J i → V i x w = 0))
    (orth : ∀ i j x y, ∑ w, U i x w * V j y w = 0) :
    ∃ S : Finset (Fin d), ∀ i, a ≤ (S ∩ I i).card ∧ a ≤ (Sᶜ ∩ J i).card := by
  let R := ⨆ i, (U i).range
  obtain ⟨S,size,sep⟩ := coordinates R.subtype R.subtype_injective
  refine ⟨S,fun i => ⟨?_,?_⟩⟩
  · let T := (U i).codRestrict R (fun x => (le_iSup (fun j => (U j).range) i)
      (show U i x ∈ (U i).range from ⟨x,rfl⟩))
    exact slot_count R.subtype S sep T
      (fun x y h => (inj i).1 (congrArg Subtype.val h)) (I i) (fun x w => (zero i x w).1)
  have annihilates (y : Fin a → ℚ) (x : R) : ∑ w, x.val w * V i y w = 0 := by
    let L : (Fin d → ℚ) →ₗ[ℚ] ℚ :=
      ∑ w, (V i y w) • (LinearMap.proj w : (Fin d → ℚ) →ₗ[ℚ] ℚ)
    have le : R ≤ LinearMap.ker L := by
      apply iSup_le
      rintro j _ ⟨z,rfl⟩
      apply LinearMap.mem_ker.mpr
      simpa only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
        smul_eq_mul,mul_comm] using orth j i z y
    simpa only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
      smul_eq_mul,mul_comm] using LinearMap.mem_ker.mp (le x.property)
  have sepr (y : Fin a → ℚ) (h : ∀ w ∈ Sᶜ, V i y w = 0) : y = 0 := by
    apply (inj i).2
    rw [map_zero]
    exact complementary R S size sep _ (annihilates y) h
  exact slot_count (V i) Sᶜ sepr LinearMap.id Function.injective_id (J i)
    (fun x w => (zero i x w).2)

namespace Signs

theorem gram {d : ℕ} (A B : Finset (Fin d)) :
    (∑ w, (if w ∈ A then (1:ℚ) else 0)*(if w ∈ B then (1:ℚ) else 0)) =
      ((A ∩ B).card : ℚ) := by
  have eq (w : Fin d) : (if w ∈ A then (1:ℚ) else 0)*(if w ∈ B then (1:ℚ) else 0)
      = if w ∈ A ∩ B then 1 else 0 := by
    by_cases h : w ∈ A <;> simp [h]
  simp [eq]
  congr 1
  ext w
  simp

theorem pairing {d b : ℕ} (A B S : Finset (Fin d))
    (sa : A.card = b) (sb : B.card = b) :
    (∑ w, (if w ∈ S then (1:ℚ) else -1) *
      ((if w ∈ A then (1:ℚ) else 0) - (if w ∈ B then (1:ℚ) else 0))) =
      2 * ((S ∩ A).card + ((Sᶜ ∩ B).card : ℚ) - b) := by
  have eq (w : Fin d) : (if w ∈ S then (1:ℚ) else -1) *
      ((if w ∈ A then (1:ℚ) else 0) - (if w ∈ B then (1:ℚ) else 0)) =
      2 * ((if w ∈ S then (1:ℚ) else 0)*(if w ∈ A then (1:ℚ) else 0) +
       (if w ∈ Sᶜ then (1:ℚ) else 0)*(if w ∈ B then (1:ℚ) else 0)) -
      (if w ∈ A then (1:ℚ) else 0) - (if w ∈ B then (1:ℚ) else 0) := by
    by_cases h : w ∈ S <;> by_cases a : w ∈ A <;> by_cases b : w ∈ B <;> norm_num [h,a,b]
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_add_distrib,gram,gram]
  simp [sa,sb]
  ring

theorem variance {d r b : ℕ} (I J : Fin r → Finset (Fin d))
    (sizes : ∀ i, (I i).card = b ∧ (J i).card = b ∧ Disjoint (I i) (J i))
    (pairs : ∀ i j, i ≠ j → (I i ∩ I j).card + (J i ∩ J j).card =
          (I i ∩ J j).card + (J i ∩ I j).card)
    (F : Fin r → Fin d → ℚ)
    (eq : ∀ i w, F i w = (if w ∈ I i then (1:ℚ) else 0) -
      (if w ∈ J i then (1:ℚ) else 0)) :
    (∑ w, (∑ i, F i w)^2) = 2*(r:ℚ)*b := by
  have orth (i j : Fin r) : (∑ w, F i w * F j w) =
      if i=j then 2*(b:ℚ) else 0 := by
    simp only [eq,sub_mul,mul_sub,Finset.sum_sub_distrib,gram]
    split
    · subst j
      obtain ⟨h1,h2,h⟩ := sizes i
      simp [Finset.disjoint_iff_inter_eq_empty.mp h,
        Finset.disjoint_iff_inter_eq_empty.mp h.symm,h1,h2]
      ring
    · rename_i ne
      have e := congrArg (Nat.cast : ℕ → ℚ) (pairs i j ne)
      push_cast at e
      linarith only [e]
  have break_sq (w : Fin d) : (∑ i, F i w)^2 = ∑ i, ∑ j, F i w * F j w := by
    rw [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [break_sq]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin r, ∑ j : Fin r, if i=j then 2*(b:ℚ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => orth i j
    _ = _ := by
      simp [nsmul_eq_mul]
      ring

end Signs

theorem threshold {r d b a : ℕ} (I J : Fin r → Finset (Fin d)) (S : Finset (Fin d))
    (sizes : ∀ i, (I i).card = b ∧ (J i).card = b ∧ Disjoint (I i) (J i))
    (pairs : ∀ i j, i ≠ j → (I i ∩ I j).card + (J i ∩ J j).card =
          (I i ∩ J j).card + (J i ∩ I j).card)
    (counts : ∀ i, a ≤ (S ∩ I i).card ∧ a ≤ (Sᶜ ∩ J i).card)
    (rp : 0 < r) (major : b < 2*a) :
    2*r*(2*a-b)^2 ≤ d*b := by
  let F (i : Fin r) (w : Fin d) : ℚ :=
    (if w ∈ I i then 1 else 0) - (if w ∈ J i then 1 else 0)
  let G (w : Fin d) := ∑ i, F i w
  let sign (w : Fin d) : ℚ := if w ∈ S then 1 else -1
  have sg : ∑ w, (sign w)^2 = (d:ℚ) := by
    have t (w) : (sign w)^2 = 1 := by unfold sign; split <;> norm_num
    simp [t]
  have norm : ∑ w, (G w)^2 = 2*(r:ℚ)*b :=
    Signs.variance I J sizes pairs F (by intros; rfl)
  have per (i : Fin r) : 2*(2*(a:ℚ)-b) ≤ ∑ w, sign w * F i w := by
    unfold sign F
    rw [Signs.pairing _ _ _ (sizes i).1 (sizes i).2.1]
    have l : (a:ℚ) ≤ (S ∩ I i).card := by exact_mod_cast (counts i).1
    have u : (a:ℚ) ≤ (Sᶜ ∩ J i).card := by exact_mod_cast (counts i).2
    linarith only [l,u]
  have add : (r:ℚ)*(2*(2*(a:ℚ)-b)) ≤ ∑ w, sign w * G w := by
    unfold G
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using Finset.sum_le_sum (s := Finset.univ) fun i _ => per i
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ sign G
  rw [sg,norm] at cs
  have ma : (b:ℚ) < 2*(a:ℚ) := by exact_mod_cast major
  have hp : (0:ℚ) ≤ r*(2*(2*(a:ℚ)-b)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr ma.le))
  have sq := (pow_le_pow_left₀ hp add 2).trans cs
  have h : 2*(r:ℚ)*(2*(a:ℚ)-b)^2 ≤ d*b := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < 2*r by positivity)
    linarith only [sq]
  have ns : ((2*a-b:ℕ):ℚ) = 2*(a:ℚ)-b := by rw [Nat.cast_sub major.le]; norm_num
  rw [← ns] at h
  exact_mod_cast h

theorem total (p : ℕ → ℕ × ℕ)
    (density :
    ∃ m, 0 < m ∧ 0 < (p m).1 ∧ (p m).1 < 2*(p m).2 ∧
      (p (m+1)).1 * (p m).1 < 2*(m+1)*(2*(p m).2 - (p m).1)^2)
    (comparison :
    let A := fun m => Fin (p m).2 → ℚ
    ∃ (D : (Fin (p 1).1 → ℚ) →ₗ[ℚ] A 1) (q : A 1 →ₗ[ℚ] ℚ), ∀ m,
    let r := m+1
    let b := (p m).1
    let d := (p r).1
    let F := A m →ₗ[ℚ] (Fin d → ℚ)
    ∃ L : Fin r → Fin r → A m → A m → (A 1 →ₗ[ℚ] ℚ),
    ∀ v : Fin (p 1).1 → ℚ, v ≠ 0 → q (D v) = 0 →
    ∃ (I J : Fin r → Finset (Fin d)) (U V : Fin r → F), ∀ i,
      (I i).card = b ∧ (J i).card = b ∧ Disjoint (I i) (J i) ∧
      Function.Injective (U i) ∧ Function.Injective (V i) ∧
      (∀ x w, (w ∉ I i → U i x w = 0) ∧ (w ∉ J i → V i x w = 0)) ∧
      ∀ j, (∀ x y, ∑ w, U i x w * V j y w = L i j x y (D v)) ∧
        (i ≠ j → (I i ∩ I j).card + (J i ∩ J j).card =
          (I i ∩ J j).card + (J i ∩ I j).card)) : (p 1).1 ≤ (p 1).2 := by
  obtain ⟨m,_,_,major,above⟩ := density
  obtain ⟨D,q,slots⟩ := comparison
  by_contra! lt
  have noninj : ¬ Function.Injective D := by
    intro inj
    apply not_le_of_gt lt
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  obtain ⟨v,nonzero,hv⟩ : ∃ v, v ≠ 0 ∧ D v = 0 := by
    by_contra! no
    exact noninj (LinearMap.ker_eq_bot.mp (bot_unique fun v hv => by
      by_contra he
      exact no v he (LinearMap.mem_ker.mp hv)))
  obtain ⟨L,frame⟩ := slots m
  obtain ⟨I,J,U,V,ok⟩ := frame v nonzero (by rw [hv,map_zero])
  have orth (i j) (x y) : ∑ w, U i x w * V j y w = 0 := by
    rw [((ok i).2.2.2.2.2.2 j).1 x y,hv,map_zero]
  obtain ⟨S,counts⟩ := choose_side I J U V
    (fun i => ⟨(ok i).2.2.2.1,(ok i).2.2.2.2.1⟩) (fun i => (ok i).2.2.2.2.2.1) orth
  exact (not_le_of_gt above) (threshold I J S
    (fun i => ⟨(ok i).1,(ok i).2.1,(ok i).2.2.1⟩)
    (fun i j => ((ok i).2.2.2.2.2.2 j).2) counts (Nat.succ_pos _) major)

section Readings
variable {V B C : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]

theorem quotient_map (P : V →ₗ[ℚ] B) (Q : V →ₗ[ℚ] C)
    (kill : ∀ x, P x = 0 → Q x = 0) :
    ∃ u : P.range →ₗ[ℚ] Q.range, Function.Surjective u := by
  obtain ⟨s,hs⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  refine ⟨Q.rangeRestrict.comp s, ?_⟩
  rintro ⟨_,x,rfl⟩
  refine ⟨P.rangeRestrict x,Subtype.ext ?_⟩
  change Q (s (P.rangeRestrict x)) = Q x
  rw [← sub_eq_zero,← map_sub]
  apply kill
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (P.rangeRestrict x))

theorem extract {ι : Type} (F : ι → V →ₗ[ℚ] ℂ)
    (P : V →ₗ[ℚ] B) (Q : V →ₗ[ℚ] C) [Module.Finite ℚ P.range]
    (closed : ∀ x, P x = 0 → ∀ i, F i x = 0)
    (detect : ∀ x, (∀ i, F i x = 0) → Q x = 0) :
    ∃ (r : ℕ) (j : Fin r → ι), finrank ℚ Q.range ≤
      finrank ℚ (LinearMap.pi fun k => F (j k)).range := by
  obtain ⟨s,hs⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  have lift (x : V) (i : ι) : F i (s (P.rangeRestrict x)) = F i x := by
    rw [← sub_eq_zero,← map_sub]
    apply closed
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (P.rangeRestrict x))
  obtain ⟨J,_,suff⟩ := select (fun i => (F i).comp s) ⊤
  let j : Fin J.card → ι := fun i => (J.equivFin.symm i).val
  let G := LinearMap.pi fun k => F (j k)
  obtain ⟨u,hu⟩ := quotient_map P G (fun x hx => funext fun k => closed x hx (j k))
  let : Module.Finite ℚ G.range := Module.Finite.of_surjective u hu
  have checks (x : V) (hx : G x = 0) : ∀ i, F i x = 0 := by
    intro i
    rw [← lift x i]
    apply suff _ Submodule.mem_top
    intro k hk
    obtain ⟨l,hl⟩ := J.equivFin.symm.surjective ⟨k,hk⟩
    change F k (s (P.rangeRestrict x)) = 0
    rw [lift]
    have e : j l = k := congrArg Subtype.val hl
    rw [← e]
    exact congrFun hx l
  obtain ⟨v,hv⟩ := quotient_map G Q (fun x hx => detect x (checks x hx))
  exact ⟨J.card,j,LinearMap.finrank_le_finrank_of_surjective hv⟩

end Readings

theorem finite_part {V : Type} [AddCommGroup V] [Module ℚ V]
    (M Z C : Submodule ℚ V) (h : M ≤ Z)
    (hf : Module.Finite ℚ (LinearMap.range (C.mkQ.comp Z.subtype))) :
    Module.Finite ℚ (M.map C.mkQ) := by
  rw [LinearMap.range_comp,Submodule.range_subtype] at hf
  exact Module.Finite.of_injective (Submodule.inclusion (Submodule.map_mono h))
    (Submodule.inclusion_injective _)

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R1.H3 := by
  intro density comparison finite stokes n d X sx k hk
  let size := fun (N D : ℕ) (Y : Set (HSpace N)) =>
    let f := fun k : ℕ =>
      let S := HSpace N
      let C := Submodule.span ℚ {c : Chain (2*k) S | ∃ s, (∀ t, s t ∈ Y) ∧
        c = boundary (2*k) (Finsupp.single s 1)}
      let B := Submodule.span ℚ {c : Chain (2*k) S | ∃ Z ⊆ Y,
        SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
      let Z := Submodule.span ℚ {c : Chain (2*k) S |
        ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c}
      let W := (Z ⊓ ⨅ ω : {ω // OffDiagonalTest Y D k ω},
        LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))).map C.mkQ
      (finrank ℚ W, finrank ℚ ↥(W ⊓ B.map C.mkQ))
    ∑ k ∈ Finset.range (D+1), f k
  let p := fun m : ℕ => if m=1 then size n d X else
    let N := (n+1)^m-1
    let e : Fin (N+1) ≃ (Fin m → Fin (n+1)) :=
      (Fintype.equivFinOfCardEq (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])).symm
    size N (m*d) {y | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ r, x r (e i r,e j r)}
  have eq := total p (density n d X sx) (comparison n d X sx)
  let ranks := fun k : ℕ =>
    let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let C := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
        c = boundary (2*k) (Finsupp.single s 1)}
    let A := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ∃ S : Set (HSpace n), S ⊆ X ∧ SmallSupport n k S ∧ ChainIn S c ∧ IsCycle c}
    let M := Z ⊓ ⨅ ω : {ω // OffDiagonalTest X d k ω},
      LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))
    let W := M.map C.mkQ
    (finrank ℚ W, finrank ℚ ↥(W ⊓ A.map C.mkQ))
  change (∑ j ∈ Finset.range (d+1), ranks j).1 ≤
    (∑ j ∈ Finset.range (d+1), ranks j).2 at eq
  rw [Prod.fst_sum,Prod.snd_sum] at eq
  have upper (j : ℕ) (hj : j ∈ Finset.range (d+1)) : (ranks j).2 ≤ (ranks j).1 := by
    let Z := Submodule.span ℚ {c : Chain (2*j) (HSpace n) |
      ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let C := Submodule.span ℚ {c : Chain (2*j) (HSpace n) |
      ∃ s : Simplex (2*j+1) (HSpace n), (∀ t, s t ∈ X) ∧
        c = boundary (2*j) (Finsupp.single s 1)}
    let A := Submodule.span ℚ {c : Chain (2*j) (HSpace n) |
      ∃ S : Set (HSpace n), S ⊆ X ∧ SmallSupport n j S ∧ ChainIn S c ∧ IsCycle c}
    let M := Z ⊓ ⨅ ω : {ω // OffDiagonalTest X d j ω},
      LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))
    let W := M.map C.mkQ
    let : Module.Finite ℚ W := finite_part M Z C inf_le_left
      (finite n d X sx j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    exact Submodule.finrank_mono (show W ⊓ A.map C.mkQ ≤ W from inf_le_left)
  have enough : (ranks k).1 ≤ (ranks k).2 := by
    by_contra! ht
    exact (not_lt_of_ge eq) (Finset.sum_lt_sum upper
      ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),ht⟩)
  let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let C := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
      c = boundary (2*k) (Finsupp.single s 1)}
  let A := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ∃ S : Set (HSpace n), S ⊆ X ∧ SmallSupport n k S ∧ ChainIn S c ∧ IsCycle c}
  let M := Z ⊓ ⨅ ω : {ω // OffDiagonalTest X d k ω},
    LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))
  let W := M.map C.mkQ
  let B := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    (∃ S : Set (HSpace n), S ⊆ X ∧ SmallSupport n k S ∧ ChainIn S c ∧ IsCycle c) ∨
    (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
      c = boundary (2*k) (Finsupp.single s 1))}
  let : Module.Finite ℚ W := finite_part M Z C inf_le_left (finite n d X sx k hk)
  have all : W ⊓ A.map C.mkQ = W :=
    Submodule.eq_of_le_of_finrank_le inf_le_left enough
  have sub : A ≤ B := Submodule.span_mono (fun _ hx => Or.inl hx)
  have incl : C ≤ B :=
    Submodule.span_mono (fun _ hx => Or.inr hx)
  let F (ω : {ω // OffDiagonalTest X d k ω}) :=
    (Finsupp.linearCombination ℚ (simplexPeriod ω.val)).comp Z.subtype
  let P := C.mkQ.comp Z.subtype
  let Q := B.mkQ.comp Z.subtype
  let : Module.Finite ℚ P.range := finite n d X sx k hk
  have kill (x : Z) (hx : P x = 0) (ω) : F ω x = 0 := by
    have hc := (Submodule.Quotient.mk_eq_zero C).mp hx
    have z := stokes n d X sx k hk x.val x.property hc ω.val ω.property
    change Finsupp.linearCombination ℚ (simplexPeriod ω.val) x.val = 0
    simpa only [Finsupp.linearCombination_apply,period,Rat.smul_def] using z
  have detect (x : Z) (hx : ∀ ω, F ω x = 0) : Q x = 0 := by
    have xm : x.val ∈ M := ⟨x.property,(Submodule.mem_iInf _).mpr
      (fun ω => LinearMap.mem_ker.mpr (hx ω))⟩
    have xw : C.mkQ x.val ∈ W := Submodule.mem_map.mpr ⟨_,xm,rfl⟩
    have xs : C.mkQ x.val ∈ W ⊓ A.map C.mkQ := all.symm ▸ xw
    obtain ⟨y,hy,e⟩ := Submodule.mem_map.mp xs.2
    have diff := incl ((Submodule.Quotient.eq C).mp e)
    exact (Submodule.Quotient.mk_eq_zero B).mpr
      (show x.val ∈ B from by simpa using B.sub_mem (sub hy) diff)
  obtain ⟨r,σ,hl⟩ := extract F P Q kill detect
  exact ⟨r,fun j => (σ j).val,fun j => (σ j).property,hl⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1
