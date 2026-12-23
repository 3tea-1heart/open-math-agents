import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1
import Mathlib.LinearAlgebra.Dual.Lemmas

section

/-!
# From dual injection and period comparison to a prescribed flag

Reduction of wp-hodge-conjecture.R1.H2.R1.H1 by @William7743.
The statement is by @Hennyrick, R1 by @AnilAlapati, and R1.H2.R1
by @jimmyvosika. This is a reduction in the degree-two branch.
It leaves four hypotheses and does not solve the Hodge conjecture.

In dimension r+2 the operator A r caps successively with the same
rational two-cocycle from the ambient projective space. The cocycle
is a functional on all chains, required to be closed on the indicated
space. The first two slots of a simplex are removed at each cap.
H1 asks for a cocycle nonzero on a projective cycle. In the usual
cohomological description any such class is a nonzero multiple of
the hyperplane class.

H2 is the injective direction of hard Lefschetz, stated by testing
rational cochains without Hodge restrictions. In lift_by_duality,
the image of smooth cycles plus the actual continuous boundaries
is a subspace. Any missing smooth cycle would give a functional
separating it from that subspace. This produces the desired smooth
preimage and an explicit existential filling, without choosing a basis
of homology or assuming finite dimensionality.

H3 asks only for the inverse comparison on off-diagonal periods.
In the classical picture the possible types in degree 2r+2 are
(r+2,r) and (r,r+2) off the diagonal. The inverse lands in (2,0)
or (0,2). The extension G records that test's values on smooth
cycles and kills continuous boundaries. Its existence and comparison
with cap products are part of H3.

H4 is one hyperplane on an arbitrary algebraic support. Neither
smoothness of the support nor a generic choice is assumed. The proof
of section_step iterates on successively smaller algebraic supports,
propagating the bounding chain and keeping every prescribed linear
equation. It works even without the last basepoint-free hypothesis.
The final assembly adds the two fillings with their stated signs.

For the classical Lefschetz input see C. Voisin, Hodge structures and
the topology of algebraic varieties, Corollary 2.13 and the surrounding
discussion. The cap construction uses the singular simplex convention
in A. Hatcher, Algebraic Topology, section 3.3.
https://cmsa.fas.harvard.edu/media/Voisin_HSTAVharvardrevision.pdf
https://pi.math.cornell.edu/~hatcher/AT/AT.pdf
-/

end

section

namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1

open OMA.S_wp_hodge_conjecture
open scoped BigOperators
/-- Existence of an ambient rational cochain nonzero in degree two. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (X : Set (HSpace n)), SmoothProj n (r+2) X → 1 ≤ r →
    let P : Set (HSpace n) :=
      {x | ∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧ projPt v = x}
    ∃ L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn P b → L (boundary 2 b) = 0) ∧
      ∃ z, ChainIn P z ∧ IsCycle z ∧ L z ≠ 0

/-- Detection of a nonzero rational degree-two cohomology class after
cupping with the r-th power of any nonzero ambient class. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (X : Set (HSpace n)), SmoothProj n (r+2) X → 1 ≤ r →
    let P : Set (HSpace n) :=
      {x | ∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧ projPt v = x}
    ∀ L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn P b → L (boundary 2 b) = 0) →
    (∃ z, ChainIn P z ∧ IsCycle z ∧ L z ≠ 0) →
    let cut := fun j : ℕ =>
      let front : C(BarySimplex 2, BarySimplex (j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let rear : C(BarySimplex j, BarySimplex (j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (j+1) => (⟨2+i.val,by omega⟩ : Fin (j+3))),
          _root_.stdSimplex.continuous_map _⟩
      Finsupp.linearCombination ℚ (fun s : Simplex (j+2) (HSpace n) =>
        L (Finsupp.single (s.comp front) 1) • Finsupp.single (s.comp rear) (1 : ℚ))
    let A : ∀ m : ℕ, Chain (2*(m+1)) (HSpace n) →ₗ[ℚ] Chain 2 (HSpace n) :=
      Nat.rec (motive:=fun m => Chain (2*(m+1)) (HSpace n) →ₗ[ℚ] Chain 2 (HSpace n))
        LinearMap.id (fun i f => f.comp (cut (2*(i+1))))
    ∀ F : Chain 2 (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → F (boundary 2 b) = 0) →
    (∀ u : Chain (2*(r+1)) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      F (A r u) = 0) →
    ∀ c : Chain 2 (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c → F c = 0

/-- The inverse Lefschetz map on off-diagonal periods only. A rationally
linear extension makes evaluation available on continuous boundaries. -/
def H3 : Prop :=
  ∀ (n r : ℕ) (X : Set (HSpace n)), SmoothProj n (r+2) X → 1 ≤ r →
    let P : Set (HSpace n) :=
      {x | ∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧ projPt v = x}
    ∀ L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn P b → L (boundary 2 b) = 0) →
    (∃ z, ChainIn P z ∧ IsCycle z ∧ L z ≠ 0) →
    let cut := fun j : ℕ =>
      let front : C(BarySimplex 2, BarySimplex (j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let rear : C(BarySimplex j, BarySimplex (j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (j+1) => (⟨2+i.val,by omega⟩ : Fin (j+3))),
          _root_.stdSimplex.continuous_map _⟩
      Finsupp.linearCombination ℚ (fun s : Simplex (j+2) (HSpace n) =>
        L (Finsupp.single (s.comp front) 1) • Finsupp.single (s.comp rear) (1 : ℚ))
    let A : ∀ m : ℕ, Chain (2*(m+1)) (HSpace n) →ₗ[ℚ] Chain 2 (HSpace n) :=
      Nat.rec (motive:=fun m => Chain (2*(m+1)) (HSpace n) →ₗ[ℚ] Chain 2 (HSpace n))
        LinearMap.id (fun i f => f.comp (cut (2*(i+1))))
    ∀ η, OffDiagonalTest X (r+2) (r+1) η →
    ∃ β, OffDiagonalTest X (r+2) 1 β ∧
      ∃ G : Chain 2 (HSpace n) →ₗ[ℚ] ℂ,
        (∀ b, ChainIn X b → G (boundary 2 b) = 0) ∧
        (∀ c : Chain 2 (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
          G c = period β c) ∧
        ∀ u : Chain (2*(r+1)) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
          period η u = G (A r u)

/-- One cap and a prescribed hyperplane on possibly singular supports. -/
def H4 : Prop :=
  ∀ n : ℕ,
    let P : Set (HSpace n) :=
      {x | ∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧ projPt v = x}
    ∀ L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn P b → L (boundary 2 b) = 0) →
    let cut := fun j : ℕ =>
      let front : C(BarySimplex 2, BarySimplex (j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let rear : C(BarySimplex j, BarySimplex (j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (j+1) => (⟨2+i.val,by omega⟩ : Fin (j+3))),
          _root_.stdSimplex.continuous_map _⟩
      Finsupp.linearCombination ℚ (fun s : Simplex (j+2) (HSpace n) =>
        L (Finsupp.single (s.comp front) 1) • Finsupp.single (s.comp rear) (1 : ℚ))
    ∀ (X Y : Set (HSpace n)), ProjAlg n X → Y ⊆ X → ProjAlg n Y →
    ∀ (j : ℕ) (z a : Chain (j+2) (HSpace n)), ChainIn Y a → IsCycle a →
    (∃ b, ChainIn X b ∧ boundary (j+2) b = z - a) →
    ∀ ℓ : Fin (n+1) → ℂ,
    ∃ w : Chain j (HSpace n),
      ChainIn {x | x ∈ Y ∧ ∀ v : Fin (n+1) → ℂ, v ≠ 0 → projPt v = x →
        ∑ i, ℓ i * v i = 0} w ∧ IsCycle w ∧
      ∃ b, ChainIn X b ∧ boundary j b = cut j z - w

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1

end

section

namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

variable {n : ℕ} {X : Set (HSpace n)}

lemma on_add {j : ℕ} {a b : Chain j (HSpace n)} (u : ChainIn X a) (v : ChainIn X b) :
    ChainIn X (a+b) := by
  intro s hs
  by_cases h : a s = 0
  · exact v s (by simpa [h] using hs)
  exact u s h

lemma on_scale {j : ℕ} {a : Chain j (HSpace n)} (r : ℚ) (u : ChainIn X a) :
    ChainIn X (r • a) := by
  intro s hs
  exact u s (by intro h; exact hs (by simp [h]))

lemma sm_add {j : ℕ} {a b : Chain j (HSpace n)} (u : IsSmoothChain a) (v : IsSmoothChain b) :
    IsSmoothChain (a+b) := by
  intro s hs
  by_cases h : a s = 0
  · exact v s (by simpa [h] using hs)
  exact u s h

lemma sm_scale {j : ℕ} {a : Chain j (HSpace n)} (r : ℚ) (u : IsSmoothChain a) :
    IsSmoothChain (r • a) := by
  intro s hs
  exact u s (by intro h; exact hs (by simp [h]))

lemma lift_by_duality {j : ℕ}
    (T : Chain (j+1) (HSpace n) →ₗ[ℚ] Chain 2 (HSpace n))
    (sep : ∀ F : Chain 2 (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → F (boundary 2 b) = 0) →
      (∀ u : Chain (j+1) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
        F (T u) = 0) →
      ∀ c : Chain 2 (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c → F c = 0)
    (c : Chain 2 (HSpace n)) (ic : ChainIn X c) (sc : IsSmoothChain c) (zc : IsCycle c) :
    ∃ u : Chain (j+1) (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      ∃ b, ChainIn X b ∧ boundary 2 b = c - T u := by
  let M : Submodule ℚ (Chain 2 (HSpace n)) := {
    carrier := {v | ∃ u : Chain (j+1) (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      ∃ b, ChainIn X b ∧ boundary 2 b = v - T u}
    zero_mem' := by
      refine ⟨0,fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,map_zero (boundary j),
        0,fun _ h => (h rfl).elim,?_⟩
      rw [map_zero,map_zero,sub_zero]
    add_mem' := by
      rintro v w ⟨a,ia,sa,za,b,ib,eb⟩ ⟨a',ia',sa',za',b',ib',eb'⟩
      refine ⟨a+a',on_add ia ia',sm_add sa sa',?_,b+b',on_add ib ib',?_⟩
      · change boundary j a = 0 at za
        change boundary j a' = 0 at za'
        change boundary j (a+a') = 0
        rw [map_add,za,za',add_zero]
      rw [map_add,eb,eb',map_add]
      abel
    smul_mem' := by
      rintro r v ⟨a,ia,sa,za,b,ib,eb⟩
      refine ⟨r • a,on_scale r ia,sm_scale r sa,?_,r • b,on_scale r ib,?_⟩
      · change boundary j a = 0 at za
        change boundary j (r • a) = 0
        rw [map_smul,za,smul_zero]
      rw [map_smul,eb,map_smul,smul_sub] }
  change c ∈ M
  by_contra out
  obtain ⟨F,ne,h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem out inferInstance
  have kill (v) (hv : v ∈ M) : F v = 0 := by
    have m : F v ∈ M.map F := ⟨v,hv,rfl⟩
    rw [h] at m
    exact m
  refine ne (sep F ?_ ?_ c ic sc zc)
  · intro b ib
    apply kill
    refine ⟨0,fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,map_zero (boundary j),b,ib,?_⟩
    rw [map_zero,sub_zero]
  intro u i s z
  apply kill
  exact ⟨u,i,s,z,0,fun _ h => (h rfl).elim,by rw [map_zero,sub_self]⟩

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1

end

section

namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

variable {n : ℕ} {X : Set (HSpace n)}

lemma section_step (cut : ∀ j, Chain (j+2) (HSpace n) →ₗ[ℚ] Chain j (HSpace n))
    (step :
    ∀ (X Y : Set (HSpace n)), ProjAlg n X → Y ⊆ X → ProjAlg n Y →
    ∀ (j : ℕ) (z a : Chain (j+2) (HSpace n)), ChainIn Y a → IsCycle a →
    (∃ b, ChainIn X b ∧ boundary (j+2) b = z - a) →
    ∀ ℓ : Fin (n+1) → ℂ,
    ∃ w : Chain j (HSpace n),
      ChainIn {x | x ∈ Y ∧ ∀ v : Fin (n+1) → ℂ, v ≠ 0 → projPt v = x →
        ∑ i, ℓ i * v i = 0} w ∧ IsCycle w ∧
      ∃ b, ChainIn X b ∧ boundary j b = cut j z - w)
    (A : ∀ m, Chain (2*(m+1)) (HSpace n) →ₗ[ℚ] Chain 2 (HSpace n))
    (zero : A 0 = LinearMap.id)
    (succ : ∀ m, A (m+1) = (A m).comp (cut (2*(m+1)))) (ax : ProjAlg n X)
    (m : ℕ) (Y : Set (HSpace n)) (yx : Y ⊆ X) (ay : ProjAlg n Y)
    (z a : Chain (2*(m+1)) (HSpace n)) (ia : ChainIn Y a) (ca : IsCycle a)
    (h : ∃ b, ChainIn X b ∧ boundary (2*(m+1)) b = z - a)
    (ℓ : Fin m → Fin (n+1) → ℂ) :
    ∃ w : Chain 2 (HSpace n),
      ChainIn {x | x ∈ Y ∧ ∀ v : Fin (n+1) → ℂ, v ≠ 0 → projPt v = x →
        ∀ i, ∑ j, ℓ i j * v j = 0} w ∧ IsCycle w ∧
      ∃ b, ChainIn X b ∧ boundary 2 b = A m z - w := by
  induction m generalizing Y with
  | zero =>
    refine ⟨a,?_,ca,?_⟩
    · intro s hs t
      exact ⟨ia s hs t,fun _ _ _ i => Fin.elim0 i⟩
    rw [zero]
    exact h
  | succ m ih =>
    let T := {x | x ∈ Y ∧ ∀ v : Fin (n+1) → ℂ, v ≠ 0 → projPt v = x →
      ∑ j, ℓ 0 j * v j = 0}
    have tx : T ⊆ X := fun _ h => yx h.1
    have at' : ProjAlg n T := by
      have q := OMA.R_wp_hodge_conjecture_R1_H2_R1.projAlg_linSection ay
        (fun _ : Fin 1 => ℓ 0)
      convert q using 1
      ext x
      simp [T]
    obtain ⟨u,iu,cu,hu⟩ := step X Y ax yx ay (2*(m+1)) z a ia ca h (ℓ 0)
    obtain ⟨w,iw,cw,hw⟩ := ih T tx at' (cut (2*(m+1)) z) u iu cu hu (fun i => ℓ i.succ)
    refine ⟨w,?_,cw,?_⟩
    · intro s hs t
      obtain ⟨⟨hy,hz⟩,ht⟩ := iw s hs t
      exact ⟨hy,fun v hv eq i => Fin.cases (hz v hv eq) (ht v hv eq) i⟩
    rw [succ]
    exact hw

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1

end

section

namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

variable {n : ℕ} {X : Set (HSpace n)}

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1_H2_R1.H1 := by
  intro cls sep inv step n d X hx hd c ic sc zc per
  obtain ⟨r,rfl⟩ : ∃ r, d = r + 2 := ⟨d-2,by omega⟩
  have hr : 1 ≤ r := by omega
  obtain ⟨L,cl,nz⟩ := cls n r X hx hr
  let cut := fun j : ℕ =>
    let front : C(BarySimplex 2, BarySimplex (j+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (j+3))),
        _root_.stdSimplex.continuous_map _⟩
    let rear : C(BarySimplex j, BarySimplex (j+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (j+1) => (⟨2+i.val,by omega⟩ : Fin (j+3))),
        _root_.stdSimplex.continuous_map _⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (j+2) (HSpace n) =>
      L (Finsupp.single (s.comp front) 1) • Finsupp.single (s.comp rear) (1 : ℚ))
  let A : ∀ m : ℕ, Chain (2*(m+1)) (HSpace n) →ₗ[ℚ] Chain 2 (HSpace n) :=
    Nat.rec (motive:=fun m => Chain (2*(m+1)) (HSpace n) →ₗ[ℚ] Chain 2 (HSpace n))
      LinearMap.id (fun i f => f.comp (cut (2*(i+1))))
  obtain ⟨u,iu,su,zu,b,ib,eb⟩ :=
    lift_by_duality (j:=2*r+1) (A r) (X:=X) (sep n r X hx hr L cl nz) c ic sc zc
  refine ⟨u,iu,su,zu,?_,?_⟩
  · intro η test
    obtain ⟨β,hβ,G,cG,vG,tG⟩ := inv n r X hx hr L cl nz η test
    have h := cG b ib
    rw [eb,map_sub,vG c ic sc zc,per β hβ,zero_sub,neg_eq_zero] at h
    exact (tG u iu su zu).trans h
  intro Y sub sy a ia za h ℓ _
  let ls : Fin r → Fin (n+1) → ℂ := fun i => ℓ (Fin.castLE (by omega) i)
  obtain ⟨w,iw,cw,e,ie,ee⟩ := section_step cut (step n L cl) A rfl
    (fun _ => rfl) hx.1 r Y sub sy u a ia za h ls
  refine ⟨w,iw,cw,b+e,on_add ib ie,?_⟩
  change boundary 2 (b+e) = c-w
  rw [map_add,eb,ee]
  exact sub_add_sub_cancel _ _ _

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1

end
