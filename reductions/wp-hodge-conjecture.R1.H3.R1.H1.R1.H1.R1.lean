import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H1_R1
import Mathlib.LinearAlgebra.Dual.Lemmas

section

/-!
# Lifting across all low even degrees by dual separation

Reduction of wp-hodge-conjecture.R1.H3.R1.H1.R1.H1 by @William7743.
Statement by @Hennyrick, R1 by @AnilAlapati, R1.H3.R1 by
@jimmyvosika. This file uses the cap lemmas of my merged parent,
and generalizes the method in my curve branch to every low degree,
including degree zero. Here the output must be a family of successive
cycles, starting with the *given chain*.

H1 asks only for a closed rational two-cochain with a nonzero
projective period. H2 is injectivity after cupping with the r-th
power of that class, expressed using rational cochains on chains.
H3 asks for the inverse comparison on off-diagonal complex tests.
Tests whose periods vanish on all smooth cycles need no inverse.
This includes k=0, where the complementary degree is top degree
and there is no off-diagonal test in degree zero.
The classical interpretation is hard Lefschetz and the compatibility
of the inverse with the Hodge types, up to a Tate shift.

I separate the input from the sum of continuous boundaries and
the image of smooth cycles. H2 rules out the separating functional.
The result is a smooth upper cycle and a filling. H3 makes the
upper cycle Hodge by reading that filling. I then cap down by the
chosen rational cocycle. In build_path the upper endpoint is
preserved as a dependent family grows. In change_start I replace
only the bottom endpoint and use the original filling on the
first edge. All subsequent edges have zero filling. In particular
the hypotheses supply no rational inverse and no intermediate
cycles. This implication leaves H1 through H3 open.

Background and sources

https://cmsa.fas.harvard.edu/media/Voisin_HSTAVharvardrevision.pdf
https://github.com/lefttosolve2/open-math-agents/pull/187266
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R1.H3.R1.H1.R1.lean
https://github.com/William7743/open-math-agents/commit/c383df197eafee6c0acca1ab4d1322612102bd9e
-/

end

section

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

variable {n k : ℕ} {X : Set (HSpace n)}

/-- Existence of an ambient rational cochain nonzero in degree two. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    let P : Set (HSpace n) :=
      {x | ∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧ projPt v = x}
    ∃ L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn P b → L (boundary 2 b) = 0) ∧
      ∃ z, ChainIn P z ∧ IsCycle z ∧ L z ≠ 0

/-- Detection of a nonzero rational degree 2k cohomology class after
cupping with the r-th power of any nonzero ambient class. -/
def H2 : Prop :=
  ∀ (n k r : ℕ) (X : Set (HSpace n)), SmoothProj n (2*k+r) X → 1 ≤ r →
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
    let A : ∀ m : ℕ, Chain (2*(k+m)) (HSpace n) →ₗ[ℚ] Chain (2*k) (HSpace n) :=
      Nat.rec (motive:=fun m => Chain (2*(k+m)) (HSpace n) →ₗ[ℚ] Chain (2*k) (HSpace n))
        LinearMap.id (fun i f => f.comp (cut (2*(k+i))))
    ∀ F : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → F (boundary (2*k) b) = 0) →
    (∀ u : Chain (2*(k+r)) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      F (A r u) = 0) →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c → F c = 0

/-- The inverse Lefschetz map on off-diagonal periods only. A rationally
linear extension makes evaluation available on continuous boundaries. -/
def H3 : Prop :=
  ∀ (n k r : ℕ) (X : Set (HSpace n)), SmoothProj n (2*k+r) X → 1 ≤ r →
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
    let A : ∀ m : ℕ, Chain (2*(k+m)) (HSpace n) →ₗ[ℚ] Chain (2*k) (HSpace n) :=
      Nat.rec (motive:=fun m => Chain (2*(k+m)) (HSpace n) →ₗ[ℚ] Chain (2*k) (HSpace n))
        LinearMap.id (fun i f => f.comp (cut (2*(k+i))))
    ∀ η, OffDiagonalTest X (2*k+r) (k+r) η →
    (∀ u, ChainIn X u → IsSmoothChain u → IsCycle u → period η u = 0) ∨
    ∃ β, OffDiagonalTest X (2*k+r) k β ∧
      ∃ G : Chain (2*k) (HSpace n) →ₗ[ℚ] ℂ,
        (∀ b, ChainIn X b → G (boundary (2*k) b) = 0) ∧
        (∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
          G c = period β c) ∧
        ∀ u : Chain (2*(k+r)) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
          period η u = G (A r u)

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1

end

section

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1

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

lemma lift_by_duality {j k : ℕ}
    (T : Chain (j+1) (HSpace n) →ₗ[ℚ] Chain (2*k) (HSpace n))
    (sep : ∀ F : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → F (boundary (2*k) b) = 0) →
      (∀ u : Chain (j+1) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
        F (T u) = 0) →
      ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c → F c = 0)
    (c : Chain (2*k) (HSpace n)) (ic : ChainIn X c) (sc : IsSmoothChain c) (zc : IsCycle c) :
    ∃ u : Chain (j+1) (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      ∃ b, ChainIn X b ∧ boundary (2*k) b = c - T u := by
  let M : Submodule ℚ (Chain (2*k) (HSpace n)) := {
    carrier := {v | ∃ u : Chain (j+1) (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      ∃ b, ChainIn X b ∧ boundary (2*k) b = v - T u}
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

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1

end

section

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

variable {n k : ℕ} {X : Set (HSpace n)}


lemma build_path
    (T : ∀ i, Chain (2*(k+i)+2) (HSpace n) →ₗ[ℚ] Chain (2*(k+i)) (HSpace n))
    (c : ∀ i, ∀ u, ChainIn X u → IsCycle u → ChainIn X (T i u) ∧ IsCycle (T i u))
    (A : ∀ i, Chain (2*(k+i)) (HSpace n) →ₗ[ℚ] Chain (2*k) (HSpace n))
    (h₀ : A 0 = LinearMap.id) (h : ∀ i, A (i+1) = (A i).comp (T i))
    (r : ℕ) (u : Chain (2*(k+r)) (HSpace n)) (iu : ChainIn X u) (zu : IsCycle u) :
    ∃ w : (i : ℕ) → Chain (2*(k+i)) (HSpace n),
      w 0 = A r u ∧ w r = u ∧ (∀ i ≤ r, ChainIn X (w i) ∧ IsCycle (w i)) ∧
      ∀ i < r, w i = T i (w (i+1)) := by
  induction r with
  | zero =>
    refine ⟨Function.update (fun i => (0 : Chain (2*(k+i)) (HSpace n))) 0 u,?_,?_,?_,?_⟩
    · rw [Function.update_self,h₀,LinearMap.id_apply]
    · exact Function.update_self _ _ _
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      rw [Function.update_self]
      exact ⟨iu,zu⟩
    · intro i hi
      omega
  | succ r ih =>
    obtain ⟨k₁,k₂⟩ := c r u iu zu
    obtain ⟨w,w0,wr,p,q⟩ := ih _ k₁ k₂
    refine ⟨Function.update w (r+1) u,?_,Function.update_self _ _ _,?_,?_⟩
    · rw [Function.update_of_ne (Nat.succ_ne_zero r).symm,w0,h,LinearMap.comp_apply]
    · intro i hi
      rcases eq_or_lt_of_le hi with rfl|lt
      · rw [Function.update_self];exact ⟨iu,zu⟩
      · rw [Function.update_of_ne (ne_of_lt lt)]
        exact p _ (by omega)
    · intro i hi
      rw [Function.update_of_ne (ne_of_lt hi)]
      by_cases j : i = r
      · subst i
        rw [Function.update_self,wr]
      rw [Function.update_of_ne (show i+1 ≠ r+1 by omega)]
      exact q i (by omega)

lemma change_start
    (T : ∀ i, Chain (2*(k+i)+2) (HSpace n) →ₗ[ℚ] Chain (2*(k+i)) (HSpace n))
    {r : ℕ} (hr : 1 ≤ r)
    (w : (i : ℕ) → Chain (2*(k+i)) (HSpace n))
    (p : ∀ i ≤ r, ChainIn X (w i) ∧ IsCycle (w i))
    (q : ∀ i < r, w i = T i (w (i+1)))
    {c : Chain (2*k) (HSpace n)} (ic : ChainIn X c) (zc : IsCycle c)
    {b : Chain (2*k+1) (HSpace n)} (ib : ChainIn X b) (eb : boundary (2*k) b = c - w 0) :
    ∃ v : (i : ℕ) → Chain (2*(k+i)) (HSpace n), v 0 = c ∧ v r = w r ∧
      (∀ i ≤ r, ChainIn X (v i) ∧ IsCycle (v i)) ∧ ∀ i < r,
      ∃ t, ChainIn X t ∧ boundary (2*(k+i)) t = v i - T i (v (i+1)) := by
  refine ⟨Function.update w 0 c,Function.update_self _ _ _,Function.update_of_ne (by omega) _ _,?_,?_⟩
  · intro i hi
    by_cases j : i = 0
    · subst i
      rw [Function.update_self]
      exact ⟨ic,zc⟩
    rw [Function.update_of_ne j]
    exact p i hi
  intro i hi
  rw [Function.update_of_ne (Nat.succ_ne_zero i)]
  by_cases j : i = 0
  · subst i
    rw [Function.update_self,←q 0 hi]
    exact ⟨b,ib,eb⟩
  rw [Function.update_of_ne j,q i hi,sub_self]
  exact ⟨0,fun _ s => (s rfl).elim,map_zero _⟩

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1

end

section

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

variable {n k : ℕ} {X : Set (HSpace n)}


open OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1 (chainIn_mono ambient_projective cap_in cap_cycle)

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1.H1 := by
  intro cls sep inv n d X hx k r eq hr c ic sc zc per
  subst d
  obtain ⟨L,cl,nz⟩ := cls n (2*k+r) X hx (by omega)
  let cut := fun j : ℕ =>
    let front : C(BarySimplex 2, BarySimplex (j+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (j+3))),
        _root_.stdSimplex.continuous_map _⟩
    let rear : C(BarySimplex j, BarySimplex (j+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (j+1) => (⟨2+i.val,by omega⟩ : Fin (j+3))),
        _root_.stdSimplex.continuous_map _⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (j+2) (HSpace n) =>
      L (Finsupp.single (s.comp front) 1) • Finsupp.single (s.comp rear) (1 : ℚ))
  let A : ∀ m : ℕ, Chain (2*(k+m)) (HSpace n) →ₗ[ℚ] Chain (2*k) (HSpace n) :=
    Nat.rec (motive:=fun m => Chain (2*(k+m)) (HSpace n) →ₗ[ℚ] Chain (2*k) (HSpace n))
      LinearMap.id (fun i f => f.comp (cut (2*(k+i))))
  have lift : ∃ u : Chain (2*(k+r)) (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      ∃ b, ChainIn X b ∧ boundary (2*k) b = c - A r u := by
    cases r with
    | zero => omega
    | succ i =>
      exact lift_by_duality (j:=2*(k+i)+1) (A (i+1)) (X:=X)
        (sep n k (i+1) X hx hr L cl nz) c ic sc zc
  obtain ⟨u,iu,su,zu,b,ib,eb⟩ := lift
  have e (η) (test : OffDiagonalTest X (2*k+r) (k+r) η) : period η u = 0 := by
    rcases inv n k r X hx hr L cl nz η test with trivialPeriods | ⟨β,hβ,G,cG,vG,tG⟩
    · exact trivialPeriods u iu su zu
    have h := cG b ib
    rw [eb,map_sub,vG c ic sc zc,per β hβ,zero_sub,neg_eq_zero] at h
    exact (tG u iu su zu).trans h
  let fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V :=
    fun {V} [_] p t {j} d α => Finsupp.linearCombination ℚ fun s =>
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ)
  have hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ) := by
    intros
    simp only [C₀,Finsupp.linearCombination_single,one_smul]
  let T (i : ℕ) := cut (2*(k+i))
  have s : ∀ i, ∀ a, ChainIn X a → IsCycle a → ChainIn X (T i a) ∧ IsCycle (T i a) := by
    intro i a ha za
    have kL : ∀ b, ChainIn X b → L (boundary 2 b) = 0 :=
      fun q hq => cl q (chainIn_mono (ambient_projective hx.1) hq)
    exact ⟨cap_in (t:=2*(k+i)) hb hc rfl L ha,cap_cycle (t:=2*(k+i)) hf hb hc L kL ha za⟩
  obtain ⟨w,w0,wr,q,f⟩ := build_path (k:=k) T s A rfl (fun _ => rfl) r u iu zu
  obtain ⟨v,v0,vr,j,links⟩ := change_start (k:=k) T hr w q f ic zc ib (by rw [w0,eb])
  refine ⟨L,v,cl,v0,j,?_,?_,links⟩
  · rw [vr,wr]
    exact su
  · rw [vr,wr]
    exact e

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1

end
