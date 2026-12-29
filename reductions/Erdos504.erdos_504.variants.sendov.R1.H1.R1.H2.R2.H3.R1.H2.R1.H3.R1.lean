import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1_H2_R1

-- Reduction Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R2.H3.R1.H2.R1.H3.R1 of step Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R2.H3.R1.H2.R1.H3
-- Credit: @Cube-Oakley

/-!
# Alternating runs, occupied codes and the middle edges in Sendov's problem

Put M = 2n-1 and K = 2^(n-3). A forward label u gives a ray in direction u
and a reverse ray in direction u+M, modulo 2M. C j s prescribes rays at
s, s+M+2, ..., s+j*(M+2). Write p and q for the cardinalities at j = 1,2.

* The two deletions give p(s)+p(s+1) ≤ K + min(q(s),q(s+M-1)).
  The left deletion works at every depth. Doubling the excess along the
  recurrence gives 3N ≤ 2^(n+1) without triangle betweenness.
* At any cut t, P = C 1 (t+1) injects into the cube of n-3 bits outside
  [t,t+4]. So does the opposite orientation. Common codes force actual
  edges in specified directions. Every coordinate flip inside the image
  of P also forces an edge in a specified pair of directions.
* Triangle betweenness makes the edges in any short arc transitive.
  P is an antichain in [t,t+4]. A middle edge from C 1 (t+2) to C 1 t
  in direction t+2 must therefore touch a code missing from P. At most
  2*(K-|P|) vertices on each side have such codes.
* Rotate to put a largest P at t = 0. Both residual questions are open.
  H1 has a full cube and no middle edges. H2 has a proper subset larger
  than half the cube, with the missing-code cover at every cut.

The ordered model is due to @dynamicwebpaige. The three-direction bound
is the apex inequality of @Ezio99. See also Sean Hiseman, Proposition 6.3.
The numerical two-thirds bound was previously obtained by Sean Hiseman
and Christopher Hamilton. The proof below uses the run recurrence.
No proof of the general Sendov bound is claimed here.

Background and attribution
* https://github.com/Ezio99/sendov-second-band
* https://github.com/SeanHiseman/erdos504-sendov-substitution
* https://github.com/hamiltoneyeinc/erdos504-lean
* https://github.com/metavert-io/erdos-504/blob/HEAD/note/NOTE.md
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1_H2_R1_H3_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ {n N e : ℕ}, 8 ≤ n →
  let M := 2*n-1
  let d := n-3
  let K := 2^d
  0 < e → N = 5*K+e → 3*e ≤ K →
  ∀ D : Fin N → Fin N → ℕ → Prop,
  (∀ x y, x ≠ y → ∃ s < M, D x y s ∨ D y x s) →
  (∀ x y s, D x y (s+M) ↔ D y x s) →
  (∀ x y s i, 0 < i → i < M+M → D x y s → ¬ D x y (s+i)) →
  (∀ x y z c i j k, i < M → j < M → k < M →
    D x y (c+i) → D y z (c+j) → D z x (c+k) → False) →
  ∀ R : Fin N → ℕ → Prop, (∀ x s, R x s ↔ ∃ y, D x y s) →
  (∀ x s, R x s → ¬ R x (s+M)) →
  (∀ x s, R x s → ¬ R x (s+M+1)) →
  let C (j s : ℕ) := univ.filter (fun x => ∀ i ≤ j, R x (s+2*i+i*M))
  let p s := (C 1 s).card
  let q s := (C 2 s).card
  let P := C 1 1
  let Q := C 1 (1+M)
  let F s (x : Fin N) (i : Fin d) := decide (R x (s+5+2*i.val) ∨ R x (s+5+2*i.val+1))
  let V s := (C 1 (s+1)).image (F s)
  let f := F 0
  (∀ s, K+e ≤ p s + p (s+M)) →
  (∀ s, p s ≤ P.card) →
  (∀ s, p s + p (s+1) ≤ K + min (q s) (q (s+M-1))) →
  (e ≤ q 0 ∧ e ≤ q M ∧ e ≤ q 1 ∧ e ≤ q (M-1)) →
  (∀ s, ∀ x ∈ C 1 s, ∀ z ∈ C 1 (s+2), D z x (s+2) →
    F s x ∉ V s ∨ F s z ∉ V s) →
  (∀ s u, u = s ∨ u = s+2 →
    ((C 1 u).filter (fun x => F s x ∉ V s)).card ≤ 2*(K-p (s+1))) →
  Set.InjOn f P → Set.InjOn f Q →
  e ≤ (P.image f ∩ Q.image f).card →
  (∀ x ∈ P, ∀ y ∈ Q, f x = f y → D x y 0 ∨ D x y 1 ∨ D y x 3 ∨ D y x 4) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ i, f x i = true → f y i = false →
    (∀ j, j ≠ i → f x j = f y j) →
    D x y (5+2*i.val) ∨ D x y (5+2*i.val+1)) →
  P.card = K →
  (∀ w, ∃ x ∈ P, f x = w) →
  (∀ x ∈ C 1 0, ∃ y ∈ P, D x y 4) →
  (∀ z ∈ C 1 2, ∃ w ∈ P, D w z 0) →
  (∀ x ∈ C 1 0, ∀ z ∈ C 1 2, ¬ D z x 2) → False

def H2 : Prop :=
  ∀ {n N e : ℕ}, 8 ≤ n →
  let M := 2*n-1
  let d := n-3
  let K := 2^d
  0 < e → N = 5*K+e → 3*e ≤ K →
  ∀ D : Fin N → Fin N → ℕ → Prop,
  (∀ x y, x ≠ y → ∃ s < M, D x y s ∨ D y x s) →
  (∀ x y s, D x y (s+M) ↔ D y x s) →
  (∀ x y s i, 0 < i → i < M+M → D x y s → ¬ D x y (s+i)) →
  (∀ x y z c i j k, i < M → j < M → k < M →
    D x y (c+i) → D y z (c+j) → D z x (c+k) → False) →
  ∀ R : Fin N → ℕ → Prop, (∀ x s, R x s ↔ ∃ y, D x y s) →
  (∀ x s, R x s → ¬ R x (s+M)) →
  (∀ x s, R x s → ¬ R x (s+M+1)) →
  let C (j s : ℕ) := univ.filter (fun x => ∀ i ≤ j, R x (s+2*i+i*M))
  let p s := (C 1 s).card
  let q s := (C 2 s).card
  let P := C 1 1
  let Q := C 1 (1+M)
  let F s (x : Fin N) (i : Fin d) := decide (R x (s+5+2*i.val) ∨ R x (s+5+2*i.val+1))
  let V s := (C 1 (s+1)).image (F s)
  let f := F 0
  (∀ s, K+e ≤ p s + p (s+M)) →
  (∀ s, p s ≤ P.card) →
  (∀ s, p s + p (s+1) ≤ K + min (q s) (q (s+M-1))) →
  (e ≤ q 0 ∧ e ≤ q M ∧ e ≤ q 1 ∧ e ≤ q (M-1)) →
  (∀ s, ∀ x ∈ C 1 s, ∀ z ∈ C 1 (s+2), D z x (s+2) →
    F s x ∉ V s ∨ F s z ∉ V s) →
  (∀ s u, u = s ∨ u = s+2 →
    ((C 1 u).filter (fun x => F s x ∉ V s)).card ≤ 2*(K-p (s+1))) →
  Set.InjOn f P → Set.InjOn f Q →
  e ≤ (P.image f ∩ Q.image f).card →
  (∀ x ∈ P, ∀ y ∈ Q, f x = f y → D x y 0 ∨ D x y 1 ∨ D y x 3 ∨ D y x 4) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ i, f x i = true → f y i = false →
    (∀ j, j ≠ i → f x j = f y j) →
    D x y (5+2*i.val) ∨ D x y (5+2*i.val+1)) →
  2*P.card ≥ K+e → P.card < K →
  (∀ i : Fin d, ∃ x ∈ P, ∃ y ∈ P, D x y (5+2*i.val) ∨ D x y (5+2*i.val+1)) →
  (∀ i : Fin d, let V := P.image f
    let flip := fun (w : Fin d → Bool) j => if j = i then !(w j) else w j
    2*P.card ≤ K + (V ∩ V.image flip).card) → False

section Directions

variable {N M : ℕ} {R : Fin N → ℕ → Prop}
  (period : ∀ x t, R x (t + M + M) ↔ R x t)
  (apart : ∀ x t, R x t → ¬ R x (t + M))
  (near : ∀ x t, R x t → ¬ R x (t + M + 1))
  (sep : ∀ x y, x ≠ y → ∃ t < M, (R x t ∧ R y (t + M)) ∨ (R y t ∧ R x (t + M)))

include period near in
lemma near_prev (x : Fin N) (t : ℕ) (h : R x (t+1)) : ¬ R x (t+M) := by
  intro g
  apply near x (t+M) g
  rw [show t+M+M+1 = (t+1)+M+M by omega]
  exact (period x _).mpr h

/- Two vertices see opposite rays in every half-turn of the directions. -/
include period sep in
private lemma rotate_sep (x y : Fin N) (hxy : x ≠ y) (c : ℕ) :
    ∃ t, c ≤ t ∧ t < c + M ∧
      ((R x t ∧ R y (t + M)) ∨ (R y t ∧ R x (t + M))) := by
  induction c with
  | zero =>
    obtain ⟨t,h,h'⟩ := sep x y hxy
    exact ⟨t,by omega,by omega,h'⟩
  | succ c ih =>
    obtain ⟨t,hl,hr,h⟩ := ih
    by_cases e : c = t
    · subst t
      refine ⟨c+M,by omega,by omega,?_⟩
      rw [period x c,period y c]
      tauto
    · exact ⟨t,by omega,by omega,h⟩

include period apart near in
lemma bit_sep (x y : Fin N) (t u : ℕ)
    (ht : t ≤ u) (hu : u ≤ t + 1)
    (h : R x u) (g : R y (u+M)) :
    (R x t ∨ R x (t+1)) ∧ ¬ (R y t ∨ R y (t+1)) := by
  rcases show u = t ∨ u = t+1 by omega with rfl|rfl
  · exact ⟨Or.inl h, fun e => e.elim (fun k => apart y _ k g)
      (fun k => near_prev period near y _ k g)⟩
  · rw [show t+1+M=t+M+1 by omega] at g
    refine ⟨Or.inr h, fun e => e.elim (fun k => near y _ k g) (fun k => ?_)⟩
    apply apart y _ k
    rwa [show t+1+M=t+M+1 by omega]

/- If opposite rays cannot meet in a window of L consecutive directions,
cover the remainder of the half-turn by d pairs and use one bit per pair. -/
include period apart near sep in
theorem outside_inj (S : Finset (Fin N)) (s L d : ℕ) (cover : M ≤ L + 2*d)
    (block : ∀ x ∈ S, ∀ y ∈ S, ∀ t, t < L → R x (s+t) → ¬ R y (s+t+M)) :
    Set.InjOn (fun (x : Fin N) (i : Fin d) =>
      decide (R x (s+L+2*i.val) ∨ R x (s+L+2*i.val+1))) (S : Set (Fin N)) := by
  let f : Fin N → Fin d → Bool := fun x i =>
    decide (R x (s+L+2*i.val) ∨ R x (s+L+2*i.val+1))
  have distinguish (x y : Fin N) (hx : x ∈ S) (hy : y ∈ S)
      (u : ℕ) (h₁ : s ≤ u) (h₂ : u < s+M) (h : R x u) (g : R y (u+M)) :
      f x ≠ f y := by
    have lo : s+L ≤ u := by
      by_contra! lt
      have e := block x hx y hy (u-s) (by omega)
      rw [Nat.add_sub_of_le h₁] at e
      exact e h g
    let i : Fin d := ⟨(u - (s+L))/2, by omega⟩
    have hi : i.val = (u - (s+L))/2 := rfl
    obtain ⟨a,b⟩ := bit_sep period apart near x y (s+L+2*i.val) u (by omega) (by omega) h g
    intro e
    have e' := congrFun e i
    simp only [f,decide_eq_true a,decide_eq_false b] at e'
    contradiction
  have inj : Set.InjOn f S := by
    intro x hx y hy e
    by_contra h
    obtain ⟨u,hl,hr,hu⟩ := rotate_sep period sep x y h s
    exact hu.elim (fun g => distinguish _ _ hx hy u hl hr g.1 g.2 e)
      (fun g => distinguish _ _ hy hx u hl hr g.1 g.2 e.symm)
  exact inj

include period apart near sep in
theorem outside_window (S : Finset (Fin N)) (s L d : ℕ) (cover : M ≤ L + 2*d)
    (block : ∀ x ∈ S, ∀ y ∈ S, ∀ t, t < L → R x (s+t) → ¬ R y (s+t+M)) :
    S.card ≤ 2 ^ d := by
  let f : Fin N → Fin d → Bool := fun x i =>
    decide (R x (s+L+2*i.val) ∨ R x (s+L+2*i.val+1))
  have inj : Set.InjOn f S := outside_inj period apart near sep S s L d cover block
  rw [← card_image_of_injOn inj]
  simpa [Fintype.card_fun] using card_le_univ (S.image f)

variable {C : ℕ → ℕ → Finset (Fin N)}
  (hc : ∀ j s x, x ∈ C j s ↔ ∀ i ≤ j, R x (s + 2*i + i*M))

include period in
private lemma opposite_shift (x y : Fin N) (t : ℕ) (hx : R x t) (hy : R y (t+M))
    (i : ℕ) : (R x (t+i*M) ∧ R y (t+i*M+M)) ∨
      (R y (t+i*M) ∧ R x (t+i*M+M)) := by
  induction i with
  | zero => left; simpa using And.intro hx hy
  | succ i ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc,period x (t+i*M),period y (t+i*M)]
    tauto

include period hc in
lemma chain_period (j c : ℕ) : C j (c+M+M) = C j c := by
  ext x
  simp only [hc]
  exact forall_congr' fun i => forall_congr' fun _ => by
    rw [show c+M+M+2*i+i*M = c+2*i+i*M+M+M by omega, period]

include period hc in
private lemma extend_left {j c : ℕ} {x : Fin N} (h : x ∈ C j (c+2))
    (g : R x (c+M)) : x ∈ C (j+1) (c+M) := by
  rw [hc] at h ⊢
  intro i hi
  cases i with
  | zero => simpa using g
  | succ k =>
    rw [Nat.succ_mul k M, show c+M+2*(k+1)+(k*M+M) = c+2+2*k+k*M+M+M by omega,
      period]
    exact h k (by omega)

include near hc in
lemma disjoint_runs (c j : ℕ) (hj : 0 < j) :
    Disjoint (C j (c+1)) (C j (c+2)) := by
  apply disjoint_left.mpr
  intro x ha hb
  have u := (hc _ _ _).mp ha 1 hj
  have v := (hc _ _ _).mp hb 0 (Nat.zero_le j)
  simp only [Nat.zero_mul,Nat.add_zero] at v
  apply near x (c+2) v
  rw [one_mul, show c+1+2*1+M = c+2+M+1 by omega] at u
  exact u

/- The first run is at offsets 1,3,...,2j+1. The second is at offsets
2,4,...,2j+2 and cannot extend to the left. Both of them exclude the
same sign throughout the full interval from 0 to 2j+2. -/
include period apart near hc in
private lemma shared_exclusion (c j t : ℕ) (ht : t < 2*j+3) (x : Fin N)
    (hx : x ∈ C j (c+1) ∪ (C j (c+2) \ C (j+1) (c+M))) :
    ¬ R x (c+t+((t-1)/2)*M+M) := by
  let i := (t-1)/2
  have hi : i ≤ j := by unfold i; omega
  change ¬ R x (c+t+i*M+M)
  rcases mem_union.mp hx with ha|hb
  · have a := (hc _ _ _).mp ha i hi
    rcases show t+1=1+2*i ∨ t=1+2*i ∨ t=1+2*i+1 by unfold i; omega with e|e|e
    · rw [show c+1+2*i+i*M=c+t+i*M+1 by omega] at a
      exact near_prev period near x _ a
    · rw [show c+1+2*i+i*M=c+t+i*M by omega] at a
      exact apart x _ a
    · have ne := near x _ a
      rwa [show c+1+2*i+i*M+M+1=c+t+i*M+M by omega] at ne
  · obtain ⟨b,hb⟩ := mem_sdiff.mp hb
    by_cases h : t=0
    · have e : i = 0 := by unfold i; omega
      rw [h,e,zero_mul,add_zero,add_zero]
      exact fun r => hb (extend_left period hc b r)
    have a := (hc _ _ _).mp b i hi
    rcases show t+1=2+2*i ∨ t=2+2*i by unfold i; omega with e|e
    · rw [show c+2+2*i+i*M=c+t+i*M+1 by omega] at a
      exact near_prev period near x _ a
    · rw [show c+2+2*i+i*M=c+t+i*M by omega] at a
      exact apart x _ a

include period apart near sep hc in
theorem run_union_bound (c j d : ℕ) (h : M ≤ 2*j+3+2*d) :
    (C j (c+1) ∪ (C j (c+2) \ C (j+1) (c+M))).card ≤ 2^d := by
  apply outside_window period apart near sep _ c (2*j+3) d h
  intro x hx y hy t ht u v
  rcases opposite_shift period _ _ _ u v ((t-1)/2) with h1 | h2
  · exact shared_exclusion period apart near hc c j t ht y hy h1.2
  · exact shared_exclusion period apart near hc c j t ht x hx h2.2

include period apart near sep hc in
theorem run_recursion (c j d : ℕ) (hj : 0 < j) (h : M ≤ 2*j+3+2*d) :
    (C j (c+1)).card + (C j (c+2)).card ≤ 2^d + (C (j+1) (c+M)).card := by
  have b := run_union_bound period apart near sep hc c j d h
  rw [card_union_of_disjoint ((disjoint_runs near hc c j hj).mono_right sdiff_subset)] at b
  have g := card_le_card_sdiff_add_card (s := C j (c+2)) (t := C (j+1) (c+M))
  omega

include hc in
lemma in_first_run (x : Fin N) (s : ℕ) :
    x ∈ C 1 s ↔ R x s ∧ R x (s+2+M) := by
  rw [hc]
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by decide), by simpa using h 1 (by decide)⟩
  · rintro ⟨u,v⟩ i hi
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · simpa using u
    · simpa using v

include period apart near hc in
private lemma two_signs (x : Fin N) (s i j : ℕ) (hi : i < 3) (hj : j < 3)
    (p : R x (s+i)) (q : R x (s+j+M)) : x ∈ C 1 s ∨ x ∈ C 1 (s+M) := by
  have h : i ≠ j := by rintro rfl; exact apart _ _ p q
  have h' : i+1 ≠ j := by
    rintro rfl
    apply near x _ p
    rwa [show s+i+M+1 = s+(i+1)+M by omega]
  have h'' : j+1 ≠ i := by
    rintro rfl
    apply near _ _ q
    rwa [show s+j+M+M+1 = s+(j+1)+M+M by omega, period]
  rcases show i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0 by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ((in_first_run hc x s).mpr ⟨p,q⟩)
  · right
    rw [in_first_run hc, show s+M+2+M=s+2+M+M by omega, period]
    exact ⟨q,p⟩

/- The first step uses three consecutive colors, as in the apex inequality
of @Ezio99. A vertex having rays of both signs there starts a run. -/
include period apart near sep hc in
theorem first_window_bound (s d : ℕ) (h : M ≤ 3 + 2*d) :
    N ≤ 2 * 2^d + (C 1 s).card + (C 1 (s+M)).card := by
  let U := univ.filter (fun x => ¬ ∃ i < 3, R x (s+i))
  let V := univ.filter (fun x => ¬ ∃ j < 3, R x (s+j+M))
  have hu (x : Fin N) : x ∈ U ↔ ¬ ∃ i < 3, R x (s+i) := by
    simp only [U, mem_filter, mem_univ, true_and]
  have hv (x : Fin N) : x ∈ V ↔ ¬ ∃ i < 3, R x (s+i+M) := by
    simp only [V, mem_filter, mem_univ, true_and]
  have a : U.card ≤ 2^d := by
    apply outside_window period apart near sep U s 3 d h
    intro x hx y _ i hi v _
    exact (hu x).mp hx ⟨i,hi,v⟩
  have b : V.card ≤ 2^d := by
    apply outside_window period apart near sep V s 3 d h
    intro x _ y hy j hj _ v
    exact (hv y).mp hy ⟨j,hj,v⟩
  have sub : (univ : Finset (Fin N)) ⊆ U ∪ V ∪ (C 1 s ∪ C 1 (s+M)) := by
    intro x _
    rw [mem_union,mem_union]
    by_cases u : ∃ i < 3, R x (s+i)
    · by_cases v : ∃ j < 3, R x (s+j+M)
      · obtain ⟨i,hi,p⟩ := u
        obtain ⟨j,hj,q⟩ := v
        exact Or.inr (mem_union.mpr (two_signs period apart near hc x s i j hi hj p q))
      · exact Or.inl (Or.inr ((hv x).mpr v))
    · exact Or.inl (Or.inl ((hu x).mpr u))
  have z := card_le_card sub
  rw [card_univ,Fintype.card_fin] at z
  have z₁ := card_union_le U V
  have z₂ := card_union_le (C 1 s) (C 1 (s+M))
  have z₃ := card_union_le (U ∪ V) (C 1 s ∪ C 1 (s+M))
  omega

include period apart near sep hc in
theorem paired_recursion (c j d : ℕ) (hj : 0 < j) (h : M ≤ 2*j+3+2*d) :
    (C j (c+1)).card + (C j (c+1+M)).card + (C j (c+2)).card + (C j (c+2+M)).card ≤
      2 * 2^d + (C (j+1) c).card + (C (j+1) (c+M)).card := by
  have a := run_recursion period apart near sep hc c j d hj h
  have b := run_recursion period apart near sep hc (c+M) j d hj h
  rw [show c+M+1 = c+1+M by omega,show c+M+2 = c+2+M by omega] at b
  rw [chain_period period hc] at b
  omega

/- Growth for arbitrary excess. The conclusion uses no averaging. -/
include period apart near sep hc in
theorem run_growth {n : ℕ} (hn : 5 ≤ n) (hm : M = 2*n-1)
    (e : ℕ) (excess : 2^(n+1) + e ≤ 3 * N)
    (j : ℕ) (hj : j+3 ≤ n) (c : ℕ) :
    2^(n-1-j) + 2^j * e ≤ 3 * ((C (j+1) c).card + (C (j+1) (c+M)).card) := by
  induction j generalizing c with
  | zero =>
    have a := first_window_bound period apart near sep hc c (n-2) (by omega)
    have p : 2^(n+1) = 8 * 2^(n-2) := by
      rw [show n+1=n-2+3 by omega,pow_add]
      ring
    have q : 2^(n-1) = 2 * 2^(n-2) := by
      rw [show n-1=n-2+1 by omega,pow_succ,mul_comm]
    rw [Nat.sub_zero,pow_zero,one_mul,zero_add]
    omega
  | succ j ih =>
    have x := ih (by omega) (c+1)
    have y := ih (by omega) (c+2)
    have a := paired_recursion period apart near sep hc c (j+1) (n-2-(j+1)) (by omega)
      (by omega)
    have p : 2^(n-1-j) = 4 * 2^(n-2-(j+1)) := by
      rw [show n-1-j = (n-2-(j+1))+2 by omega, pow_add]
      ring
    have q : 2^(n-1-(j+1)) = 2 * 2^(n-2-(j+1)) := by
      rw [show n-1-(j+1)=(n-2-(j+1))+1 by omega,pow_succ,mul_comm]
    rw [show 2^(j+1) * e = 2 * (2^j * e) by rw [pow_succ]; ring]
    omega

/- There are at most two runs of a specified start (one for each initial
orientation) once the padded interval covers the entire half-turn. -/
include period apart near sep hc in
theorem two_thirds_rays {n : ℕ} (hn : 5 ≤ n) (hm : M = 2*n-1) :
    3*N ≤ 2^(n+1) := by
  by_contra! bad
  let e := 3*N - 2^(n+1)
  have ep : 1 ≤ e := by unfold e; omega
  have g := run_growth period apart near sep hc hn hm e (by unfold e; omega)
    (n-3) (by omega) 1
  have small (s : ℕ) : (C (n-3+1) (s+1)).card ≤ 1 := by
    have h := run_union_bound period apart near sep hc s (n-3+1) 0 (by omega)
    rw [pow_zero] at h
    exact (card_le_card subset_union_left).trans h
  have b := small 0
  rw [zero_add] at b
  have d := small M
  rw [show M+1=1+M by omega] at d
  rw [show n-1-(n-3)=2 by omega,show (2:ℕ)^2=4 by decide] at g
  have p : 4 ≤ 2^(n-3) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n-3 by omega)
  have := Nat.mul_le_mul p ep
  omega

end Directions

section Labels
variable {M N : ℕ} {a : Fin N → Fin N → Fin M}
  (gap : ∀ i j k : Fin N, i < j → j < k →
    (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
  (right : ∀ j k l : Fin N, j < k → j < l →
    ¬ ((a j k : ℕ) = 0 ∧ (a j l : ℕ) = M-1))
  (left : ∀ i j k : Fin N, i < k → j < k →
    ¬ ((a i k : ℕ) = 0 ∧ (a j k : ℕ) = M-1))
  {R : Fin N → ℕ → Prop}
  (rays : ∀ x t, R x t ↔ ∃ y, (x < y ∧ (a x y : ℕ) = t % (M+M)) ∨
    (y < x ∧ (a y x : ℕ)+M = t % (M+M)))

include rays in
lemma ray_period (x : Fin N) (t : ℕ) : R x (t+M+M) ↔ R x t := by
  rw [rays,rays,Nat.add_assoc, Nat.add_mod_right]

include rays in
lemma ray_sep (x y : Fin N) (ne : x ≠ y) :
    ∃ t < M, (R x t ∧ R y (t+M)) ∨ (R y t ∧ R x (t+M)) := by
  have forward (u v : Fin N) (hlt : u < v) :
      R u (a u v).val ∧ R v ((a u v).val+M) := by
    have := (a u v).isLt
    rw [rays,rays,Nat.mod_eq_of_lt (show (a u v).val < M+M by omega),
      Nat.mod_eq_of_lt (show (a u v).val+M < M+M by omega)]
    exact ⟨⟨v, Or.inl ⟨hlt,rfl⟩⟩, ⟨u,Or.inr ⟨hlt,rfl⟩⟩⟩
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨_,(a x y).isLt,Or.inl (forward x y h)⟩
  · exact ⟨_,(a y x).isLt,Or.inr (forward y x h)⟩

lemma half_turn_mod {t k : ℕ} (hm : 0 < M) (hk : k ≤ 1) :
    (t+M+k) % (M+M) = t % (M+M) + M + k ∨
    (t+M+k) % (M+M) + (M+M) = t % (M+M) + M + k := by
  have h := Nat.mod_lt t (show 0 < M+M by omega)
  rw [Nat.add_assoc t,← Nat.mod_add_mod t (M+M) (M+k)]
  by_cases e : t%(M+M) + (M+k) < M+M
  · left
    rw [Nat.mod_eq_of_lt e, Nat.add_assoc]
  · right
    rw [Nat.mod_eq_sub_mod (by omega : M+M ≤ t%(M+M)+(M+k)),
      Nat.mod_eq_of_lt (by omega : t%(M+M)+(M+k)-(M+M) < M+M)]
    omega

include gap left right rays in
lemma ray_avoid (hm : 0 < M) (x : Fin N) (t k : ℕ) (hk : k ≤ 1) (h : R x t) :
    ¬ R x (t+M+k) := by
  intro h'
  obtain ⟨u,hu⟩ := (rays x _).mp h
  obtain ⟨v,hv⟩ := (rays x _).mp h'
  have shift := half_turn_mod (t := t) hm hk
  rcases hu with ⟨hu,e⟩|⟨hu,e⟩ <;> rcases hv with ⟨hv,f⟩|⟨hv,f⟩
  · have := (a x u).isLt
    have := (a x v).isLt
    exact right x v u hv hu ⟨by omega,by omega⟩
  · have := gap _ _ _ hv hu
    have := (a x u).isLt
    have := (a v x).isLt
    omega
  · have := gap _ _ _ hu hv
    have := (a u x).isLt
    have := (a x v).isLt
    omega
  · have := (a u x).isLt
    have := (a v x).isLt
    exact left v u x hv hu ⟨by omega,by omega⟩

include gap left right in
theorem two_thirds {n : ℕ} (hn : 5 ≤ n) (hm : M = 2*n-1) :
    3*N ≤ 2^(n+1) := by
  let P (x : Fin N) (t : ℕ) := ∃ y, (x < y ∧ (a x y : ℕ) = t % (M+M)) ∨
    (y < x ∧ (a y x : ℕ)+M = t % (M+M))
  have r : ∀ x t, P x t ↔ ∃ y, (x < y ∧ (a x y : ℕ) = t % (M+M)) ∨
      (y < x ∧ (a y x : ℕ)+M = t % (M+M)) := fun _ _ => Iff.rfl
  have h := ray_avoid gap right left r (by omega)
  let C (j s : ℕ) := univ.filter (fun x : Fin N => ∀ i ≤ j, P x (s + 2*i + i*M))
  have hc (j s : ℕ) (x : Fin N) : x ∈ C j s ↔ ∀ i ≤ j, P x (s + 2*i + i*M) := by
    simp only [C,mem_filter,mem_univ,true_and]
  exact two_thirds_rays (ray_period r) (fun x t => h x t 0 (by decide))
    (fun x t => h x t 1 (by decide)) (ray_sep r) hc hn hm
end Labels

section Oriented

variable {N M : ℕ} {a : Fin N → Fin N → Fin M} {D : Fin N → Fin N → ℕ → Prop}
  (edge : ∀ x y s, D x y s ↔
    (x < y ∧ (a x y : ℕ) = s % (M+M)) ∨ (y < x ∧ (a y x : ℕ)+M = s % (M+M)))
  (tb : ∀ x y z, x < y → y < z →
    (a x y ≤ a x z ∧ a x z ≤ a y z) ∨ (a y z ≤ a x z ∧ a x z ≤ a x y))

include edge in
lemma edge_reverse (hm : 0 < M) (x y : Fin N) (u : ℕ) (h : D x y u) : D y x (u+M) := by
  have a₀ := half_turn_mod (t := u) (k := 0) hm (by decide)
  simp only [Nat.add_zero] at a₀
  have b := Nat.mod_lt (u+M) (show 0 < M+M by omega)
  rw [edge] at h ⊢
  rcases h with ⟨p,e⟩|⟨p,e⟩
  · exact Or.inr ⟨p,by have := (a x y).isLt; omega⟩
  · exact Or.inl ⟨p,by have := (a y x).isLt; omega⟩

include edge in
lemma edge_total (x y : Fin N) (h : x ≠ y) : ∃ u < M, D x y u ∨ D y x u := by
  have pos (v w : Fin N) (hv : v < w) : D v w (a v w).val := by
    rw [edge, Nat.mod_eq_of_lt (by have := (a v w).isLt; omega)]
    exact Or.inl ⟨hv,rfl⟩
  rcases lt_or_gt_of_ne h with g|g
  · exact ⟨_,(a x y).isLt,Or.inl (pos x y g)⟩
  · exact ⟨_,(a y x).isLt,Or.inr (pos y x g)⟩

lemma cut_mod (c i : ℕ) (h : i < M+M) :
    (c+i)%(M+M) = c%(M+M)+i ∨ (c+i)%(M+M)+(M+M) = c%(M+M)+i := by
  have := Nat.mod_lt c (show 0 < M+M by omega)
  rw [← Nat.mod_add_mod c (M+M) i]
  by_cases b : c%(M+M)+i < M+M
  · exact Or.inl (Nat.mod_eq_of_lt b)
  · right
    rw [Nat.mod_eq_sub_mod (by omega : M+M ≤ c%(M+M)+i),
      Nat.mod_eq_of_lt (by omega : c%(M+M)+i-(M+M) < M+M)]
    omega

include edge in
lemma edge_single (x y : Fin N) (s i : ℕ) (hi : 0 < i) (hm : i < M+M)
    (h : D x y s) : ¬ D x y (s+i) := by
  intro g
  have := cut_mod s i hm
  rw [edge] at h g
  rcases h with ⟨u,v⟩|⟨u,v⟩ <;> rcases g with ⟨b,c⟩|⟨b,c⟩ <;> omega

include edge tb in
private lemma no_cycle_sorted ⦃x y z : Fin N⦄ (xy : x < y) (yz : y < z)
    {c i j k : ℕ} (hi : i < M) (hj : j < M) (hk : k < M)
    (p : D x y (c+i)) (q : D y z (c+j)) (r : D z x (c+k)) : False := by
  rw [edge] at p q r
  have bp := (p.resolve_right fun g => (not_lt_of_ge xy.le) g.1).2
  have bq := (q.resolve_right fun g => (not_lt_of_ge yz.le) g.1).2
  have br := (r.resolve_left fun g => (not_lt_of_ge (xy.trans yz).le) g.1).2
  have u := cut_mod (M := M) c i (by omega)
  have v := cut_mod (M := M) c j (by omega)
  have w := cut_mod (M := M) c k (by omega)
  have hc := Nat.mod_lt c (show 0 < M+M by omega)
  have a1 := (a x y).isLt
  have a2 := (a y z).isLt
  have a3 := (a x z).isLt
  have h := tb _ _ _ xy yz
  omega

/- No half-turn of the direction circle contains a directed triangle.
Thus cutting the circle at any direction induces a transitive order. -/
include edge tb in
theorem no_cycle (x y z : Fin N) (c i j k : ℕ) (hi : i < M) (hj : j < M) (hk : k < M)
    (p : D x y (c+i)) (q : D y z (c+j)) (r : D z x (c+k)) : False := by
  have rev (u v : Fin N) (t : ℕ) (h : D u v (c+t)) : D v u (c+M+t) := by
    rw [show c+M+t=c+t+M by omega]
    exact edge_reverse edge (by omega) _ _ _ h
  have f := no_cycle_sorted edge tb
  have ne (u v : Fin N) (t : ℕ) (h : D u v t) : u ≠ v := by
    rintro rfl
    simp [edge] at h
  have xy := ne _ _ _ p
  have yz := ne _ _ _ q
  have zx := ne _ _ _ r
  rcases show (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨
      (z < y ∧ y < x) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) by omega with
    ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact f a b hi hj hk p q r
  · exact f a b hj hk hi q r p
  · exact f a b hk hi hj r p q
  · exact f a b hj hi hk (rev _ _ _ q) (rev _ _ _ p) (rev _ _ _ r)
  · exact f a b hk hj hi (rev _ _ _ r) (rev _ _ _ q) (rev _ _ _ p)
  · exact f a b hi hk hj (rev _ _ _ p) (rev _ _ _ r) (rev _ _ _ q)
end Oriented

section Directions

variable {N M : ℕ} {R : Fin N → ℕ → Prop}
  (period : ∀ x t, R x (t + M + M) ↔ R x t)
  (apart : ∀ x t, R x t → ¬ R x (t + M))
  (near : ∀ x t, R x t → ¬ R x (t + M + 1))
  (sep : ∀ x y, x ≠ y → ∃ t < M, (R x t ∧ R y (t + M)) ∨ (R y t ∧ R x (t + M)))

variable {C : ℕ → ℕ → Finset (Fin N)}
  (hc : ∀ j s x, x ∈ C j s ↔ ∀ i ≤ j, R x (s + 2*i + i*M))

variable {D : Fin N → Fin N → ℕ → Prop}
  (inc : ∀ x y u, D x y u → R x u)
  (rev : ∀ x y u, D x y u → D y x (u+M))
  (tot : ∀ x y, x ≠ y → ∃ u < M, D x y u ∨ D y x u)
  {d t : ℕ} {f : Fin N → Fin d → Bool}
  (code : ∀ x i, f x i = decide (R x (t+5+2*i.val) ∨ R x (t+5+2*i.val+1)))

variable
  (unique : ∀ x y s i, 0 < i → i < M+M → D x y s → ¬ D x y (s+i))
  (acyclic : ∀ x y z c i j k, i < M → j < M → k < M →
    D x y (c+i) → D y z (c+j) → D z x (c+k) → False)

include period hc in
lemma in_second_run (x : Fin N) (s : ℕ) :
    x ∈ C 2 s ↔ x ∈ C 1 s ∧ R x (s+4) := by
  rw [hc,hc]
  have e : R x (s+2*2+2*M) ↔ R x (s+4) := by
    rw [two_mul M,show s+2*2+(M+M)=s+4+M+M by omega,period]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), e.mp (h 2 le_rfl)⟩
  · rintro ⟨h,g⟩ i hi
    rcases show i ≤ 1 ∨ i = 2 by omega with u|rfl
    · exact h i u
    · exact e.mpr g

include period apart near hc in
lemma right_exclusions (s : ℕ) (x : Fin N) (hx : x ∈ (C 1 s \ C 2 s) ∪ C 1 (s+1)) :
    (¬ R x (s+M)) ∧ (¬ R x (s+1+M)) ∧ (¬ R x (s+2)) ∧
      (¬ R x (s+3)) ∧ (¬ R x (s+4)) := by
  rcases mem_union.mp hx with g | g
  · obtain ⟨h,h'⟩ := mem_sdiff.mp g
    obtain ⟨a,b⟩ := (in_first_run hc _ _).mp h
    refine ⟨apart _ _ a, ?_, fun e => apart _ _ e b, fun e =>
      near_prev period near x (s+2) e b, fun e =>
        h' ((in_second_run period hc x s).mpr ⟨h,e⟩)⟩
    rw [show s+1+M=s+M+1 by omega]
    exact near _ _ a
  · obtain ⟨a,b⟩ := (in_first_run hc _ _).mp g
    rw [show s+1+2+M=s+3+M by omega] at b
    refine ⟨near_prev period near _ _ a, apart _ _ a, ?_, fun e => apart _ _ e b,
      fun e => near_prev period near x (s+3) e b⟩
    intro e
    apply near _ _ e
    rwa [show s+2+M+1=s+3+M by omega]

include period apart near hc in
lemma right_block (s : ℕ) :
    ∀ x ∈ (C 1 s \ C 2 s) ∪ C 1 (s+1), ∀ y ∈ (C 1 s \ C 2 s) ∪ C 1 (s+1),
      ∀ t, t < 5 → R x (s+t) → ¬ R y (s+t+M) := by
  intro x hx y hy t ht a b
  obtain ⟨_,_,u,v,w⟩ := right_exclusions period apart near hc s x hx
  obtain ⟨f,g,_⟩ := right_exclusions period apart near hc s y hy
  interval_cases t
  · exact f b
  · exact g b
  · exact u a
  · exact v a
  · exact w a

include period apart near sep hc in
theorem right_recursion (s d : ℕ) (cover : M ≤ 5+2*d) :
    (C 1 s).card + (C 1 (s+1)).card ≤ 2^d + (C 2 s).card := by
  have b := outside_window period apart near sep _ s 5 d cover
    (right_block period apart near hc s)
  have disj : Disjoint (C 1 s) (C 1 (s+1)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have h := ((in_first_run hc x s).mp hx).2
    have g := ((in_first_run hc x (s+1)).mp hy).1
    apply near x _ g
    rwa [show s+1+M+1=s+2+M by omega]
  rw [card_union_of_disjoint (disj.mono_left sdiff_subset)] at b
  have g := card_le_card_sdiff_add_card (s := C 1 s) (t := C 2 s)
  omega

include period hc in
theorem exists_highest (hm : 0 < M) :
    ∃ t, ∀ u, (C 1 u).card ≤ (C 1 (t+1)).card := by
  let f := fun t => (C 1 t).card
  have b : BddAbove (Set.range f) := by
    refine ⟨N,?_⟩
    rintro _ ⟨i,rfl⟩
    simpa only [f,Fintype.card_fin] using card_le_univ (C 1 i)
  obtain ⟨_,⟨i,rfl⟩,h⟩ := b.exists_isGreatest_of_nonempty (Set.range_nonempty f)
  refine ⟨i+M+M-1,fun u => ?_⟩
  rw [show i+M+M-1+1=i+M+M by omega,chain_period period hc]
  exact h (Set.mem_range_self u)

include period apart near sep hc in
lemma run_cap {n : ℕ} (hn : 5 ≤ n) (hm : M = 2*n-1) (s j : ℕ) (hj : j+2 ≤ n) :
    (C j s).card ≤ 2^(n-j-2) := by
  have h := run_union_bound period apart near sep hc (s+M+M-1) j (n-j-2) (by omega)
  rw [show s+M+M-1+1=s+M+M by omega,chain_period period hc] at h
  exact (card_le_card subset_union_left).trans h

include period apart near sep hc in
theorem excess_bounds {n : ℕ} (hn : 5 ≤ n) (hm : M = 2*n-1)
    {e : ℕ} (size : N = 5*2^(n-3) + e) :
    3*e ≤ 2^(n-3) ∧ ∀ s,
      2^(n-3)+e ≤ (C 1 s).card + (C 1 (s+M)).card := by
  constructor
  · have h := two_thirds_rays period apart near sep hc hn hm
    have p : 2^(n+1) = 16*2^(n-3) := by
      rw [show n+1=n-3+4 by omega,pow_add]
      ring
    omega
  · intro s
    have h := first_window_bound period apart near sep hc s (n-2) (by omega)
    rw [show n-2=n-3+1 by omega,pow_succ] at h
    omega

include period apart near sep hc in
theorem adjacent_runs {n : ℕ} (hn : 5 ≤ n) (hm : M = 2*n-1) (s : ℕ) :
    (C 1 s).card + (C 1 (s+1)).card ≤ 2^(n-3) +
      min (C 2 s).card (C 2 (s+M-1)).card := by
  have h := run_recursion period apart near sep hc (s+M+M-1) 1 (n-3) (by decide)
    (by omega)
  rw [show s+M+M-1+1=s+M+M by omega, show s+M+M-1+2=s+1+M+M by omega,
    show s+M+M-1+M=s+M-1+M+M by omega, chain_period period hc, chain_period period hc,
    chain_period period hc,show 1+1=2 by decide] at h
  have b := right_recursion period apart near sep hc s (n-3) (by omega)
  omega

include period apart near sep hc in
theorem peak_flanks {n : ℕ} (hn : 5 ≤ n) (hm : M = 2*n-1)
    {e : ℕ} (size : N = 5*2^(n-3) + e) (t : ℕ)
    (peak : ∀ s, (C 1 s).card ≤ (C 1 (t+1)).card) :
    e ≤ (C 2 t).card ∧ e ≤ (C 2 (t+M)).card ∧
    e ≤ (C 2 (t+1)).card ∧ e ≤ (C 2 (t+M-1)).card := by
  have low := (excess_bounds period apart near sep hc hn hm size).2
  have a := low t
  have b := low (t+2)
  have a' := peak (t+M)
  have b' := peak (t+2+M)
  have u := adjacent_runs period apart near sep hc hn hm t
  have v := adjacent_runs period apart near sep hc hn hm (t+1)
  rw [show t+1+M-1=t+M by omega,show t+1+1=t+2 by omega] at v
  omega

include period apart near sep hc in
theorem force_extensions {n : ℕ} (hn : 5 ≤ n) (hm : M = 2*n-1)
    {e : ℕ} (size : N = 5*2^(n-3) + e) (s : ℕ) :
    (e ≤ (C 2 s).card ∧ e ≤ (C 2 (s+M-1)).card) ∨
    (e ≤ (C 2 (s+M)).card ∧ e ≤ (C 2 (s+M+M-1)).card) := by
  have low := (excess_bounds period apart near sep hc hn hm size).2
  have a := low s
  have b := low (s+1)
  have u := adjacent_runs period apart near sep hc hn hm s
  have v := adjacent_runs period apart near sep hc hn hm (s+M)
  rw [show s+M+1=s+1+M by omega] at v
  omega

include rev tot in
lemma cut_edge (x y : Fin N) (hxy : x ≠ y) (s : ℕ) :
    ∃ u, s ≤ u ∧ u < s+M ∧ (D x y u ∨ D y x u) := by
  induction s with
  | zero =>
    obtain ⟨u,hu,h⟩ := tot _ _ hxy
    exact ⟨u,by omega,by omega,h⟩
  | succ s ih =>
    obtain ⟨u,hl,hr,h⟩ := ih
    by_cases e : s = u
    · subst u
      refine ⟨s+M,by omega,by omega,?_⟩
      exact h.elim (fun a => Or.inr (rev _ _ _ a)) (fun b => Or.inl (rev _ _ _ b))
    · exact ⟨u,by omega,by omega,h⟩

include period apart near hc in
lemma peak_block (x : Fin N) (hx : x ∈ C 1 (t+1)) (y : Fin N) (hy : y ∈ C 1 (t+1)) :
    ∀ u, u < 5 → R x (t+u) → ¬ R y (t+u+M) :=
  right_block period apart near hc t x (mem_union_right _ hx) y (mem_union_right _ hy)

include period apart near sep hc code in
lemma peak_inj (cover : M ≤ 5+2*d) :
    Set.InjOn f (C 1 (t+1)) := by
  have e : f = fun x i => decide (R x (t+5+2*i.val) ∨ R x (t+5+2*i.val+1)) :=
    funext fun x => funext (code x)
  rw [e]
  exact outside_inj period apart near sep _ t 5 d cover (peak_block period apart near hc)

include period apart near inc rev code in
lemma outside_edge (cover : M ≤ 5+2*d)
    {x y : Fin N}
    {u : ℕ} (lo : t+5 ≤ u) (hr : u < t+M) (h : D x y u) :
    ∃ i, f x i = true ∧ f y i = false ∧
      (u = t+5+2*i.val ∨ u = t+5+2*i.val+1) := by
  have a := inc x y _ h
  have b := inc y x _ (rev x y _ h)
  let i : Fin d := ⟨(u - (t+5))/2, by omega⟩
  have hi : i.val = (u - (t+5))/2 := rfl
  obtain ⟨r,s⟩ := bit_sep period apart near x y (t+5+2*i.val) u (by omega) (by omega) a b
  refine ⟨i,?_,?_,by omega⟩
  · rw [code,decide_eq_true r]
  · rw [code,decide_eq_false s]

include period apart near hc inc rev code in
lemma locate_edge (cover : M ≤ 5+2*d)
    {x y : Fin N} (hx : x ∈ C 1 (t+1)) (hy : y ∈ C 1 (t+1))
    {u : ℕ} (hl : t ≤ u) (hr : u < t+M) (h : D x y u) :
    ∃ i, f x i = true ∧ f y i = false ∧
      (u = t+5+2*i.val ∨ u = t+5+2*i.val+1) := by
  have a := inc x y _ h
  have b := inc y x _ (rev x y _ h)
  have lo : t+5 ≤ u := by
    by_contra! e
    have p := peak_block period apart near hc _ hx _ hy (u-t) (by omega)
    rw [Nat.add_sub_of_le hl] at p
    exact p a b
  exact outside_edge period apart near inc rev code cover lo hr h

/- Each cube edge in the image certifies a directed edge of the original
labelling in a prescribed pair of consecutive directions. -/
include period apart near hc inc rev tot code in
theorem forced_edge (cover : M ≤ 5+2*d)
    (x : Fin N) (hx : x ∈ C 1 (t+1)) (y : Fin N) (hy : y ∈ C 1 (t+1))
    (i : Fin d) (a : f x i = true) (b : f y i = false)
    (eq : ∀ j, j ≠ i → f x j = f y j) :
    D x y (t+5+2*i.val) ∨ D x y (t+5+2*i.val+1) := by
  have hxy : x ≠ y := by rintro rfl; rw [b] at a; contradiction
  obtain ⟨u,hl,hr,h|h⟩ := cut_edge rev tot _ _ hxy t
  · obtain ⟨j,p,q,v⟩ := locate_edge period apart near hc inc rev code cover hx hy hl hr h
    have e : j = i := by
      by_contra ne
      rw [eq j ne,q] at p
      contradiction
    subst j
    rcases v with rfl|rfl
    · exact Or.inl h
    · exact Or.inr h
  · obtain ⟨j,p,q,_⟩ := locate_edge period apart near hc inc rev code cover hy hx hl hr h
    by_cases e : j=i
    · rw [e,b] at p
      contradiction
    · rw [eq j e,p] at q
      contradiction

include period apart near sep hc code in
theorem occupied_codes (cover : M ≤ 5+2*d) :
    ((C 1 (t+1)).image f).card = (C 1 (t+1)).card :=
  card_image_of_injOn (peak_inj period apart near sep hc code cover)

include period apart near sep hc code in
theorem full_peak (cover : M ≤ 5+2*d) (size : (C 1 (t+1)).card = 2^d) :
    ∀ w, ∃ x ∈ C 1 (t+1), f x = w := by
  have h : (C 1 (t+1)).image f = univ := by
    rw [← card_eq_iff_eq_univ,occupied_codes period apart near sep hc code cover,size]
    simp
  intro w
  apply mem_image.mp
  rw [h]
  exact mem_univ _

lemma common_codes (U V : Finset (Fin d → Bool)) :
    U.card + V.card ≤ 2^d + (U ∩ V).card := by
  have h := card_union_add_card_inter U V
  have b : (U ∪ V).card ≤ 2^d := by
    simpa [Fintype.card_fun] using card_le_univ (U ∪ V)
  omega

/- At least 2|P| - 2^d endpoints survive each bit flip. In particular when
the peak has more than half the cube, every coordinate has an actual edge. -/
include period apart near sep hc code in
theorem flip_count (cover : M ≤ 5+2*d) (i : Fin d) :
    let V := (C 1 (t+1)).image f
    let flip := fun (w : Fin d → Bool) j => if j = i then !(w j) else w j
    2*(C 1 (t+1)).card ≤ 2^d + (V ∩ V.image flip).card := by
  intro V flip
  have inv : Function.Involutive flip := by
    intro w
    funext j
    by_cases e : j = i <;> simp [flip,e]
  have b := common_codes V (V.image flip)
  rw [card_image_of_injective _ inv.injective] at b
  have v : V.card = (C 1 (t+1)).card :=
    occupied_codes period apart near sep hc code cover
  omega

include period apart near sep hc inc rev tot code in
theorem peak_directions (cover : M ≤ 5+2*d) (big : 2^d < 2*(C 1 (t+1)).card)
    (i : Fin d) : ∃ x ∈ C 1 (t+1), ∃ y ∈ C 1 (t+1),
      D x y (t+5+2*i.val) ∨ D x y (t+5+2*i.val+1) := by
  let V := (C 1 (t+1)).image f
  let flip := fun (w : Fin d → Bool) j => if j = i then !(w j) else w j
  have h : 2*(C 1 (t+1)).card ≤ 2^d + (V ∩ V.image flip).card :=
    flip_count period apart near sep hc code cover i
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (V ∩ V.image flip).card by omega)
  obtain ⟨uV,a⟩ := mem_inter.mp hu
  obtain ⟨w,wV,rfl⟩ := mem_image.mp a
  obtain ⟨x,hx,ex⟩ := mem_image.mp wV
  obtain ⟨y,hy,ey⟩ := mem_image.mp uV
  have eq (j : Fin d) (ne : j ≠ i) : f x j = f y j := by
    rw [ex,ey]
    simp [flip,ne]
  have ne : f y i = !(f x i) := by rw [ex,ey]; simp [flip]
  have step := forced_edge period apart near hc inc rev tot code cover
  cases b : f x i with
  | false =>
    rw [b] at ne
    exact ⟨y,hy,x,hx,step y hy x hx i ne b (fun j h => (eq j h).symm)⟩
  | true =>
    rw [b] at ne
    exact ⟨x,hx,y,hy,step x hx y hy i b ne eq⟩

include period apart near sep hc code in
theorem opposite_inj (cover : M ≤ 5+2*d) :
    Set.InjOn f (C 1 (t+1+M)) := by
  have e : f = fun x i => decide (R x (t+5+2*i.val) ∨ R x (t+5+2*i.val+1)) :=
    funext fun x => funext (code x)
  rw [e, show t+1+M=t+M+1 by omega]
  apply outside_inj period apart near sep _ t 5 d cover
  intro x hx y hy i hi a b
  have p := peak_block period apart near hc y hy x hx i hi
  rw [show t+M+i=t+i+M by omega,period] at p
  exact p b a

include period apart near sep hc code in
theorem opposite_overlap (cover : M ≤ 5+2*d) :
    (C 1 (t+1)).card + (C 1 (t+1+M)).card ≤
      2^d + ((C 1 (t+1)).image f ∩ (C 1 (t+1+M)).image f).card := by
  have h := common_codes ((C 1 (t+1)).image f) ((C 1 (t+1+M)).image f)
  rw [card_image_of_injOn (peak_inj period apart near sep hc code cover),
    card_image_of_injOn (opposite_inj period apart near sep hc code cover)] at h
  exact h

include period apart near inc rev tot code in
theorem equal_code_edge (cover : M ≤ 5+2*d)
    {x y : Fin N} (hxy : x ≠ y) (eq : f x = f y) :
    ∃ u, t ≤ u ∧ u < t+5 ∧ (D x y u ∨ D y x u) := by
  obtain ⟨u,hl,hr,h⟩ := cut_edge rev tot x y hxy t
  refine ⟨u,hl,?_,h⟩
  by_contra! lo
  rcases h with a|a
  · obtain ⟨i,p,q,_⟩ := outside_edge period apart near inc rev code cover lo hr a
    rw [eq,q] at p
    contradiction
  · obtain ⟨i,p,q,_⟩ := outside_edge period apart near inc rev code cover lo hr a
    rw [eq,p] at q
    contradiction

/- A coincident code across the two orientations forces the actual edge
into just four directions, two on each side of the missing middle. -/
include period apart near hc inc rev tot code in
theorem opposite_edge (cover : M ≤ 5+2*d)
    (x : Fin N) (hx : x ∈ C 1 (t+1)) (y : Fin N) (hy : y ∈ C 1 (t+1+M))
    (eq : f x = f y) :
    D x y t ∨ D x y (t+1) ∨ D y x (t+3) ∨ D y x (t+4) := by
  have hxy : x ≠ y := by
    rintro rfl
    exact apart _ _ ((in_first_run hc _ _).mp hx).1 ((in_first_run hc _ _).mp hy).1
  obtain ⟨u,l,r,h|h⟩ := equal_code_edge period apart near inc rev tot code cover hxy eq
  · obtain ⟨_,_,a,b,c⟩ := right_exclusions period apart near hc t x (mem_union_right _ hx)
    rcases show u=t ∨ u=t+1 ∨ u=t+2 ∨ u=t+3 ∨ u=t+4 by omega with
      rfl|rfl|rfl|rfl|rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact (a (inc _ _ _ h)).elim
    · exact (b (inc _ _ _ h)).elim
    · exact (c (inc _ _ _ h)).elim
  · obtain ⟨a,b,_⟩ := right_exclusions period apart near hc t x (mem_union_right _ hx)
    have z := inc _ _ _ (rev _ _ _ h)
    rcases show u=t ∨ u=t+1 ∨ u=t+2 ∨ u=t+3 ∨ u=t+4 by omega with
      rfl|rfl|rfl|rfl|rfl
    · exact (a z).elim
    · exact (b z).elim
    · exfalso
      apply near _ _ ((in_first_run hc _ _).mp hx).1
      rwa [show t+1+M+1=t+2+M by omega]
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

include rev unique in
lemma cut_antisymm {x y : Fin N} {c i j : ℕ}
    (li : c ≤ i) (hi : i < c+M) (lj : c ≤ j) (hj : j < c+M)
    (a : D x y i) (b : D y x j) : False := by
  apply unique _ _ _ (i+M-j) (by omega) (by omega) b
  rw [show j+(i+M-j)=i+M by omega]
  exact rev _ _ _ a

include rev tot unique acyclic in
theorem cut_trans ⦃x y z : Fin N⦄ ⦃c i j : ℕ⦄
    (li : c ≤ i) (hi : i < c+M) (lj : c ≤ j) (hj : j < c+M)
    (a : D x y i) (b : D y z j) : ∃ k, c ≤ k ∧ k < c+M ∧ D x z k := by
  have h : x ≠ z := by
    rintro rfl
    exact cut_antisymm rev unique li hi lj hj a b
  obtain ⟨k,l,r,p|p⟩ := cut_edge rev tot _ _ h c
  · exact ⟨k,l,r,p⟩
  · exfalso
    apply acyclic x y z c (i-c) (j-c) (k-c) (by omega) (by omega) (by omega)
    · rwa [Nat.add_sub_of_le li]
    · rwa [Nat.add_sub_of_le lj]
    · rwa [Nat.add_sub_of_le l]

/- In an arc of length at most a half-turn, directed edges are transitive.
Intersect the order of the half-turn starting there with the reverse
order of the half-turn starting just past the arc. -/
include rev tot unique acyclic in
theorem arc_trans {x y z : Fin N} {c i j L : ℕ} (hm : L ≤ M)
    (li : c ≤ i) (hi : i < c+L) (lj : c ≤ j) (hj : j < c+L)
    (a : D x y i) (b : D y z j) : ∃ k, c ≤ k ∧ k < c+L ∧ D x z k := by
  have tr := cut_trans rev tot unique acyclic
  obtain ⟨k,l,r,p⟩ := tr li (by omega) lj (by omega) a b
  refine ⟨k,l,?_,p⟩
  by_contra! g
  obtain ⟨u,h₁,h₂,q⟩ := tr (c := c+L) (by omega) (by omega) (by omega) (by omega)
    (rev _ _ _ b) (rev _ _ _ a)
  exact cut_antisymm rev unique g (by omega) h₁ h₂ p q

include period apart near hc inc rev tot unique acyclic in
theorem no_bridge (hm : 5 ≤ M) {x y w z : Fin N}
    (hy : y ∈ C 1 (t+1)) (hw : w ∈ C 1 (t+1))
    (a : D x y (t+4)) (b : D w z t) (g : D z x (t+2)) : False := by
  obtain ⟨u,l,r,h⟩ := arc_trans rev tot unique acyclic hm (le_refl t) (by omega)
    (by omega) (by omega) b g
  obtain ⟨v,l',r',h'⟩ := arc_trans rev tot unique acyclic hm l r (by omega) (by omega) h a
  have p := peak_block period apart near hc w hw y hy (v-t) (by omega)
  rw [Nat.add_sub_of_le l'] at p
  exact p (inc _ _ _ h') (inc _ _ _ (rev _ _ _ h'))

include period apart near hc inc rev tot code in
theorem left_match (cover : M ≤ 5+2*d)
    {x y : Fin N} (hx : x ∈ C 1 t) (hy : y ∈ C 1 (t+1))
    (eq : f x = f y) : D x y (t+4) := by
  obtain ⟨a,b⟩ := (in_first_run hc _ _).mp hx
  obtain ⟨p,q,r,s,u⟩ := right_exclusions period apart near hc t y (mem_union_right _ hy)
  have hxy : x ≠ y := by
    rintro rfl
    apply near _ _ ((in_first_run hc _ _).mp hy).1
    rwa [show t+1+M+1=t+2+M by omega]
  obtain ⟨i,l,h,g|g⟩ := equal_code_edge period apart near inc rev tot code cover hxy eq
  · have c := inc _ _ _ g
    have e := inc _ _ _ (rev _ _ _ g)
    rcases show i=t ∨ i=t+1 ∨ i=t+2 ∨ i=t+3 ∨ i=t+4 by omega with
      rfl|rfl|rfl|rfl|rfl
    · exact (p e).elim
    · exact (q e).elim
    · exact (apart _ _ c b).elim
    · exact (near_prev period near x (t+2) c b).elim
    · exact g
  · have c := inc _ _ _ g
    have e := inc _ _ _ (rev _ _ _ g)
    exfalso
    rcases show i=t ∨ i=t+1 ∨ i=t+2 ∨ i=t+3 ∨ i=t+4 by omega with
      rfl|rfl|rfl|rfl|rfl
    · exact apart _ _ a e
    · apply near _ _ a
      rwa [show t+M+1=t+1+M by omega]
    · exact r c
    · exact s c
    · exact u c

include period apart near hc inc rev tot code in
theorem right_match (cover : M ≤ 5+2*d)
    {w z : Fin N} (hw : w ∈ C 1 (t+1)) (hz : z ∈ C 1 (t+2))
    (eq : f z = f w) : D w z t := by
  obtain ⟨a,b⟩ := (in_first_run hc _ _).mp hz
  rw [show t+2+2+M=t+4+M by omega] at b
  obtain ⟨p,q,r,s,u⟩ := right_exclusions period apart near hc t w (mem_union_right _ hw)
  have hwz : w ≠ z := by rintro rfl; exact r a
  obtain ⟨i,l,h,g|g⟩ := equal_code_edge period apart near inc rev tot code cover hwz eq.symm
  · have c := inc _ _ _ g
    have e := inc _ _ _ (rev _ _ _ g)
    rcases show i=t ∨ i=t+1 ∨ i=t+2 ∨ i=t+3 ∨ i=t+4 by omega with
      rfl|rfl|rfl|rfl|rfl
    · exact g
    · exact (near_prev period near z (t+1) a e).elim
    · exact (r c).elim
    · exact (s c).elim
    · exact (u c).elim
  · have c := inc _ _ _ g
    have e := inc _ _ _ (rev _ _ _ g)
    exfalso
    rcases show i=t ∨ i=t+1 ∨ i=t+2 ∨ i=t+3 ∨ i=t+4 by omega with
      rfl|rfl|rfl|rfl|rfl
    · exact p e
    · exact q e
    · apply near _ _ ((in_first_run hc _ _).mp hw).1
      rwa [show t+1+M+1=t+2+M by omega]
    · apply near _ _ c
      rwa [show t+3+M+1=t+4+M by omega]
    · exact apart _ _ c b

include period apart near hc inc rev tot code unique acyclic in
theorem bridge_cover (hm : 5 ≤ M) (cover : M ≤ 5+2*d)
    (x : Fin N) (hx : x ∈ C 1 t) (z : Fin N) (hz : z ∈ C 1 (t+2)) (edge : D z x (t+2)) :
    f x ∉ (C 1 (t+1)).image f ∨ f z ∉ (C 1 (t+1)).image f := by
  by_contra! h
  obtain ⟨y,hy,e⟩ := mem_image.mp h.1
  obtain ⟨w,hw,g⟩ := mem_image.mp h.2
  have a := left_match period apart near hc inc rev tot code cover hx hy e.symm
  have b := right_match period apart near hc inc rev tot code cover hw hz g.symm
  exact no_bridge period apart near hc inc rev tot unique acyclic hm hy hw a b edge

include period apart near hc inc rev in
lemma avoid_run {x y : Fin N} {s u : ℕ}
    (hx : x ∈ C 1 s) (hy : y ∈ C 1 s) (h : D x y u) : u+1 < s ∨ s+4 ≤ u := by
  obtain ⟨_,b⟩ := (in_first_run hc _ _).mp hx
  obtain ⟨a,_⟩ := (in_first_run hc _ _).mp hy
  have p := inc _ _ _ h
  have q := inc _ _ _ (rev _ _ _ h)
  by_contra! g
  rcases show u+1=s ∨ u=s ∨ u=s+1 ∨ u=s+2 ∨ u=s+3 by omega with e|rfl|rfl|rfl|rfl
  · subst s
    exact near_prev period near y u a q
  · exact apart _ _ a q
  · apply near _ _ a
    rwa [show s+M+1=s+1+M by omega]
  · exact apart _ _ p b
  · exact near_prev period near x (s+2) p b

include period apart near sep hc inc rev tot code in
theorem absent_count (cover : M ≤ 5+2*d)
    (s : ℕ) (side : s = t ∨ s = t+2) :
    ((C 1 s).filter (fun x => f x ∉ (C 1 (t+1)).image f)).card ≤
      2*(2^d - (C 1 (t+1)).card) := by
  let V := (C 1 (t+1)).image f
  let v := if s = t then t+4 else t
  let g := fun x => (decide (R x v), f x)
  let S := (C 1 s).filter (fun x => f x ∉ V)
  have opposite {x y : Fin N} (hx : x ∈ C 1 s) (hy : y ∈ C 1 s) {u : ℕ}
      (lo : t ≤ u) (hi : u < t+5) (h : D x y u) : g x ≠ g y := by
    have a := avoid_run period apart near hc inc rev hx hy h
    have e : u = v := by unfold v; split <;> omega
    subst u
    have r := inc _ _ _ h
    have b : ¬ R y v := fun q => apart _ _ q (inc _ _ _ (rev _ _ _ h))
    simp only [g,decide_eq_true r,decide_eq_false b]
    simp
  have bound : S.card ≤ ((univ : Finset Bool) ×ˢ Vᶜ).card := by
    apply card_le_card_of_injOn g
    · intro x hx
      exact mem_product.mpr ⟨mem_univ _,mem_compl.mpr (mem_filter.mp hx).2⟩
    · intro x hx y hy e
      by_contra ne
      have a := (mem_filter.mp hx).1
      have b := (mem_filter.mp hy).1
      have p : f x = f y := congrArg Prod.snd e
      obtain ⟨u,l,r,h|h⟩ := equal_code_edge period apart near inc rev tot code cover ne p
      · exact opposite a b l r h e
      · exact opposite b a l r h e.symm
  have vc : V.card = (C 1 (t+1)).card := occupied_codes period apart near sep hc code cover
  rw [card_product,card_univ,card_compl,vc] at bound
  simpa [S,V] using bound

end Directions

lemma normalized (h₁ : H1) (h₂ : H2) {n N e : ℕ}
    (hn : 8 ≤ n) (pos : 0 < e) (size : N = 5*2^(n-3)+e)
    (D : Fin N → Fin N → ℕ → Prop) :
    let M := 2*n-1
    (∀ x y, x ≠ y → ∃ s < M, D x y s ∨ D y x s) →
    (∀ x y s, D x y (s+M) ↔ D y x s) →
    (∀ x y s i, 0 < i → i < M+M → D x y s → ¬ D x y (s+i)) →
    (∀ x y z c i j k, i < M → j < M → k < M →
      D x y (c+i) → D y z (c+j) → D z x (c+k) → False) →
    ∀ R : Fin N → ℕ → Prop, (∀ x s, R x s ↔ ∃ y, D x y s) →
    (∀ x s, R x s → ¬ R x (s+M)) →
    (∀ x s, R x s → ¬ R x (s+M+1)) →
    let C (j s : ℕ) := univ.filter (fun x => ∀ i ≤ j, R x (s+2*i+i*M))
    (∀ s, (C 1 s).card ≤ (C 1 1).card) → False := by
  intro M tot swap uniq nc R rays apart near C peak
  have hm : M = 2*n-1 := rfl
  have h5 : 5 ≤ n := by omega
  have cover : M ≤ 5+2*(n-3) := by omega
  have inc (x y : Fin N) (u : ℕ) (h : D x y u) : R x u := (rays x u).mpr ⟨y,h⟩
  have rev (x y : Fin N) (u : ℕ) : D x y u → D y x (u+M) := (swap y x u).mpr
  have per (x : Fin N) (s : ℕ) : R x (s+M+M) ↔ R x s := by
    simp only [rays,swap]
  have sep (x y : Fin N) (ne : x ≠ y) :
      ∃ s < M, (R x s ∧ R y (s+M)) ∨ (R y s ∧ R x (s+M)) := by
    obtain ⟨s,hs,a|a⟩ := tot x y ne
    · exact ⟨s,hs,Or.inl ⟨inc _ _ _ a,inc _ _ _ (rev _ _ _ a)⟩⟩
    · exact ⟨s,hs,Or.inr ⟨inc _ _ _ a,inc _ _ _ (rev _ _ _ a)⟩⟩
  have hc (j s : ℕ) (x : Fin N) : x ∈ C j s ↔ ∀ i ≤ j, R x (s+2*i+i*M) := by
    simp only [C,mem_filter,mem_univ,true_and]
  let F (t : ℕ) (x : Fin N) (i : Fin (n-3)) :=
    decide (R x (t+5+2*i.val) ∨ R x (t+5+2*i.val+1))
  have code (t : ℕ) (x : Fin N) (i : Fin (n-3)) :
      F t x i = decide (R x (t+5+2*i.val) ∨ R x (t+5+2*i.val+1)) := rfl
  obtain ⟨small,low⟩ := excess_bounds per apart near sep hc h5 hm size
  have adj := adjacent_runs per apart near sep hc h5 hm
  have flanks := peak_flanks per apart near sep hc h5 hm size 0 peak
  simp only [zero_add] at flanks
  have covers (s : ℕ) := bridge_cover per apart near hc inc rev tot (code s) uniq nc
    (by omega) cover
  have counts (s : ℕ) := absent_count per apart near sep hc inc rev tot (code s) cover
  have inj := peak_inj per apart near sep hc (code 0) cover
  have inj' := opposite_inj per apart near sep hc (code 0) cover
  have overlap : e ≤ ((C 1 1).image (F 0) ∩ (C 1 (1+M)).image (F 0)).card := by
    have a := opposite_overlap per apart near sep hc (code 0) cover
    have b := low 1
    simp only [zero_add] at a
    omega
  have opp := opposite_edge per apart near hc inc rev tot (code 0) cover
  have step := forced_edge per apart near hc inc rev tot (code 0) cover
  have cap : (C 1 1).card ≤ 2^(n-3) := by
    have a := run_cap per apart near sep hc h5 hm 1 1 (by omega)
    rwa [show n-1-2=n-3 by omega] at a
  rcases cap.eq_or_lt with full|hole
  · have all := full_peak per apart near sep hc (code 0) cover full
    have a (x : Fin N) (hx : x ∈ C 1 0) : ∃ y ∈ C 1 1, D x y 4 := by
      obtain ⟨y,hy,r⟩ := all (F 0 x)
      exact ⟨y,hy,left_match per apart near hc inc rev tot (code 0) cover hx hy r.symm⟩
    have b (z : Fin N) (hz : z ∈ C 1 2) : ∃ w ∈ C 1 1, D w z 0 := by
      obtain ⟨w,hw,r⟩ := all (F 0 z)
      exact ⟨w,hw,right_match per apart near hc inc rev tot (code 0) cover hw hz r.symm⟩
    apply h₁ hn pos size small D tot swap uniq nc R rays apart near
      low peak adj flanks covers counts inj inj' overlap opp step full all a b
    intro x hx z hz edge
    obtain ⟨y,hy,p⟩ := a x hx
    obtain ⟨w,hw,q⟩ := b z hz
    exact no_bridge per apart near hc inc rev tot uniq nc (t := 0) (by omega) hy hw p q edge
  · have dense : 2^(n-3)+e ≤ 2*(C 1 1).card := by
      have a := low 1
      have b := peak (1+M)
      omega
    have dir := peak_directions per apart near sep hc inc rev tot (code 0) cover
      (show 2^(n-3) < 2*(C 1 1).card by omega)
    have flips := flip_count per apart near sep hc (code 0) cover
    exact h₂ hn pos size small D tot swap uniq nc R rays apart near
      low peak adj flanks covers counts inj inj' overlap opp step dense hole dir flips

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1_H2_R1.H3 := by
  intro h₁ h₂ n N hn _ a tb gap right left _
  let M := 2*n-1
  have hm : 0 < M := by unfold M; omega
  let D (x y : Fin N) (s : ℕ) :=
    (x < y ∧ (a x y : ℕ) = s % (M+M)) ∨ (y < x ∧ (a y x : ℕ)+M = s % (M+M))
  have ed (x y : Fin N) (s : ℕ) : D x y s ↔
      (x < y ∧ (a x y : ℕ) = s % (M+M)) ∨ (y < x ∧ (a y x : ℕ)+M = s % (M+M)) := Iff.rfl
  let R (x : Fin N) (s : ℕ) := ∃ y, D x y s
  have ray (x : Fin N) (s : ℕ) : R x s ↔ ∃ y,
      (x < y ∧ (a x y : ℕ) = s % (M+M)) ∨ (y < x ∧ (a y x : ℕ)+M = s % (M+M)) := Iff.rfl
  have rev := edge_reverse ed hm
  have avo := ray_avoid gap right left ray hm
  let C (j s : ℕ) := univ.filter (fun x : Fin N => ∀ i ≤ j, R x (s+2*i+i*M))
  have hc (j s : ℕ) (x : Fin N) : x ∈ C j s ↔ ∀ i ≤ j, R x (s+2*i+i*M) := by
    simp only [C,mem_filter,mem_univ,true_and]
  obtain ⟨t,peak⟩ := exists_highest (ray_period ray) hc hm
  by_contra! big
  have p : 2^(n-1) = 4*2^(n-3) := by
    rw [show n-1=n-3+2 by omega,pow_add]
    ring
  let e := N - 5*2^(n-3)
  have pos : 0 < e := by unfold e; omega
  have size : N = 5*2^(n-3)+e := by unfold e; omega
  refine normalized h₁ h₂ hn pos size (fun x y s => D x y (t+s))
    ?_ ?_ ?_ ?_ (fun x s => R x (t+s)) (fun _ _ => Iff.rfl) ?_ ?_ ?_
  · intro x y ne
    obtain ⟨u,l,r,h⟩ := cut_edge rev (edge_total ed) _ _ ne t
    refine ⟨u-t,by omega,?_⟩
    rwa [Nat.add_sub_of_le l]
  · intro x y s
    change D x y (t+(s+M)) ↔ D y x (t+s)
    rw [← Nat.add_assoc]
    constructor
    · intro h
      have b := rev _ _ _ h
      rwa [ed,Nat.add_assoc (t+s),Nat.add_mod_right,← ed] at b
    · exact rev y x _
  · intro x y s i hi hi' h
    rw [← Nat.add_assoc]
    exact edge_single ed x y _ i hi hi' h
  · intro x y z c i j k hi hj hk a₁ a₂ a₃
    rw [← Nat.add_assoc] at a₁ a₂ a₃
    exact no_cycle ed tb _ _ _ _ _ _ _ hi hj hk a₁ a₂ a₃
  · intro x s h
    rw [← Nat.add_assoc]
    exact avo x _ 0 (by decide) h
  · intro x s h
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact avo x _ 1 (by decide) h
  · intro s
    simpa only [C,M,Nat.add_assoc] using peak (t+s)

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1_H2_R1_H3_R1
