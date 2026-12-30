import OMAReductions.R_shuffle_square_two_cuts_R2_H1_R1_H2_R1

-- Reduction shuffle-square-two-cuts.R2.H1.R1.H2.R1.H2.R1 of step shuffle-square-two-cuts.R2.H1.R1.H2.R1.H2
-- Credit: @xterLeVrai

-- Credit: @nlhoahiep (formal statement), @djinyus (R2, price reduction and midpoint)
-- Credit: @bdolan02 (sibling fixed-word correspondence; no proof imported)
-- Source: https://arxiv.org/abs/2503.22043 (Grytczuk, Pawlik, Ruciński, section 6.3)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/356125 (statement)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373937 (matching)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384556 (gap prices)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/393918
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/395450 (sibling)
-- Source: https://github.com/djinyus/two-cuts-eight-ones/pull/1 (GapRepair, tie criterion)

/-!
A component obstruction for rounding a split zero.

Vertices are positions in x0y0z. The inserted sites a,b have degree two;
ordinary zeros have degree four and ones are isolated. R and B count
the two colors among the first j ones. An edge can pair two zeros
exactly when their opposite-color ranks agree.

The two open steps are the fixed-order certificate and a repair under
a simultaneous obstruction. The point of the reduction is that a
global tie is not enough: for EACH supported marking a SINGLE signed
price has to alternate on EVERY matching. In each matching the sites
must communicate and their component must balance. More strongly,
combine the supports of ALL matchings for this marking, and take the
component of the first site. Even the unused compatible pairs inside
this set must respect a common bipartition: use the two failed
placements to obtain opposite prices throughout the component.

Monotonicity then confines the entire component to one strict side
of the rank diagonal. The two sites have distinct gap indices and
neither can be at the outer boundary. This rules out a missing one
in any of x, y, z without a separate small-word search.
-/

namespace OMA.R_shuffle_square_two_cuts_R2_H1_R1_H2_R1_H2_R1

open Finset OMA.S_shuffle_square_two_cuts
open scoped Classical

/-- Fixed order only. Pair the copies at the midpoint; conversely,
each active position and its image in a compatible permutation give
one pair, so every active position supplies two copies. No prices. -/
def H1 : Prop :=
  let E : List (Fin 2) → List (Fin 2) := fun w => w.flatMap fun a => if a = 0 then [0,0] else [1]
  ∀ x y z : List (Fin 2),
    let v : List (Fin 2) := x ++ [(0 : Fin 2)] ++ y ++ [(0 : Fin 2)] ++ z
    let I := Fin v.length
    let a : I := ⟨x.length, by simp [v]⟩
    let b : I := ⟨x.length + 1 + y.length, by simp [v]; omega⟩
    let g := fun i : I => if i ≠ a ∧ i ≠ b ∧ v.get i = (0 : Fin 2) then (1:ℕ) else 0
    let k := fun i : I => (v.take i.val).count 1
    let ok := fun R B : ℕ → ℕ => Monotone R ∧ Monotone B ∧
      (∀ j, R j + B j = j) ∧ R (v.count 1) = B (v.count 1)
    let fit := fun (R B : ℕ → ℕ) (M : I → I → ℕ) =>
      (∀ i j, M i j = M j i) ∧
      (∀ i, ∑ j, M i j = 4*g i + (if i = a then 2 else 0) + (if i = b then 2 else 0)) ∧
      ∀ i j, 0 < M i j → R (k i) = B (k j) ∨ R (k j) = B (k i)
    let put := fun (R B : ℕ → ℕ) (t : I) =>
      let live := fun i => g i = 1 ∨ i = t
      ∃ f : I → I, Function.Injective f ∧ ∀ i, live i → live (f i) ∧
        (R (k i) = B (k (f i)) ∨ R (k (f i)) = B (k i))
    IsShuffleSquare (E (E x ++ [0] ++ E y ++ [0] ++ E z)) →
    (∃ R B, ok R B ∧ ∃ M, fit R B M) ∧
    (∀ R B, ok R B →
      (put R B a → IsShuffleSquare (E (x ++ [0] ++ y ++ z))) ∧
      (put R B b → IsShuffleSquare (E (x ++ y ++ [0] ++ z))))

/-- Repair only profiles with compatible signs for all realizations.
No prices, paths or matchings from a different marking can be mixed. -/
def H2 : Prop :=
  let E : List (Fin 2) → List (Fin 2) := fun w => w.flatMap fun a => if a = 0 then [0,0] else [1]
  ∀ x y z : List (Fin 2),
    let v : List (Fin 2) := x ++ [(0 : Fin 2)] ++ y ++ [(0 : Fin 2)] ++ z
    let I := Fin v.length
    let a : I := ⟨x.length, by simp [v]⟩
    let b : I := ⟨x.length + 1 + y.length, by simp [v]; omega⟩
    let g := fun i : I => if i ≠ a ∧ i ≠ b ∧ v.get i = (0 : Fin 2) then (1:ℕ) else 0
    let k := fun i : I => (v.take i.val).count 1
    let ok := fun R B : ℕ → ℕ => Monotone R ∧ Monotone B ∧
      (∀ j, R j + B j = j) ∧ R (v.count 1) = B (v.count 1)
    let fit := fun (R B : ℕ → ℕ) (M : I → I → ℕ) =>
      (∀ i j, M i j = M j i) ∧
      (∀ i, ∑ j, M i j = 4*g i + (if i = a then 2 else 0) + (if i = b then 2 else 0)) ∧
      ∀ i j, 0 < M i j → R (k i) = B (k j) ∨ R (k j) = B (k i)
    Odd ((x ++ y ++ z).count 0) →
    (∃ R B, ok R B ∧ ∃ M, fit R B M) →
    (∀ R B, ok R B → (∃ M, fit R B M) →
      let D := Relation.ReflTransGen (fun i j => ∃ M, fit R B M ∧ 0 < M i j) a
      ∃ p : I → ℤ, p a = -1 ∧ p b = 1 ∧ (∀ i, -1 ≤ p i ∧ p i ≤ 1) ∧
        (∀ i j, R (k i) = B (k j) → 0 ≤ p i + p j) ∧
        (∀ i, D i → p i = -1 ∨ p i = 1) ∧
        (∀ i j, D i → D j → R (k i) = B (k j) → p i + p j = 0) ∧
        (k a ≠ 0 ∧ k a ≠ k b ∧ k b ≠ v.count 1) ∧
        (∀ i, D i → R (k i) ≠ B (k i) ∧ (R (k i) < B (k i) ↔ R (k a) < B (k a))) ∧
        ∀ M, fit R B M →
          let C := Relation.ReflTransGen (fun i j => 0 < M i j) a
          (∀ i j, 0 < M i j → p i + p j = 0) ∧ C b ∧
          (∑ i, (g i : ℤ) * (if C i then p i else 0)) = 0) →
    ∀ w, (w = y ++ x ++ [0] ++ z ∨ w = x ++ [0] ++ z ++ y) →
    ∃ l m r : List (Fin 2), w = l ++ m ++ r ∧ ∃ σ : Equiv.Perm (Fin 3),
      IsShuffleSquare (E (List.ofFn fun i => ![l,m,r] (σ i)).flatten)

section
variable {V : Type} [Fintype V] [DecidableEq V] (a b : V)
  (g : V → ℕ) (M : V → V → ℕ)
  (hs : ∀ i j, M i j = M j i)
  (hd : ∀ i, ∑ j, M i j = 4*g i + (if i = a then 2 else 0) + (if i = b then 2 else 0))

/-- Hall's deficit is an integral price. Inactive positions only
match themselves, hence cancel from the deficit. The two inclusions
along each live edge give the desired nonnegative edge price. -/
lemma deficit (t : V) (K : V → V → Prop) (hg : ∀ i, g i = 0 ∨ g i = 1) (gt : g t = 0)
    (fail : ¬ ∃ f : V → V, Function.Injective f ∧ ∀ i, (g i = 1 ∨ i = t) →
      (g (f i) = 1 ∨ f i = t) ∧ (K i (f i) ∨ K (f i) i)) :
    ∃ p : V → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) ∧
      (∀ i j, K i j → 0 ≤ p i + p j) ∧ (∑ i, (g i : ℤ) * p i) + p t < 0 := by
  let live := fun i => g i = 1 ∨ i = t
  let r := fun i j => (live i ∧ live j ∧ (K i j ∨ K j i)) ∨ (¬ live i ∧ i = j)
  have bad : ¬ ∀ s : Finset V, s.card ≤ (univ.filter fun j => ∃ i ∈ s, r i j).card := by
    intro hall
    obtain ⟨f, inj, hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
    refine fail ⟨f, inj, ?_⟩
    intro i hi
    rcases hf i with h | h
    · exact h.2
    · exact (h.1 hi).elim
  obtain ⟨s, hs'⟩ := not_forall.mp bad
  let N := univ.filter fun j => ∃ i ∈ s, r i j
  have small : N.card < s.card := Nat.lt_of_not_ge hs'
  let c := fun (A : Finset V) (i : V) => if i ∈ A then (1 : ℤ) else 0
  let u := fun i => c N i - c s i
  let p := fun i => if live i then u i else 1
  have bound (i) : -1 ≤ p i ∧ p i ≤ 1 := by
    unfold p u c
    split_ifs <;> omega
  have inc (i j) (h : r i j) : c s i ≤ c N j := by
    by_cases hi : i ∈ s
    · have hj : j ∈ N := mem_filter.mpr ⟨mem_univ _, i, hi, h⟩
      simp [c, hi, hj]
    · simp only [c, if_neg hi]; split <;> omega
  refine ⟨p, bound, ?_, ?_⟩
  · intro i j hij
    by_cases hi : live i
    · by_cases hj : live j
      · have ij := inc i j (.inl ⟨hi, hj, .inl hij⟩)
        have ji := inc j i (.inl ⟨hj, hi, .inr hij⟩)
        simp only [p, if_pos hi, if_pos hj, u]
        omega
      · have pj : p j = 1 := if_neg hj
        have := bound i
        omega
    · have pi : p i = 1 := if_neg hi
      have := bound j
      omega
  · have wt (i) : (g i : ℤ) * p i + (if i = t then p i else 0) = u i := by
      by_cases it : i = t
      · subst i; simp [gt, p, live]
      rcases hg i with gi | gi
      · have off : ¬ live i := by simp [live, gi, it]
        have eq : i ∈ N ↔ i ∈ s := by
          constructor
          · intro hi
            obtain ⟨j, hj, h⟩ := (mem_filter.mp hi).2
            rcases h with h | h
            · exact (off h.2.1).elim
            · exact h.2 ▸ hj
          · exact fun hi => mem_filter.mpr ⟨mem_univ _, i, hi, .inr ⟨off, rfl⟩⟩
        simp [gi, it, u, c, eq]
      · simp [gi, it, p, live]
    have card (A : Finset V) : ∑ i, c A i = (A.card : ℤ) := by
      have eq : univ.filter (fun i => i ∈ A) = A := by ext; simp
      simp only [c, sum_boole, eq]
    have h := sum_congr (s₁ := univ) rfl (fun i _ => wt i)
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, u, sum_sub_distrib, card] at h
    omega

include hs hd in
lemma energy (q : V → ℤ) :
    (∑ i, ∑ j, (M i j : ℤ) * (q i + q j)) =
      8 * (∑ i, (g i : ℤ) * q i) + 4 * q a + 4 * q b := by
  have hflip : (∑ i, ∑ j, (M i j : ℤ) * q j) = ∑ i, ∑ j, (M i j : ℤ) * q i := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hs i j]
  have row : ∀ i, (∑ j, (M i j : ℤ) * q i) =
      4 * ((g i : ℤ) * q i) + (if i = a then 2 * q i else 0) +
        (if i = b then 2 * q i else 0) := by
    intro i
    rw [← sum_mul, ← Nat.cast_sum, hd]
    split_ifs <;> push_cast <;> ring
  simp_rw [mul_add, sum_add_distrib]
  rw [hflip]
  simp_rw [row, sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, if_true, ← mul_sum]
  ring

include hs hd in
lemma component_lock (p : V → ℤ) (hp : ∀ i, -1 ≤ p i ∧ p i ≤ 1)
    (he : ∀ i j, 0 < M i j → 0 ≤ p i + p j)
    (loss : (∑ i, (g i : ℤ) * p i) + p a < 0) :
    let C := Relation.ReflTransGen (fun i j => 0 < M i j) a
    p a = -1 ∧ p b = 1 ∧ (∀ i j, 0 < M i j → p i + p j = 0) ∧
    C b ∧ (∑ i, (g i : ℤ) * (if C i then p i else 0)) = 0 := by
  let C := Relation.ReflTransGen (fun i j => 0 < M i j) a
  have nn (i j : V) : 0 ≤ (M i j : ℤ) * (p i + p j) := by
    by_cases hj : 0 < M i j
    · exact mul_nonneg (by positivity) (he i j hj)
    · simp [Nat.eq_zero_of_not_pos hj]
  have total := energy a b g M hs hd p
  have nonneg : 0 ≤ ∑ i, ∑ j, (M i j : ℤ) * (p i + p j) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => nn i j
  have ha := hp a
  have hb := hp b
  have pa : p a = -1 := by omega
  have pb : p b = 1 := by omega
  have zero : (∑ i, ∑ j, (M i j : ℤ) * (p i + p j)) = 0 := by omega
  have edge : ∀ i j, 0 < M i j → p i + p j = 0 := by
    intro i j hij
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun u _ => sum_nonneg fun v _ => nn u v)).mp zero i (mem_univ _)
    have h := (sum_eq_zero_iff_of_nonneg (fun v _ => nn i v)).mp hz j (mem_univ _)
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  let q : V → ℤ := fun i => if C i then p i else 0
  have qzero : (∑ i, ∑ j, (M i j : ℤ) * (q i + q j)) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hij : 0 < M i j
    · have eq : C i ↔ C j :=
        ⟨fun h => h.tail hij, fun h => h.tail (show 0 < M j i by rwa [hs j i])⟩
      by_cases h : C i
      · simp [q, h, eq.mp h, edge i j hij]
      · simp [q, h, mt eq.mpr h]
    · simp [Nat.eq_zero_of_not_pos hij]
  rw [energy a b g M hs hd q] at qzero
  have qa : q a = -1 := by simp [q, show C a from Relation.ReflTransGen.refl, pa]
  have reach : C b := by
    by_contra hn
    have qb : q b = 0 := by simp [q, hn]
    omega
  have qb : q b = 1 := by simp [q, reach, pb]
  exact ⟨pa, pb, edge, reach, show (∑ i, (g i : ℤ) * q i) = 0 by omega⟩

end

section
variable {V : Type} (a : V)

/-- Two opposite prices at a single vertex propagate through a union
of supports. Thus the inequalities on unused pairs go both ways. -/
lemma propagate (r : V → V → Prop) (p q : V → ℤ) (hp : p a = -1) (hq : q a = 1)
    (step : ∀ i j, r i j → p i + p j = 0 ∧ q i + q j = 0) :
    ∀ i, Relation.ReflTransGen r a i → (p i = -1 ∨ p i = 1) ∧ p i + q i = 0 := by
  intro i hi
  induction hi with
  | refl => omega
  | @tail i j _ hij ih =>
    obtain ⟨h, k⟩ := step i j hij
    omega

/-- If a component cannot meet the diagonal, the two rank counts
stay in the same strict order throughout that component. -/
lemma one_side (r : V → V → Prop) (k : V → ℕ) (R B : ℕ → ℕ)
    (mr : Monotone R) (mb : Monotone B)
    (step : ∀ i j, r i j → R (k i) = B (k j) ∨ R (k j) = B (k i))
    (off : ∀ i, Relation.ReflTransGen r a i → R (k i) ≠ B (k i)) :
    ∀ i, Relation.ReflTransGen r a i →
      R (k i) ≠ B (k i) ∧ (R (k i) < B (k i) ↔ R (k a) < B (k a)) := by
  intro i hi
  refine ⟨off i hi, ?_⟩
  induction hi with
  | refl => exact Iff.rfl
  | @tail i j hi h ih =>
    have ni := off i hi
    have nj := off j (hi.tail h)
    have e := step i j h
    refine Iff.trans ?_ ih
    rcases le_total (k i) (k j) with hl | hl
    · have sr := mr hl
      have sb := mb hl
      omega
    · have sr := mr hl
      have sb := mb hl
      omega

end

theorem main : H1 → H2 → OMA.R_shuffle_square_two_cuts_R2_H1_R1_H2_R1.H2 := by
  intro extract repair
  let E : List (Fin 2) → List (Fin 2) := fun w => w.flatMap fun a => if a = 0 then [0,0] else [1]
  intro x y z ho hm
  by_cases h : IsShuffleSquare (E (x ++ [0] ++ y ++ z))
  · intro w hw
    rcases hw with rfl | rfl
    · refine ⟨y, x ++ [0], z, by simp, Equiv.swap 0 1, ?_⟩
      simpa [List.ofFn_succ, Equiv.swap_apply_def, E, List.append_assoc] using h
    · refine ⟨x ++ [0], z, y, by simp, Equiv.swap 1 2, ?_⟩
      simpa [List.ofFn_succ, Equiv.swap_apply_def, E, List.append_assoc] using h
  by_cases h' : IsShuffleSquare (E (x ++ y ++ [0] ++ z))
  · intro w hw
    rcases hw with rfl | rfl
    · refine ⟨y, x, [0] ++ z, by simp, Equiv.swap 0 1, ?_⟩
      simpa [List.ofFn_succ, Equiv.swap_apply_def, E, List.append_assoc] using h'
    · refine ⟨x, [0] ++ z, y, by simp, Equiv.swap 1 2, ?_⟩
      simpa [List.ofFn_succ, Equiv.swap_apply_def, E, List.append_assoc] using h'
  obtain ⟨existsM, convertM⟩ := extract x y z hm
  refine repair x y z ho existsM ?_
  intro R B hRB hM
  obtain ⟨left, right⟩ := convertM R B hRB
  let v : List (Fin 2) := x ++ [(0 : Fin 2)] ++ y ++ [(0 : Fin 2)] ++ z
  let a : Fin v.length := ⟨x.length, by simp [v]⟩
  let b : Fin v.length := ⟨x.length + 1 + y.length, by simp [v]; omega⟩
  let g := fun i : Fin v.length => if i ≠ a ∧ i ≠ b ∧ v.get i = (0 : Fin 2) then (1:ℕ) else 0
  let k := fun i : Fin v.length => (v.take i.val).count 1
  let K := fun i j => R (k i) = B (k j)
  have hg : ∀ i, g i = 0 ∨ g i = 1 := by intro i; unfold g; split <;> simp
  obtain ⟨p, hp, hedge, loss⟩ := deficit g a K hg (by simp [g]) (fun f => h (left f))
  obtain ⟨q, hq, qedge, qloss⟩ := deficit g b K hg (by simp [g]) (fun f => h' (right f))
  let fit := fun M : Fin v.length → Fin v.length → ℕ =>
    (∀ i j, M i j = M j i) ∧
    (∀ i, ∑ j, M i j = 4*g i + (if i = a then 2 else 0) + (if i = b then 2 else 0)) ∧
    ∀ i j, 0 < M i j → R (k i) = B (k j) ∨ R (k j) = B (k i)
  have hpos (f : Fin v.length → ℤ) (hf : ∀ i j, R (k i) = B (k j) → 0 ≤ f i + f j)
      (M : Fin v.length → Fin v.length → ℕ)
      (hfit : ∀ i j, 0 < M i j → R (k i) = B (k j) ∨ R (k j) = B (k i)) :
      ∀ i j, 0 < M i j → 0 ≤ f i + f j := by
    intro i j hij
    rcases hfit i j hij with h1 | h2
    · exact hf i j h1
    · rw [add_comm]; exact hf j i h2
  have lockL := fun M (hm : fit M) =>
    component_lock a b g M hm.1 hm.2.1 p hp (hpos p hedge M hm.2.2) loss
  have lockR := fun M (hm : fit M) =>
    component_lock b a g M hm.1 (fun i => by rw [hm.2.1 i, add_right_comm])
      q hq (hpos q qedge M hm.2.2) qloss
  obtain ⟨N, hn⟩ := hM
  change fit N at hn
  obtain ⟨pa, pb, _⟩ := lockL N hn
  have qa := (lockR N hn).2.1
  let r := fun i j => ∃ M, fit M ∧ 0 < M i j
  have paired := propagate a r p q pa qa (by
    rintro i j ⟨M, f, hij⟩
    exact ⟨(lockL M f).2.2.1 i j hij, (lockR M f).2.2.1 i j hij⟩)
  have tight (i j) (hi : Relation.ReflTransGen r a i) (hj : Relation.ReflTransGen r a j)
      (hij : K i j) : p i + p j = 0 := by
    have pi := (paired i hi).2
    have pj := (paired j hj).2
    have pp := hedge i j hij
    have qq := qedge i j hij
    omega
  have side := one_side a r k R B hRB.1 hRB.2.1 (by
    rintro i j ⟨M, f, hij⟩
    exact f.2.2 i j hij) (by
    intro i hi eq
    have diag := tight i i hi hi eq
    have sign := (paired i hi).1
    omega)
  refine ⟨p, pa, pb, hp, hedge, fun i hi => (paired i hi).1, tight, ?_, side,
    fun M f => (lockL M f).2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro az
    have h0 := hRB.2.2.1 0
    have start : R 0 = B 0 := by omega
    have eq : K a a := (congrArg R az).trans (start.trans (congrArg B az).symm)
    have bad := hedge a a eq
    omega
  · intro same
    obtain ⟨j, hj⟩ : ∃ j, 0 < N b j := by
      by_contra hz
      have zero : ∑ j, N b j = 0 :=
        sum_eq_zero fun j _ => Nat.eq_zero_of_not_pos (fun hj => hz ⟨j, hj⟩)
      have d := hn.2.1 b
      rw [zero, if_pos rfl] at d
      omega
    have neg := (lockL N hn).2.2.1 b j hj
    have pos : 0 ≤ p a + p j := by
      rcases hn.2.2 b j hj with e | e
      · exact hedge a j ((congrArg R same).trans e)
      · rw [add_comm]; exact hedge j a (e.trans (congrArg B same).symm)
    omega
  · intro bz
    have eq : K b b := (congrArg R bz).trans (hRB.2.2.2.trans (congrArg B bz).symm)
    have qb := (lockR N hn).1
    have bad := qedge b b eq
    omega

end OMA.R_shuffle_square_two_cuts_R2_H1_R1_H2_R1_H2_R1
