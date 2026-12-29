import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H2_R3

-- Reduction opg-seymours-self-minor-conjecture.R3.H2.R3.H1.R2 of step opg-seymours-self-minor-conjecture.R3.H2.R3.H1
-- Credit: @Alex-Bouchet

/-!
# From finite setwise return to pointwise pinning

For the one-ended case of @Ethant35's reduction, it suffices to find
proper models that return some finite superset of the prescribed vertices
to itself. A branch at a vertex of that superset need only meet the set.
It can spill out of the set. There are no distinguished labels to preserve.

Choose representatives that permute the finite set. Compose the model
with itself until the resulting selection fixes every point of that set.
The key is properness. Every selection of a proper model has an orbit
with infinitely many displaced vertices at every positive stride.
If the powered model were improper, its selection would be a graph
endomorphism fixing a root. Local finiteness forces each such orbit to
be finite, which contradicts the displacement theorem.

The orbit argument strengthens my checker note #3310842 on the root
problem. The branch-set definitions are by @lzvxck. Both remaining
existence problems use finite setwise return, separated by whether
the degrees have a uniform bound.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R3_H1_R2

open Function SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- Bounded degree. The returning set may depend on the input. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ x, (G.neighborSet x).Finite) → Nonempty (Unique G.end) →
    (∃ d : ℕ, ∀ x, (G.neighborSet x).ncard ≤ d) →
    ∀ P : Finset V, ∃ Q : Finset V, P ⊆ Q ∧
      ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B ∧
        ∀ x ∈ Q, ∃ y ∈ Q, y ∈ B x

/-- Unbounded degree. No matching between individual pins is required. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ x, (G.neighborSet x).Finite) → Nonempty (Unique G.end) →
    (∀ d : ℕ, ∃ x, d < (G.neighborSet x).ncard) →
    ∀ P : Finset V, ∃ Q : Finset V, P ⊆ Q ∧
      ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B ∧
        ∀ x ∈ Q, ∃ y ∈ Q, y ∈ B x

/-- Every choice of one representative per branch has a nonrepeating forward orbit.
The chosen map need not preserve edges when a branch is nonsingleton. -/
theorem escaping_orbit {V : Type*} {G : SimpleGraph V} {B : V → Set V}
    (m : IsSelfMinorModel G B) (p : IsProperModel G B)
    (f : V → V) (hf : ∀ v, f v ∈ B v) :
    ∃ x, Injective (fun n : ℕ => f^[n] x) := by
  classical
  by_contra hn
  have inj : Injective f := by
    intro u v he
    by_contra ne
    exact Set.disjoint_left.mp (m.2.1 ne) (hf u) (by rw [he]; exact hf v)
  have per (x : V) : ∃ n : ℕ, 0 < n ∧ IsPeriodicPt f n x := by
    have h : ¬ Injective (fun n : ℕ => f^[n] x) := fun hi => hn ⟨x, hi⟩
    obtain ⟨i, j, he, ne⟩ := not_injective_iff.mp h
    change f^[i] x = f^[j] x at he
    rcases lt_or_gt_of_ne ne with hl | hl
    · exact ⟨j-i, by omega, iterate_cancel inj he.symm⟩
    · exact ⟨i-j, by omega, iterate_cancel inj he⟩
  have sur : Surjective f := by
    intro x
    obtain ⟨n, hn', h⟩ := per x
    cases n with
    | zero => omega
    | succ k => exact ⟨f^[k] x, (iterate_succ_apply' f k x).symm.trans h⟩
  have unique {v x : V} (hx : x ∈ B v) : x = f v := by
    obtain ⟨w, rfl⟩ := sur x
    by_cases h : w = v
    · exact congrArg f h
    · exact (Set.disjoint_left.mp (m.2.1 h) (hf w) hx).elim
  have maps {u v : V} (h : G.Adj u v) : G.Adj (f u) (f v) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := m.2.2 u v h
    rwa [unique hx, unique hy] at hxy
  rcases p with ⟨w, hw⟩ | ⟨v, x, hx, y, hy, ne⟩ | ⟨u, v, x, y, _, no, hx, hy, hxy⟩
  · obtain ⟨v, rfl⟩ := sur w
    exact hw v (hf v)
  · exact ne ((unique hx).trans (unique hy).symm)
  · rw [unique hx, unique hy] at hxy
    have along (k : ℕ) : G.Adj (f^[k] (f u)) (f^[k] (f v)) := by
      induction k with
      | zero => exact hxy
      | succ k ih =>
        rw [iterate_succ_apply', iterate_succ_apply']
        exact maps ih
    obtain ⟨a, ha, hu⟩ := per u
    obtain ⟨b, hb, hv⟩ := per v
    have hpos : 0 < a*b := Nat.mul_pos ha hb
    have h := along (a*b-1)
    have eu : f^[a*b] u = u := hu.mul_const b
    have ev : f^[a*b] v = v := hv.const_mul a
    rw [← iterate_succ_apply, ← iterate_succ_apply, show (a*b-1).succ = a*b by omega, eu, ev] at h
    exact no h

/-- Infinite displacement, strengthened to every positive stride along one orbit.
Taking stride one in particular gives infinitely many labels v with v ∉ B v. -/
theorem infinitely_many_displaced {V : Type*} {G : SimpleGraph V} {B : V → Set V}
    (m : IsSelfMinorModel G B) (p : IsProperModel G B)
    (f : V → V) (hf : ∀ v, f v ∈ B v) :
    ∃ x, ∀ k : ℕ, 0 < k →
      {v | v ∉ B v ∧ v ∈ Set.range (fun n : ℕ => (f^[k])^[n] x)}.Infinite := by
  obtain ⟨x, hi⟩ := escaping_orbit m p f hf
  refine ⟨x, fun k hk => ?_⟩
  have hs : Injective (fun n : ℕ => k * (n+1)) := by
    intro i j h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hk h)
  refine Set.infinite_of_injective_forall_mem (hi.comp hs) ?_
  intro n
  let j := k * (n+1)
  have hj : 0 < j := Nat.mul_pos hk (Nat.succ_pos n)
  change f^[j] x ∉ B (f^[j] x) ∧ _
  refine ⟨?_, n+1, ?_⟩
  · have ne : f^[j-1] x ≠ f^[j] x := hi.ne (show j-1 ≠ j by omega)
    have mem : f^[j] x ∈ B (f^[j-1] x) := by
      have h := hf (f^[j-1] x)
      rwa [← iterate_succ_apply' f (j-1) x, show (j-1).succ = j by omega] at h
    exact fun h => Set.disjoint_left.mp (m.2.1 ne) mem h
  · change (f^[k])^[n+1] x = f^[k*(n+1)] x
    rw [iterate_mul]

/-- Every orbit of a graph endomorphism fixing a root is finite in a connected
locally finite graph. Along a path, each orbit lies in the neighbors of the last. -/
theorem finite_orbit {V : Type*} {G : SimpleGraph V}
    (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    {g : V → V} (maps : ∀ a b, G.Adj a b → G.Adj (g a) (g b))
    {o : V} (ho : g o = o) (x : V) :
    (Set.range (fun n : ℕ => g^[n] x)).Finite := by
  have h := (reachable_iff_reflTransGen ..).mp (conn.preconnected o x)
  induction h with
  | refl =>
    refine (Set.finite_singleton o).subset ?_
    rintro _ ⟨n, rfl⟩
    exact iterate_fixed ho n
  | @tail a b _ hab ih =>
    apply (ih.biUnion (fun y _ => loc y)).subset
    rintro _ ⟨n, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨g^[n] a, ⟨n, rfl⟩, ?_⟩
    change G.Adj (g^[n] a) (g^[n] b)
    induction n with
    | zero => exact hab
    | succ n ih' =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact maps _ _ ih'

/-- Compose two branch models while tracking a prescribed representative in each branch. -/
theorem compose_models {V : Type*} {G : SimpleGraph V} {B C : V → Set V}
    (b : IsSelfMinorModel G B) (c : IsSelfMinorModel G C) :
    IsSelfMinorModel G (fun v => {z | ∃ x ∈ C v, z ∈ B x}) := by
  let D (v : V) := {z | ∃ x ∈ C v, z ∈ B x}
  change IsSelfMinorModel G D
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have incl (a : C v) : B a.val ⊆ D v := fun _ h => ⟨a.val, a.property, h⟩
    let j (a : C v) := G.induceHomOfLE (incl a)
    have within (a : C v) (s t : B a.val) : (G.induce (D v)).Reachable (j a s) (j a t) :=
      ((b.1 a.val).preconnected s t).map (j a).toHom
    have join (a d : C v) (h : Relation.ReflTransGen (G.induce (C v)).Adj a d) :
        ∀ s : B a.val, ∀ t : B d.val, (G.induce (D v)).Reachable (j a s) (j d t) := by
      induction h with
      | refl => exact within a
      | @tail x y _ xy ih =>
        intro s t
        obtain ⟨p, hp, q, hq, hpq⟩ := b.2.2 x.val y.val xy
        have bridge : (G.induce (D v)).Adj (j x ⟨p, hp⟩) (j y ⟨q, hq⟩) := hpq
        exact (ih s ⟨p, hp⟩).trans (bridge.reachable.trans (within y ⟨q, hq⟩ t))
    obtain ⟨a⟩ := (c.1 v).nonempty
    obtain ⟨s⟩ := (b.1 a.val).nonempty
    refine (connected_iff_exists_forall_reachable _).2 ⟨j a s, ?_⟩
    rintro ⟨z, d, hd, hz⟩
    have r := (c.1 v).preconnected a ⟨d, hd⟩
    exact join a ⟨d, hd⟩ ((reachable_iff_reflTransGen ..).mp r) s ⟨z, hz⟩
  · intro u v huv
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, hzx⟩ ⟨y, hy, hzy⟩
    have ne : x ≠ y := by
      rintro rfl
      exact Set.disjoint_left.mp (c.2.1 huv) hx hy
    exact Set.disjoint_left.mp (b.2.1 ne) hzx hzy
  · intro u v h
    obtain ⟨x, hx, y, hy, hxy⟩ := c.2.2 u v h
    obtain ⟨p, hp, q, hq, hpq⟩ := b.2.2 x y hxy
    exact ⟨p, ⟨x, hx, hp⟩, q, ⟨y, hy, hq⟩, hpq⟩

theorem model_power {V : Type*} {G : SimpleGraph V} {B : V → Set V}
    (b : IsSelfMinorModel G B) {f : V → V} (hf : ∀ v, f v ∈ B v) (k : ℕ) :
    ∃ C, IsSelfMinorModel G C ∧ ∀ v, f^[k] v ∈ C v := by
  induction k with
  | zero =>
    refine ⟨fun v => {v}, ⟨fun _ => Connected.of_subsingleton, ?_, ?_⟩, fun _ => rfl⟩
    · exact fun _ _ h => Set.disjoint_singleton.mpr h
    · exact fun u v h => ⟨u, rfl, v, rfl, h⟩
  | succ k ih =>
    obtain ⟨C, c, hc⟩ := ih
    refine ⟨_, compose_models b c, fun v => ⟨f^[k] v, hc v, ?_⟩⟩
    rw [iterate_succ_apply']
    exact hf _

/-- Returning a finite set to itself suffices for pointwise pinning. We do not
assume that branches are singletons, or that the representative map preserves edges. -/
theorem pointwise_of_return {V : Type} {G : SimpleGraph V}
    (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    {Q : Finset V} (hne : Q.Nonempty) {B : V → Set V}
    (b : IsSelfMinorModel G B) (p : IsProperModel G B)
    (returns : ∀ v ∈ Q, ∃ w ∈ Q, w ∈ B v) :
    ∃ C, IsSelfMinorModel G C ∧ IsProperModel G C ∧ ∀ v ∈ Q, v ∈ C v := by
  classical
  have pick (v : V) : ∃ w ∈ B v, v ∈ Q → w ∈ Q := by
    by_cases h : v ∈ Q
    · obtain ⟨w, hw, hbw⟩ := returns v h
      exact ⟨w, hbw, fun _ => hw⟩
    · obtain ⟨w⟩ := (b.1 v).nonempty
      exact ⟨w.val, w.property, fun hv => (h hv).elim⟩
  choose f hf hQ using pick
  have hi : Injective f := by
    intro u v he
    by_contra ne
    exact Set.disjoint_left.mp (b.2.1 ne) (hf u) (by rw [he]; exact hf v)
  let t : Q → Q := fun v => ⟨f v.val, hQ v.val v.property⟩
  have ht : Injective t := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  let k := Nat.factorial (Fintype.card Q)
  have he : t^[k] = id := injective_iff_iterate_factorial_card_eq_id.mp ht
  have sem : Semiconj (fun v : Q => v.val) t f := fun _ => rfl
  have fixed (v : V) (hv : v ∈ Q) : f^[k] v = v := by
    have e := sem.iterate_right k (⟨v, hv⟩ : Q)
    rw [he] at e
    exact e.symm
  obtain ⟨C, c, hc⟩ := model_power b hf k
  refine ⟨C, c, ?_, fun v hv => by simpa only [fixed v hv] using hc v⟩
  by_contra no
  have unique {v z : V} (hz : z ∈ C v) : z = f^[k] v := by
    by_contra ne
    exact no (.inr (.inl ⟨v, z, hz, f^[k] v, hc v, ne⟩))
  have maps (a d : V) (h : G.Adj a d) : G.Adj (f^[k] a) (f^[k] d) := by
    obtain ⟨u, hu, v, hv, huv⟩ := c.2.2 a d h
    rwa [unique hu, unique hv] at huv
  obtain ⟨o, ho⟩ := hne
  obtain ⟨x, hx⟩ := infinitely_many_displaced b p f hf
  exact hx k (Nat.factorial_pos _) ((finite_orbit conn loc maps (fixed o ho) x).subset
    (fun _ h => h.2))

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R3.H1 := by
  classical
  intro bounded unbounded V _ _ G conn loc one P
  obtain ⟨o⟩ := conn.nonempty
  have ret : ∃ Q : Finset V, insert o P ⊆ Q ∧
      ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B ∧
        ∀ x ∈ Q, ∃ y ∈ Q, y ∈ B x := by
    by_cases h : ∃ d : ℕ, ∀ x, (G.neighborSet x).ncard ≤ d
    · exact bounded V G conn loc one h (insert o P)
    · push Not at h
      exact unbounded V G conn loc one h (insert o P)
  obtain ⟨Q, hQ, B, b, p, returns⟩ := ret
  have hne : Q.Nonempty := ⟨o, hQ (Finset.mem_insert_self _ _)⟩
  obtain ⟨C, c, cp, fixQ⟩ := pointwise_of_return conn loc hne b p returns
  exact ⟨C, c, cp, fun v hv => fixQ v (hQ (Finset.mem_insert_of_mem hv))⟩

end OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R3_H1_R2
