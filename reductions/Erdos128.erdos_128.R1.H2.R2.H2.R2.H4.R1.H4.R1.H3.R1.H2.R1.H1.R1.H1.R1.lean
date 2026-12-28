import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-!
Split according to whether each residual vertex has a neighbor on both sides.
For each subset of the independent residual set, remove its neighbors from
one side and add the subset to that side. The result is independent and must
meet the same size bound. The three independent parts also give a stronger
lower bound on the sum of the two endpoint degrees.
-/

open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V)
    let a := fun i => (C i).ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5*a 0 < 2*n → n < 5*a 2 →
    c u = 0 → c v = 1 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    G.Adj u v → d u ≤ d v → 3*n < 5*(d u+d v) → 26*n < 125*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬ G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+d u+d v ≤ 2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
    G.IsIndepSet R →
    (∀ z ∈ ({u,v} : Set V), ∀ T ⊆ R,
      5*((N z \ ⋃ x ∈ T, N x) ∪ T).ncard < 2*n) →
    (∀ x ∈ R, (N x ∩ N u).Nonempty ∧ (N x ∩ N v).Nonempty) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V)
    let a := fun i => (C i).ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5*a 0 < 2*n → n < 5*a 2 →
    c u = 0 → c v = 1 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    G.Adj u v → d u ≤ d v → 3*n < 5*(d u+d v) → 26*n < 125*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬ G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+d u+d v ≤ 2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
    G.IsIndepSet R →
    (∀ z ∈ ({u,v} : Set V), ∀ T ⊆ R,
      5*((N z \ ⋃ x ∈ T, N x) ∪ T).ncard < 2*n) →
    (∃ x ∈ R, Disjoint (N x) (N u) ∨ Disjoint (N x) (N v)) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 V _ G c u v n N d E e C a R hTF hn hlo hhi hm hind hc h21 h10
    h0 h2min hu hv hcycle hpair hm2 hm3 hcompl hmin hsum huv hord _ hdu
    hmax _ hlight htriple hC4 hrem hres hwcut hb hR
  have hsides : Disjoint (N u) (N v) := by
    apply Set.disjoint_left.mpr
    intro x hux hvx
    exact not_adj_of_cliqueFree_three hTF (show G.Adj u x from hux)
      (show G.Adj v x from hvx).symm huv
  have hparts : R.ncard + d u + d v = n := by
    have h := Set.ncard_compl_add_ncard (N u ∪ N v)
    rw [Set.ncard_union_eq hsides] at h
    simpa [R, d, n, Set.compl_eq_univ_sdiff, Nat.add_assoc] using h
  have hlarge : 3*n < 5*(d u+d v) := by have := hR.2; omega
  have hdeg (x : V) (hx : x ∈ R) : d x+d u+d v ≤ 2*((n-1)/2) := by
    have := hres x hx
    omega
  have hexpand (z : V) (_ : z ∈ ({u,v} : Set V)) (T : Set V) (hT : T ⊆ R) :
      5*((N z \ ⋃ x ∈ T, N x) ∪ T).ncard < 2*n := by
    apply hind
    intro x hx y hy hne hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact not_adj_of_cliqueFree_three hTF (show G.Adj z x from hx.1)
        hxy (show G.Adj z y from hy.1)
    · exact hx.2 (Set.mem_iUnion₂.mpr ⟨y, hy, hxy.symm⟩)
    · exact hy.2 (Set.mem_iUnion₂.mpr ⟨x, hx, hxy⟩)
    · exact hR.1 (hT hx) (hT hy) hne hxy
  by_cases hboth : ∀ x ∈ R, (N x ∩ N u).Nonempty ∧ (N x ∩ N v).Nonempty
  · exact h1 V G c u v hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle hpair
      hm2 hm3 hcompl hmin hsum huv hord hlarge hdu hmax hlight htriple hC4 hrem hdeg
      hwcut hb hR.1 hexpand hboth
  · have hmissing : ∃ x ∈ R, Disjoint (N x) (N u) ∨ Disjoint (N x) (N v) := by
      simp only [not_forall] at hboth
      obtain ⟨x, hx, h⟩ := hboth
      refine ⟨x, hx, ?_⟩
      rcases not_and_or.mp h with hu' | hv'
      · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hu'))
      · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hv'))
    exact h2 V G c u v hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle hpair
      hm2 hm3 hcompl hmin hsum huv hord hlarge hdu hmax hlight htriple hC4 hrem hdeg
      hwcut hb hR.1 hexpand hmissing

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
