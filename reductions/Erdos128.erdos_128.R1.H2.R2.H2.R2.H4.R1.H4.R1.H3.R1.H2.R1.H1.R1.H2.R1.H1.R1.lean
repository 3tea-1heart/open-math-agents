import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
Split on which root lies on a five-cycle with its middle edge in the residual
set. The two nonedges from root `v` to the middle edge give
a bound on the sum of the three degrees. If the first root has no such cycle,
its residual contacts form an independent set.
-/

open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C i : Set V := {x | c x = i}
    let a i := (C i).ncard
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
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 26*n < 125*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    1000*E R < 43*n^2 →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬ G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard+d u+d v ≤ 2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
    (∃ x ∈ R, ∃ y ∈ R, ∃ s ∈ N u, ∃ t ∈ N u,
      G.Adj s x ∧ G.Adj x y ∧ G.Adj y t ∧ d x+d y+d v ≤ 2*((n-1)/2)) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C i : Set V := {x | c x = i}
    let a i := (C i).ncard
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
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 26*n < 125*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    1000*E R < 43*n^2 →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬ G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard+d u+d v ≤ 2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
    G.IsIndepSet {x ∈ R | (N x ∩ N u).Nonempty} →
    (∃ x ∈ R, ∃ y ∈ R, ∃ s ∈ N v, ∃ t ∈ N v,
      G.Adj s x ∧ G.Adj x y ∧ G.Adj y t ∧ d x+d y+d v ≤ 2*((n-1)/2)) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro h1 h2 V _ G c u v n N d E e C a R P hTF hn hlo hhi hm hind hc h21 h10
    h0 h2min hu hv hcycle hpair hm2 hm3 hcompl hmin hsum huv hord hheavy hdu
    hmax hR hlight htriple hC4 hrem hres hwcut hb hcommon
  have hbound (z x y : V) (hx : ¬ G.Adj x z) (hy : ¬ G.Adj y z) (hxy : G.Adj x y) :
      d x+d y+d z ≤ 2*((n-1)/2) := by
    have hdis : Disjoint (N x) (N y) := by
      apply Set.disjoint_left.mpr
      intro w hxw hyw
      exact not_adj_of_cliqueFree_three hTF hxw (show G.Adj y w from hyw).symm hxy
    have hcapx := hpair x z hx
    have hcapy := hpair y z hy
    have hinter : (N x ∪ N z) ∩ (N y ∪ N z) = N z := by
      rw [← Set.inter_union_distrib_right, hdis.inter_eq, Set.empty_union]
    have hcard := Set.ncard_union_add_ncard_inter (N x ∪ N z) (N y ∪ N z)
    rw [hinter] at hcard
    have hsub : N x ∪ N y ⊆ (N x ∪ N z) ∪ (N y ∪ N z) :=
      Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
        (Set.subset_union_left.trans Set.subset_union_right)
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_union_eq hdis] at hle
    change (N x).ncard + (N y).ncard + (N z).ncard ≤ _
    omega
  have hnotv (x : V) (hx : x ∈ R) : ¬ G.Adj x v :=
    fun h => hx.2 (Or.inr h.symm)
  by_cases hleft : ∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧ P u x ∧ P u y
  · obtain ⟨x, hx, y, hy, hxy, ⟨s, hsx, hus⟩, ⟨t, hyt, hut⟩⟩ := hleft
    exact h1 V G c u v hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hheavy hdu hmax hR hlight htriple
      hC4 hrem hres hwcut hb
      ⟨x, hx, y, hy, s, hus, t, hut, (show G.Adj x s from hsx).symm, hxy, hyt,
        hbound v x y (hnotv x hx) (hnotv y hy) hxy⟩
  have hindLeft : G.IsIndepSet {x ∈ R | (N x ∩ N u).Nonempty} := by
    intro x hx y hy _ hxy
    exact hleft ⟨x, hx.1, y, hy.1, hxy, hx.2, hy.2⟩
  obtain ⟨x, hx, y, hy, hxy, hcase⟩ := hcommon
  rcases hcase with h | ⟨⟨s, hsx, hvs⟩, ⟨t, hyt, hvt⟩⟩
  · exact (hleft ⟨x, hx, y, hy, hxy, h⟩).elim
  · exact h2 V G c u v hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hheavy hdu hmax hR hlight htriple
      hC4 hrem hres hwcut hb hindLeft
      ⟨x, hx, y, hy, s, hvs, t, hvt, (show G.Adj x s from hsx).symm, hxy, hyt,
        hbound v x y (hnotv x hx) (hnotv y hy) hxy⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
