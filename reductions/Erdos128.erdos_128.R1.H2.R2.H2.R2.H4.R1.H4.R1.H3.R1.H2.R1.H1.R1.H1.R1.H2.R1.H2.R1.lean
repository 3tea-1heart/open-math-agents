import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
More than a fifth of the vertices lie in the residual set and meet both
endpoint neighborhoods. Vertices missing either neighborhood extend
that neighborhood to an independent set. The fixed residual vertex has
all its neighbors in the neighborhood of the color-zero endpoint. Split
by its color to identify the cases where all its neighbors have one color.
-/

open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v x : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d := fun x ↦ (N x).ncard
    let E := fun S ↦ (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C := fun i ↦ {x | c x = i}
    let a := fun i ↦ (C i).ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5*a 0 < 2*n → n < 5*a 2 →
    c u = 0 → c v = 1 →
    (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    G.Adj u v → d u ≤ d v → 3*n < 5*(d u+d v) → 26*n < 125*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+d u+d v ≤ 2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
    G.IsIndepSet R →
    (∀ z ∈ ({u,v} : Set V), ∀ T ⊆ R,
      5*((N z \ ⋃ x ∈ T, N x) ∪ T).ncard < 2*n) →
    x ∈ R → N x ⊆ N u → 2*(d v+d x) < n →
    2*(n-d v-d x)^2 < 25*E ((N u \ N x) ∪ R) →
    n < 5*({y ∈ R | ¬Disjoint (N y) (N u) ∧ ¬Disjoint (N y) (N v)}).ncard →
    c x = 0 →
    ∃ S, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v x : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d := fun x ↦ (N x).ncard
    let E := fun S ↦ (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C := fun i ↦ {x | c x = i}
    let a := fun i ↦ (C i).ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5*a 0 < 2*n → n < 5*a 2 →
    c u = 0 → c v = 1 →
    (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    G.Adj u v → d u ≤ d v → 3*n < 5*(d u+d v) → 26*n < 125*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+d u+d v ≤ 2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
    G.IsIndepSet R →
    (∀ z ∈ ({u,v} : Set V), ∀ T ⊆ R,
      5*((N z \ ⋃ x ∈ T, N x) ∪ T).ncard < 2*n) →
    x ∈ R → N x ⊆ N u → 2*(d v+d x) < n →
    2*(n-d v-d x)^2 < 25*E ((N u \ N x) ∪ R) →
    n < 5*({y ∈ R | ¬Disjoint (N y) (N u) ∧ ¬Disjoint (N y) (N v)}).ncard →
    c x = 1 → N x ⊆ C 2 →
    ∃ S, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v x : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d := fun x ↦ (N x).ncard
    let E := fun S ↦ (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C := fun i ↦ {x | c x = i}
    let a := fun i ↦ (C i).ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5*a 0 < 2*n → n < 5*a 2 →
    c u = 0 → c v = 1 →
    (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    G.Adj u v → d u ≤ d v → 3*n < 5*(d u+d v) → 26*n < 125*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+d u+d v ≤ 2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
    G.IsIndepSet R →
    (∀ z ∈ ({u,v} : Set V), ∀ T ⊆ R,
      5*((N z \ ⋃ x ∈ T, N x) ∪ T).ncard < 2*n) →
    x ∈ R → N x ⊆ N u → 2*(d v+d x) < n →
    2*(n-d v-d x)^2 < 25*E ((N u \ N x) ∪ R) →
    n < 5*({y ∈ R | ¬Disjoint (N y) (N u) ∧ ¬Disjoint (N y) (N v)}).ncard →
    c x = 2 → N x ⊆ C 1 →
    ∃ S, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 V _ G c u v x n N d E e C a R hTF hn hlo hhi hm hind hc h21 h10
    h0 h2min hu hv hcycle hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu
    hmax hlight htriple hC4 hrem hdeg hwcut hb hR hexpand hx hsub hsmall hcut
  let T (p : V) : Set V := {y ∈ R | Disjoint (N y) (N p)}
  let M : Set V := {y ∈ R | ¬Disjoint (N y) (N u) ∧ ¬Disjoint (N y) (N v)}
  have hbound (p : V) (hp : p ∈ ({u,v} : Set V)) : 5*(d p+(T p).ncard) < 2*n := by
    have hT : T p ⊆ R := fun _ hy => hy.1
    have hmiss : N p \ ⋃ y ∈ T p, N y = N p := by
      apply Set.Subset.antisymm Set.sdiff_subset
      intro z hz
      refine ⟨hz, ?_⟩
      intro hz'
      obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp hz'
      exact Set.disjoint_left.mp hy.2 hzy hz
    have hdisj : Disjoint (N p) (T p) := by
      apply Set.disjoint_left.mpr
      intro y hyp hy
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · exact (hT hy).2 (Or.inl hyp)
      · have hpv := Set.mem_singleton_iff.mp hp
        subst p
        exact (hT hy).2 (Or.inr hyp)
    have h := hexpand p hp (T p) hT
    rwa [hmiss, Set.ncard_union_eq hdisj] at h
  have hdisj : Disjoint (N u) (N v) := by
    apply Set.disjoint_left.mpr
    intro z hzu hzv
    exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three
      hTF (show G.Adj u z from hzu) (show G.Adj v z from hzv).symm huv
  have hpart : d u + d v + R.ncard = n := by
    have h := Set.ncard_add_ncard_compl (N u ∪ N v)
    rw [Set.ncard_union_eq hdisj, Nat.card_eq_fintype_card, Set.compl_eq_univ_sdiff] at h
    exact h
  have hcover : R ⊆ (T u ∪ T v) ∪ M := by
    intro y hy
    by_cases hu' : Disjoint (N y) (N u)
    · exact Or.inl (Or.inl ⟨hy, hu'⟩)
    by_cases hv' : Disjoint (N y) (N v)
    · exact Or.inl (Or.inr ⟨hy, hv'⟩)
    exact Or.inr ⟨hy, hu', hv'⟩
  have hmass : n < 5*M.ncard := by
    have hcov := Set.ncard_le_ncard hcover
    have hsum₁ := Set.ncard_union_le (T u) (T v)
    have hsum₂ := Set.ncard_union_le (T u ∪ T v) M
    have hbu := hbound u (by simp)
    have hbv := hbound v (by simp)
    omega
  have hcolor0 {y : V} (hy : y ∈ N x) : c y ≠ 0 := by
    intro hy0
    exact hc u y (hsub hy) (hu.trans hy0.symm)
  have hpalette {i j : Fin 3} (hcx : c x = i)
      (hj : ∀ k : Fin 3, k ≠ i → k ≠ 0 → k = j) : N x ⊆ C j := by
    intro y hy
    exact hj (c y) (fun h => hc x y hy (hcx.trans h.symm)) (hcolor0 hy)
  have hcases : c x = 0 ∨ c x = 1 ∨ c x = 2 := by
    have ht : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    exact ht (c x)
  rcases hcases with hcx | hcx | hcx
  · exact h1 V G c u v x hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu hmax hlight htriple
      hC4 hrem hdeg hwcut hb hR hexpand hx hsub hsmall hcut hmass hcx
  · exact h2 V G c u v x hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu hmax hlight htriple
      hC4 hrem hdeg hwcut hb hR hexpand hx hsub hsmall hcut hmass hcx
      (hpalette hcx (by decide))
  · exact h3 V G c u v x hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu hmax hlight htriple
      hC4 hrem hdeg hwcut hb hR hexpand hx hsub hsmall hcut hmass hcx
      (hpalette hcx (by decide))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
