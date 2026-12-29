import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-!
Fix a residual vertex whose neighborhood misses one endpoint neighborhood.
Its neighbors all lie in the other endpoint neighborhood. Removing the
neighborhoods of the fixed vertex and the missed endpoint leaves the
residual set and the unused part of the other endpoint neighborhood.
-/

open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v x : V),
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
    x ∈ R → N x ⊆ N v → 2*(d u+d x) < n →
    2*(n-d u-d x)^2 < 25*E ((N v \ N x) ∪ R) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v x : V),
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
    x ∈ R → N x ⊆ N u → 2*(d v+d x) < n →
    2*(n-d v-d x)^2 < 25*E ((N u \ N x) ∪ R) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro h1 h2 V _ G c u v n N d E e C a R hTF hn hlo hhi hm hind hc h21 h10
    h0 h2min hu hv hcycle hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu
    hmax hlight htriple hC4 hrem hdeg hwcut hb hR hexpand hmissing
  obtain ⟨x, hx, hmiss⟩ := hmissing
  have hdata (p q : V) (hpq : N p ∪ N q = N u ∪ N v)
      (hdPQ : Disjoint (N p) (N q))
      (hp : Disjoint (N x) (N p)) (hnxp : ¬ G.Adj x p) :
      N x ⊆ N q ∧ 2*(d p + d x) < n ∧
        2*(n-d p-d x)^2 < 25*E ((N q \ N x) ∪ R) := by
    have hnotR {y : V} (hy : y ∈ N x) : y ∉ R :=
      fun hyR => hR hx hyR (G.ne_of_adj hy) hy
    have hsub : N x ⊆ N q := by
      intro y hy
      have hy' : y ∈ N p ∪ N q := by
        by_contra hy'
        apply hnotR hy
        refine ⟨Set.mem_univ _, ?_⟩
        rwa [← hpq]
      exact hy'.resolve_left (Set.disjoint_left.mp hp hy)
    have hcard : (N x ∪ N p).ncard = d p + d x := by
      rw [Set.ncard_union_eq hp, Nat.add_comm]
    have hrest : Set.univ \ (N x ∪ N p) = (N q \ N x) ∪ R := by
      ext y
      constructor
      · rintro ⟨_, hy⟩
        by_cases hyq : y ∈ N q
        · exact Or.inl ⟨hyq, fun hyx => hy (Or.inl hyx)⟩
        · refine Or.inr ⟨Set.mem_univ _, ?_⟩
          rw [← hpq]
          exact fun h => h.elim (fun hyp => hy (Or.inr hyp)) hyq
      · intro hy
        refine ⟨Set.mem_univ _, ?_⟩
        rintro (hyx | hyp)
        · exact hy.elim (fun h => h.2 hyx) (hnotR hyx)
        · refine hy.elim (fun h => Set.disjoint_left.mp hdPQ hyp h.1) (fun h => h.2 ?_)
          rw [← hpq]
          exact Or.inl hyp
    refine ⟨hsub, ?_, ?_⟩
    · simpa only [hcard] using hpair x p hnxp
    · have h := hrem x p hnxp
      dsimp only at h
      rwa [hcard, hrest, Nat.sub_add_eq] at h
  have hd : Disjoint (N u) (N v) := by
    apply Set.disjoint_left.mpr
    intro z hzU hzV
    exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three
      hTF (show G.Adj u z from hzU) (show G.Adj v z from hzV).symm huv
  rcases hmiss with hmiss | hmiss
  · have hnxu : ¬ G.Adj x u := fun h => hx.2 (Or.inl h.symm)
    obtain ⟨hsub, hsmall, hcut⟩ := hdata u v rfl hd hmiss hnxu
    exact h1 V G c u v x hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu hmax hlight htriple
      hC4 hrem hdeg hwcut hb hR hexpand hx hsub hsmall hcut
  · have hnxv : ¬ G.Adj x v := fun h => hx.2 (Or.inr h.symm)
    obtain ⟨hsub, hsmall, hcut⟩ := hdata v u (Set.union_comm _ _) hd.symm hmiss hnxv
    exact h2 V G c u v x hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu hmax hlight htriple
      hC4 hrem hdeg hwcut hb hR hexpand hx hsub hsmall hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
