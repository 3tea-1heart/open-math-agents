import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-!
For each edge in the residual set, record which endpoint neighborhoods each
end meets. If both ends meet the same neighborhood, that neighborhood and the
edge give an induced five-cycle through the corresponding root. Otherwise, an
edge either has an end with no neighbors outside the residual set or has ends
attached exclusively to opposite neighborhoods.
-/

open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1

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
    let P := fun z x => (N x ∩ N z).Nonempty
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
    (∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧ (P u x ∧ P u y ∨ P v x ∧ P v y)) →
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
    let P := fun z x => (N x ∩ N z).Nonempty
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
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (P u x ∧ P u y ∨ P v x ∧ P v y)) →
    (∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧ ¬ P u x ∧ ¬ P v x) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V)
    let a := fun i => (C i).ncard
    let R := Set.univ \ (N u ∪ N v)
    let P := fun z x => (N x ∩ N z).Nonempty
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
    (∃ x ∈ R, ∃ y ∈ R, G.Adj x y) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
      (P u x ∧ ¬ P v x ∧ P v y ∧ ¬ P u y) ∨ (P v x ∧ ¬ P u x ∧ P u y ∧ ¬ P v y)) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 V _ G c u v n N d E e C a R hTF hn hlo hhi hm hind hc h21 h10
    h0 h2min hu hv hcycle hpair hm2 hm3 hcompl hmin hsum huv hord hheavy hdu
    hmax hR hlight htriple hC4 hrem hres hwcut hb hedge
  let P := fun z x => (N x ∩ N z).Nonempty
  by_cases hcommon : ∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧ (P u x ∧ P u y ∨ P v x ∧ P v y)
  · exact h1 V G c u v hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle hpair
      hm2 hm3 hcompl hmin hsum huv hord hheavy hdu hmax hR hlight htriple hC4 hrem
      hres hwcut hb hcommon
  have hside (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ R) (hxy : G.Adj x y) :
      ¬ (P u x ∧ P u y ∨ P v x ∧ P v y) :=
    fun h => hcommon ⟨x, hx, y, hy, hxy, h⟩
  by_cases hfree : ∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧ ¬ P u x ∧ ¬ P v x
  · exact h2 V G c u v hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle hpair
      hm2 hm3 hcompl hmin hsum huv hord hheavy hdu hmax hR hlight htriple hC4 hrem
      hres hwcut hb hside hfree
  have hcross (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ R) (hxy : G.Adj x y) :
      (P u x ∧ ¬ P v x ∧ P v y ∧ ¬ P u y) ∨
      (P v x ∧ ¬ P u x ∧ P u y ∧ ¬ P v y) := by
    have hnotx : ¬ (¬ P u x ∧ ¬ P v x) :=
      fun h => hfree ⟨x, hx, y, hy, hxy, h⟩
    have hnoty : ¬ (¬ P u y ∧ ¬ P v y) :=
      fun h => hfree ⟨y, hy, x, hx, hxy.symm, h⟩
    have h := hside x hx y hy hxy
    clear * - hnotx hnoty h
    tauto
  exact h3 V G c u v hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle hpair
    hm2 hm3 hcompl hmin hsum huv hord hheavy hdu hmax hR hlight htriple hC4 hrem
    hres hwcut hb hedge hcross

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
