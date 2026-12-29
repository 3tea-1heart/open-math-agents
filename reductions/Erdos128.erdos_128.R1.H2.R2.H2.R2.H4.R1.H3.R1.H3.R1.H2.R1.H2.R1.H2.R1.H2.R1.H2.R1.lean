import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Extend the neighborhood overlap inequality to sets with internal edges. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let d x := (G.neighborSet x).ncard
    let l := (Fintype.card V - 1)/2
    (∀ x y, ¬ G.Adj x y → 2*(G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) →
    ∀ S : Finset V,
      let s := S.card
      let q := ∑ x ∈ S, d x
      let b z := (S.filter fun x => G.Adj x z).card
      2*s*q + l*(∑ x ∈ S, b x) ≤ l*(s*(s-1)) + q + (∑ z, b z^2) + 2*(∑ x ∈ S, b x*d x)

def H2 : Prop  :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (c : G.Coloring (Fin 4)),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let A := G.Adj
  let N := G.neighborSet
  let d x := (N x).ncard
  let E S := (G.induce S).edgeSet.ncard
  let U := Set.univ
  let R := U \ (N u ∪ N v)
  let D := ∑ x, d x^2
  let T := ∑ x, d x^3
  let m := d u + d v
  let l := (n - 1)/2
  G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 25*e < 4*n^2 → n*e ≤ 2*D → 11240*D+931*n^3<14163*n*e →
  (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) → ¬ G.Colorable 3 →
  (¬ ∃ f : V → Fin 5, ∀ x y, A x y → f x + 1 = f y ∨ f y + 1 = f x) →
  (∀ x y, ¬ A x y → let W := N x ∪ N y; 2*W.ncard < n ∧ 2*(n - W.ncard)^2 < 25*E (U \ W)) →
  10*n*e<6*D+n^3 → 3*n*D+8*e^2<2*n^2*e+6*T → (∀ x, 4*E (U \ N x) < (n - 1 - d x)*(n - 2*d x)) →
  (∀ x, 23*n < 200*d x) → (∃ x, 1000*d x < 313*n) →
  (∀ x y, A x y → let k := d x + d y; n ≤ 2*k ∧ 500*k < 361*n ∧ k ≤ m) → A u v → 1000*E R < 43*n^2 →
  (∃ a b c, ¬ A a b ∧ ¬ A a c ∧ ¬ A b c ∧ n ≤ 2*(N a ∪ N b ∪ N c).ncard) →
  (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ A a b ∧ A b c ∧ A c d ∧ A d a) →
  (∀ x ∈ R, d x + (N x ∩ R).ncard < R.ncard) →
  (∃ a : R, ∃ q : (G.induce R).Walk a a, q.IsCycle ∧ Odd q.length ∧ 5 ≤ q.length ∧ q.length ≤ E R) →
  (∀ x (i : Fin 4), i < c x → ∃ y, A x y ∧ c y = i) →
  (∀ (i j : Fin 4) (S : Finset V), i < j →
    (∀ x ∈ S, ∀ y, A x y → (c x = i ∧ c y = j) ∨ (c x = j ∧ c y = i) → y ∈ S) →
    (S.filter fun x => c x = j).card ≤ (S.filter fun x => c x = i).card) →
  (∀ x, let P := ∑ y ∈ G.neighborFinset x, d y;
    2*e+(n-d x)*d x ≤ l*(n-d x)+2*P ∧
    2*e+(n-d x)*d x+2*d x^2 ≤ l*(n-d x)+2*m*d x) →
  (∀ S : Finset V, let s := S.card; let q := ∑ x ∈ S, d x
    let b z := (S.filter fun x => A x z).card
    2*s*q + l*(∑ x ∈ S, b x) ≤ l*(s*(s-1)) + q + (∑ z, b z^2) + 2*(∑ x ∈ S, b x*d x)) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25*∑ x, ∑ y, if A x y then w x*w y else 0) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro overlap finish V _ _ G _ u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair hquad hcub hcomp
    hmin hlow hedge huv hcap htri hcycle hrem hodd hs hb hbudget _ hcut
  exact finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair
    hquad hcub hcomp hmin hlow hedge huv hcap htri hcycle hrem hodd hs hb hbudget
    (overlap V G (fun x y h => (hpair x y h).1)) hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
