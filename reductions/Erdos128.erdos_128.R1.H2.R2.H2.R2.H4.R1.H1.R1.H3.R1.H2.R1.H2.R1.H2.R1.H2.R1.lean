import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
Use four independent color classes and give the two anchors separate weights.
The integer-scaled fractional cut inequalities rule out all orders from 24 through 36.
For larger orders, split according to whether the second anchor and a right class
reach the integer half-order.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (p : V → Fin 2 ⊕ Fin 2),
    let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
    let d x := (N x).ncard; let D := ∑ x, d x^2
    let E (S : Set V) := (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let C i := Finset.univ.filter (p · = .inr i)
    let m x y i := ∑ z ∈ insert y (C i), (((Finset.univ.filter (G.Adj x)).erase y).filter (G.Adj z)).card
    37 ≤ n → G.CliqueFree 3 → ¬G.Colorable 3 →
    n^2 < 9*e → 8*e ≤ n^2 → 2*D ≤ n*e → 11240*D+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a≠b ∧ a≠c ∧ b≠c ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c ∧
      n ≤ 2*S.ncard ∧ n^2 < 50*E S) →
    10*n*e < 6*D+n^3 → 3*n*D+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 1000*d x < 312*n) → G.Adj u v → d u ≤ d v → 41*n < 250*d u →
    4*e ≤ n*(d u+d v) → (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    d u+d v+R.ncard=n → n ≤ 2*R.ncard → 9*R.ncard < 5*n →
    n^2 < 50*E R → 1000*E R < 47*n^2 →
    (∀ x, (p x=.inl 0 ↔ G.Adj u x) ∧ (p x=.inl 1 ↔ G.Adj v x)) →
    (∀ x y, G.Adj x y → p x≠p y) →
    (∃ a b c d, a≠c ∧ b≠d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard < R.ncard) →
    (∀ x y i, (x=u ∧ y=v ∨ x=v ∧ y=u) → n/2 ≤ d x+(C i).card →
      n^2*(d x-1) < 50*(n/2-((C i).card+1))*m x y i) →
    (∀ i, d u+(C i).card < n/2) →
    (4*d u+4≤n ∧ d u+2+n%2≤d v) →
    (∃ i, n/2 ≤ d v+(C i).card) →
    (∀ z t (w : V → ℚ), (∀ x y, x∉({u,v} : Set V) → y∉({u,v} : Set V) → p x=p y →
      (G.Adj z x ↔ G.Adj z y) → (G.Adj t x ↔ G.Adj t y) → w x=w y) →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (p : V → Fin 2 ⊕ Fin 2),
    let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
    let d x := (N x).ncard; let D := ∑ x, d x^2
    let E (S : Set V) := (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let C i := Finset.univ.filter (p · = .inr i)
    let m x y i := ∑ z ∈ insert y (C i), (((Finset.univ.filter (G.Adj x)).erase y).filter (G.Adj z)).card
    37 ≤ n → G.CliqueFree 3 → ¬G.Colorable 3 →
    n^2 < 9*e → 8*e ≤ n^2 → 2*D ≤ n*e → 11240*D+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a≠b ∧ a≠c ∧ b≠c ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c ∧
      n ≤ 2*S.ncard ∧ n^2 < 50*E S) →
    10*n*e < 6*D+n^3 → 3*n*D+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 1000*d x < 312*n) → G.Adj u v → d u ≤ d v → 41*n < 250*d u →
    4*e ≤ n*(d u+d v) → (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    d u+d v+R.ncard=n → n ≤ 2*R.ncard → 9*R.ncard < 5*n →
    n^2 < 50*E R → 1000*E R < 47*n^2 →
    (∀ x, (p x=.inl 0 ↔ G.Adj u x) ∧ (p x=.inl 1 ↔ G.Adj v x)) →
    (∀ x y, G.Adj x y → p x≠p y) →
    (∃ a b c d, a≠c ∧ b≠d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard < R.ncard) →
    (∀ x y i, (x=u ∧ y=v ∨ x=v ∧ y=u) → n/2 ≤ d x+(C i).card →
      n^2*(d x-1) < 50*(n/2-((C i).card+1))*m x y i) →
    (∀ i, d u+(C i).card < n/2) →
    (4*d u+4≤n ∧ d u+2+n%2≤d v) →
    (∀ i, d v+(C i).card < n/2) →
    (∀ z t (w : V → ℚ), (∀ x y, x∉({u,v} : Set V) → y∉({u,v} : Set V) → p x=p y →
      (G.Adj z x ↔ G.Adj z y) → (G.Adj t x ↔ G.Adj t y) → w x=w y) →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) → False

section Helpers

private lemma fiber_count {V : Type} [Fintype V] (q : V → Fin 6) (f : V → ℕ) :
    (∑ i : Fin 6, ∑ x ∈ univ.filter (q · = i), f x) = ∑ x, f x :=
  Finset.sum_fiberwise univ q f

private lemma fiber_mass {V : Type} [Fintype V] (q : V → Fin 6) (w : Fin 6 → ℚ) :
    (∑ x, w (q x)) = ∑ i : Fin 6, #((univ : Finset V).filter (q · = i)) * w i := by
  rw [← Finset.sum_fiberwise univ q (fun x => w (q x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _ ∈ univ.filter (q · = i), w i := by
      exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    _ = _ := by simp [nsmul_eq_mul]

private lemma fiber_quad {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V → Fin 6) (w : Fin 6 → ℚ) :
    (∑ x, ∑ y, if G.Adj x y then w (q x) * w (q y) else 0) =
      ∑ i : Fin 6, ∑ j : Fin 6,
        ((∑ x ∈ univ.filter (q · = i),
          #((univ.filter (q · = j)).filter (G.Adj x)) : ℕ) : ℚ) * (w i * w j) := by
  rw [← Finset.sum_fiberwise univ q (fun x => ∑ y, if G.Adj x y then
    w (q x) * w (q y) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (univ : Finset (Fin 6)))]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_fiberwise univ q (fun y => if G.Adj x y then w (q x) * w (q y) else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(Finset.mem_filter.mp hx).2, Finset.card_filter]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [(Finset.mem_filter.mp hy).2]
  by_cases h : G.Adj x y <;> simp [h]

private lemma cross_symm {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (∑ x ∈ A, #(B.filter (G.Adj x))) = ∑ y ∈ B, #(A.filter (G.Adj y)) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [G.adj_comm]

private lemma cross_zero {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (h : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    (∑ x ∈ A, #(B.filter (G.Adj x))) = 0 := by
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact h x hx

private lemma pair_degree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V → Fin 6) (i : Fin 6) :
    (∑ j : Fin 6, ∑ x ∈ univ.filter (q · = i),
      #((univ.filter (q · = j)).filter (G.Adj x))) =
    ∑ x ∈ univ.filter (q · = i), (G.neighborSet x).ncard := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.ncard_neighborSet_eq_card_filter]
  simp only [Finset.card_filter]
  exact fiber_count q (fun y => if G.Adj x y then 1 else 0)

private lemma anchor_palette {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (p : V → Fin 2 ⊕ Fin 2)
    (huv : G.Adj u v)
    (hp : ∀ x, (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x))
    (hproper : ∀ x y, G.Adj x y → p x ≠ p y)
    (hmax : ∀ x y, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
      (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (hcut : ∀ z t (w : V → ℚ), (∀ x y, x ∉ ({u,v} : Set V) → y ∉ ({u,v} : Set V) → p x = p y →
        (G.Adj z x ↔ G.Adj z y) → (G.Adj t x ↔ G.Adj t y) → w x = w y) →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((Fintype.card V/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0)
    (a b c d : ℕ) (ha : a = (G.neighborSet u).ncard) (hb : b = (G.neighborSet v).ncard)
    (hc : c = #((univ : Finset V).filter (p · = .inr 0)))
    (hd : d = #((univ : Finset V).filter (p · = .inr 1))) :
    ∃ x01 x02 x03 x12 x13 x23 : ℕ,
      a+b+c+d = Fintype.card V ∧
      G.edgeSet.ncard = x01+x02+x03+x12+x13+x23+(a+b-1) ∧
      x01+x02+x03 ≤ (a-1)*(b-1) ∧ x01+x12+x13 ≤ (b-1)*(a-1) ∧
      (∑ z ∈ insert u (univ.filter (p · = .inr 0)),
        (((univ.filter (G.Adj v)).erase u).filter (G.Adj z)).card) = x12 ∧
      (∑ z ∈ insert u (univ.filter (p · = .inr 1)),
        (((univ.filter (G.Adj v)).erase u).filter (G.Adj z)).card) = x13 ∧
      (∀ (W : ℕ) (w : Fin 6 → ℕ), 0 < W → (∀ i, w i ≤ W) →
        (Fintype.card V/2)*W ≤ (a-1)*w 0+(b-1)*w 1+c*w 2+d*w 3+w 4+w 5 →
        Fintype.card V ^ 2 * W^2 <
          50 * (x01*w 0*w 1+x02*w 0*w 2+x03*w 0*w 3+
            x12*w 1*w 2+x13*w 1*w 3+x23*w 2*w 3+(a-1)*w 0*w 4+(b-1)*w 1*w 5+w 4*w 5)) := by
  let col : Fin 2 ⊕ Fin 2 → Fin 6 := fun
    | .inl i => if i = 0 then 0 else 1
    | .inr i => if i = 0 then 2 else 3
  let q (x : V) := if x = u then (4 : Fin 6) else if x = v then 5 else col (p x)
  let S (i : Fin 6) := (univ : Finset V).filter (q · = i)
  let X (i j : Fin 6) := ∑ x ∈ S i, #((S j).filter (G.Adj x))
  have huvne : u ≠ v := huv.ne
  have hpu : p u = .inl 1 := (hp u).2.mpr huv.symm
  have hpv : p v = .inl 0 := (hp v).1.mpr huv
  have qcol (i : Fin 2 ⊕ Fin 2) :
      (col i = 0 ↔ i = .inl 0) ∧ (col i = 1 ↔ i = .inl 1) ∧
      (col i = 2 ↔ i = .inr 0) ∧ (col i = 3 ↔ i = .inr 1) ∧ col i ≠ 4 ∧ col i ≠ 5 := by
    rcases i with i | i <;> fin_cases i <;> decide
  have hS0 : S 0 = (univ.filter (G.Adj u)).erase v := by
    ext x
    by_cases hx : x = u
    · simp [hx, S, q]
    by_cases hy : x = v
    · simp [hy, S, q, huvne.symm]
    simp [S, q, hx, hy, (qcol (p x)).1, (hp x).1]
  have hS1 : S 1 = (univ.filter (G.Adj v)).erase u := by
    ext x
    by_cases hx : x = u
    · simp [hx, S, q]
    by_cases hy : x = v
    · simp [hy, S, q, huvne.symm]
    simp [S, q, hx, hy, (qcol (p x)).2.1, (hp x).2]
  have hS2 : S 2 = univ.filter (p · = .inr 0) := by
    ext x
    by_cases hx : x = u
    · simp [hx, S, q, hpu]
    by_cases hy : x = v
    · simp [hy, S, q, huvne.symm, hpv]
    simp [S, q, hx, hy, (qcol (p x)).2.2.1]
  have hS3 : S 3 = univ.filter (p · = .inr 1) := by
    ext x
    by_cases hx : x = u
    · simp [hx, S, q, hpu]
    by_cases hy : x = v
    · simp [hy, S, q, huvne.symm, hpv]
    simp [S, q, hx, hy, (qcol (p x)).2.2.2.1]
  have hS4 : S 4 = {u} := by
    ext x
    by_cases hx : x = u
    · simp [hx, S, q]
    by_cases hy : x = v
    · simp [S, q, hy, huvne.symm]
    simp [S, q, hx, hy, (qcol (p x)).2.2.2.2.1]
  have hS5 : S 5 = {v} := by
    ext x
    by_cases hx : x = u
    · simp [hx, S, q, huvne]
    by_cases hy : x = v
    · simp [S, q, hy, huvne.symm]
    simp [S, q, hx, hy, (qcol (p x)).2.2.2.2.2]
  have h0 : #(S 0) = a-1 := by
    rw [hS0, Finset.card_erase_of_mem (by simp [huv]), ha,
      OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.ncard_neighborSet_eq_card_filter]
  have h1 : #(S 1) = b-1 := by
    rw [hS1, Finset.card_erase_of_mem (by simp [huv.symm]), hb,
      OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.ncard_neighborSet_eq_card_filter]
  have h2 : #(S 2) = c := hS2 ▸ hc.symm
  have h3 : #(S 3) = d := hS3 ▸ hd.symm
  have h4 : #(S 4) = 1 := by simp [hS4]
  have h5 : #(S 5) = 1 := by simp [hS5]
  have hadj0 (x : V) (hx : x ∈ S 0) : G.Adj u x := (Finset.mem_filter.mp (Finset.mem_erase.mp (hS0 ▸ hx)).2).2
  have hadj1 (x : V) (hx : x ∈ S 1) : G.Adj v x := (Finset.mem_filter.mp (Finset.mem_erase.mp (hS1 ▸ hx)).2).2
  have hc2 (x : V) (hx : x ∈ S 2) : p x = .inr 0 := by simpa [hS2] using hx
  have hc3 (x : V) (hx : x ∈ S 3) : p x = .inr 1 := by simpa [hS3] using hx
  have xs (i j : Fin 6) : X i j = X j i := cross_symm G _ _
  have xx0 : X 0 0 = 0 := cross_zero G _ _ fun x hx y hy h =>
    hproper x y h (((hp x).1.mpr (hadj0 x hx)).trans ((hp y).1.mpr (hadj0 y hy)).symm)
  have xx1 : X 1 1 = 0 := cross_zero G _ _ fun x hx y hy h =>
    hproper x y h (((hp x).2.mpr (hadj1 x hx)).trans ((hp y).2.mpr (hadj1 y hy)).symm)
  have xx2 : X 2 2 = 0 := cross_zero G _ _ fun x hx y hy h =>
    hproper x y h ((hc2 x hx).trans (hc2 y hy).symm)
  have xx3 : X 3 3 = 0 := cross_zero G _ _ fun x hx y hy h =>
    hproper x y h ((hc3 x hx).trans (hc3 y hy).symm)
  have xx4 : X 4 4 = 0 := by simp [X, hS4]
  have xx5 : X 5 5 = 0 := by simp [X, hS5]
  have xa0 : X 4 0 = a-1 := by
    have hf : (S 0).filter (G.Adj u) = S 0 :=
      Finset.filter_eq_self.mpr hadj0
    simp [X, hS4, hf, h0]
  have xa1 : X 5 1 = b-1 := by
    have hf : (S 1).filter (G.Adj v) = S 1 :=
      Finset.filter_eq_self.mpr hadj1
    simp [X, hS5, hf, h1]
  have x45 : X 4 5 = 1 := by simp [X, hS4, hS5, Finset.filter_singleton, huv]
  have x41 : X 4 1 = 0 := by
    rw [show X 4 1 = ∑ x ∈ ({u} : Finset V), #((S 1).filter (G.Adj x)) by rw [← hS4]]
    refine cross_zero G _ _ ?_
    intro x hx y hy h
    rw [Finset.mem_singleton.mp hx] at h
    exact (show (0 : Fin 2) ≠ 1 by decide)
      (Sum.inl.inj (((hp y).1.mpr h).symm.trans ((hp y).2.mpr (hadj1 y hy))))
  have x50 : X 5 0 = 0 := by
    rw [show X 5 0 = ∑ x ∈ ({v} : Finset V), #((S 0).filter (G.Adj x)) by rw [← hS5]]
    refine cross_zero G _ _ ?_
    intro x hx y hy h
    rw [Finset.mem_singleton.mp hx] at h
    exact (show (1 : Fin 2) ≠ 0 by decide)
      (Sum.inl.inj (((hp y).2.mpr h).symm.trans ((hp y).1.mpr (hadj0 y hy))))
  have x42 : X 4 2 = 0 := by
    rw [show X 4 2 = ∑ x ∈ ({u} : Finset V), #((S 2).filter (G.Adj x)) by rw [← hS4]]
    refine cross_zero G _ _ ?_
    intro x hx y hy h
    rw [Finset.mem_singleton.mp hx] at h
    cases ((hp y).1.mpr h).symm.trans (hc2 y hy)
  have x43 : X 4 3 = 0 := by
    rw [show X 4 3 = ∑ x ∈ ({u} : Finset V), #((S 3).filter (G.Adj x)) by rw [← hS4]]
    refine cross_zero G _ _ ?_
    intro x hx y hy h
    rw [Finset.mem_singleton.mp hx] at h
    cases ((hp y).1.mpr h).symm.trans (hc3 y hy)
  have x52 : X 5 2 = 0 := by
    rw [show X 5 2 = ∑ x ∈ ({v} : Finset V), #((S 2).filter (G.Adj x)) by rw [← hS5]]
    refine cross_zero G _ _ ?_
    intro x hx y hy h
    rw [Finset.mem_singleton.mp hx] at h
    cases ((hp y).2.mpr h).symm.trans (hc2 y hy)
  have x53 : X 5 3 = 0 := by
    rw [show X 5 3 = ∑ x ∈ ({v} : Finset V), #((S 3).filter (G.Adj x)) by rw [← hS5]]
    refine cross_zero G _ _ ?_
    intro x hx y hy h
    rw [Finset.mem_singleton.mp hx] at h
    cases ((hp y).2.mpr h).symm.trans (hc3 y hy)
  have ha1 : 1 ≤ a := by
    rw [ha, OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.ncard_neighborSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨v, by simp [huv]⟩
  have hb1 : 1 ≤ b := by
    rw [hb, OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.ncard_neighborSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨u, by simp [huv.symm]⟩
  refine ⟨X 0 1, X 0 2, X 0 3, X 1 2, X 1 3, X 2 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hs := fiber_count q (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fin.sum_univ_six] at hs
    change #(S 0) + #(S 1) + #(S 2) + #(S 3) + #(S 4) + #(S 5) = _ at hs
    rw [h0,h1,h2,h3,h4,h5] at hs
    omega
  · have hx : (∑ i : Fin 6, ∑ j : Fin 6, X i j) = ∑ x, (G.neighborSet x).ncard := by
      calc
        _ = ∑ i : Fin 6, ∑ x ∈ S i, (G.neighborSet x).ncard :=
          Finset.sum_congr rfl fun i _ => pair_degree G q i
        _ = _ := fiber_count q _
    have he := G.sum_degrees_eq_twice_card_edges
    -- Replace the graph library's finset degree and edge count with ncard.
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at he
    simp only [Fin.sum_univ_six] at hx
    rw [xs 1 0, xs 2 0, xs 3 0, xs 2 1, xs 3 1, xs 3 2, xs 0 4, xs 1 4,
      xs 2 4, xs 3 4, xs 0 5, xs 1 5, xs 2 5, xs 3 5, xs 5 4,
      xx0,xx1,xx2,xx3,xx4,xx5,xa0,xa1,x45,x41,x50,x42,x43,x52,x53] at hx
    have hdg (x : V) : G.degree x = (G.neighborSet x).ncard := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
      congr 1
      ext z
      simp
    simp_rw [hdg] at he
    omega
  · have hh := pair_degree G q 0
    change (∑ j : Fin 6, X 0 j) = ∑ x ∈ S 0, (G.neighborSet x).ncard at hh
    rw [Fin.sum_univ_six, xx0, xs 0 4, xa0, xs 0 5, x50] at hh
    have hbnd : (∑ x ∈ S 0, (G.neighborSet x).ncard) ≤ #(S 0)*b := by
      conv_rhs => rw [← show (∑ _ ∈ S 0, b) = #(S 0)*b by simp [Finset.sum_const, smul_eq_mul]]
      exact Finset.sum_le_sum fun x hx => by
        have hm := hmax u x (hadj0 x hx)
        omega
    rw [Nat.mul_sub, Nat.mul_one]
    rw [h0] at hbnd
    omega
  · have hh := pair_degree G q 1
    change (∑ j : Fin 6, X 1 j) = ∑ x ∈ S 1, (G.neighborSet x).ncard at hh
    rw [Fin.sum_univ_six, xs 1 0, xx1, xs 1 4, x41, xs 1 5, xa1] at hh
    have hbnd : (∑ x ∈ S 1, (G.neighborSet x).ncard) ≤ #(S 1)*a := by
      conv_rhs => rw [← show (∑ _ ∈ S 1, a) = #(S 1)*a by simp [Finset.sum_const, smul_eq_mul]]
      exact Finset.sum_le_sum fun x hx => by
        have hm := hmax v x (hadj1 x hx)
        omega
    rw [Nat.mul_sub, Nat.mul_one]
    rw [h1] at hbnd
    omega
  · rw [← hS2, ← hS1, Finset.sum_insert (by simp [hS2, hpu]), xs 1 2]
    have hz : #((S 1).filter (G.Adj u)) = 0 := by simpa [X, hS4] using x41
    rw [hz, zero_add]
  · rw [← hS3, ← hS1, Finset.sum_insert (by simp [hS3, hpu]), xs 1 3]
    have hz : #((S 1).filter (G.Adj u)) = 0 := by simpa [X, hS4] using x41
    rw [hz, zero_add]
  · intro W w Wpos hw hmass
    let f (i : Fin 6) : ℚ := (w i : ℚ)/W
    have Wq : (0 : ℚ) < W := by exact_mod_cast Wpos
    have hm := fiber_mass q f
    rw [Fin.sum_univ_six] at hm
    change _ = #(S 0)*f 0 + #(S 1)*f 1 + #(S 2)*f 2 + #(S 3)*f 3 + #(S 4)*f 4 + #(S 5)*f 5 at hm
    simp only [h0,h1,h2,h3,h4,h5,Nat.cast_one,one_mul] at hm
    have hm' : ((Fintype.card V/2 : ℕ) : ℚ) ≤ ∑ x, f (q x) := by
      rw [hm]
      have hmq : ((Fintype.card V/2*W : ℕ) : ℚ) ≤
          (((a-1)*w 0+(b-1)*w 1+c*w 2+d*w 3+w 4+w 5 : ℕ) : ℚ) := by exact_mod_cast hmass
      push_cast at hmq
      have hmq' := (le_div_iff₀ Wq).mpr hmq
      simpa only [f, mul_div_assoc, add_div] using hmq'
    have h := hcut u v (f ∘ q) (by
      intro x y hx hy hxy _ _
      obtain ⟨hxu,hxv⟩ : x ≠ u ∧ x ≠ v := by simpa using hx
      obtain ⟨hyu,hyv⟩ : y ≠ u ∧ y ≠ v := by simpa using hy
      simp [q, hxu, hxv, hyu, hyv, hxy]) (by
      intro x
      exact ⟨div_nonneg (Nat.cast_nonneg _) Wq.le, (div_le_one Wq).mpr (by exact_mod_cast hw (q x))⟩) hm'
    have hE := fiber_quad G q f
    change (Fintype.card V : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then f (q x)*f (q y) else 0) at h
    rw [hE] at h
    change _ < 25 * ∑ i : Fin 6, ∑ j : Fin 6, (X i j : ℚ) * (f i * f j) at h
    simp only [Fin.sum_univ_six] at h
    rw [xs 1 0, xs 2 0, xs 3 0, xs 2 1, xs 3 1, xs 3 2, xs 0 4, xs 1 4,
      xs 2 4, xs 3 4, xs 0 5, xs 1 5, xs 2 5, xs 3 5, xs 5 4,
      xx0,xx1,xx2,xx3,xx4,xx5,xa0,xa1,x45,x41,x50,x42,x43,x52,x53] at h
    have h' := (lt_div_iff₀ (pow_pos Wq 2)).mp (show (Fintype.card V : ℚ)^2 <
        (50 : ℚ) * ((X 0 1 : ℚ)*w 0*w 1+(X 0 2 : ℚ)*w 0*w 2+(X 0 3 : ℚ)*w 0*w 3+
            (X 1 2 : ℚ)*w 1*w 2+(X 1 3 : ℚ)*w 1*w 3+(X 2 3 : ℚ)*w 2*w 3+
            ((a-1 : ℕ) : ℚ)*w 0*w 4+((b-1 : ℕ) : ℚ)*w 1*w 5+w 4*w 5)/(W : ℚ)^2 from by
      convert h using 1 <;> first
      | rfl
      | simp only [f, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero, zero_add]
        field_simp [Wq.ne']
        ring)
    exact_mod_cast h'

set_option maxHeartbeats 2500000 in
private lemma small_order (n a b c d x01 x02 x03 x12 x13 x23 : ℕ)
    (hn : 24 ≤ n) (hu : n ≤ 36)
    (ha : 41*n < 250*a) (hab : a ≤ b) (hb : 1000*b < 312*n)
    (hsize : a+b+c+d = n) (hrlo : n ≤ 2*(c+d)) (hrhi : 9*(c+d) < 5*n)
    (hc : a+c < n/2) (hd : a+d < n/2)
    (hc' : 8*c < 3*n) (hd' : 8*d < 3*n)
    (he : n^2 < 9*(n*(a+b)/4))
    (ehi : 4*(x01+x02+x03+x12+x13+x23+(a+b-1)) ≤ n*(a+b))
    (da : x01+x02+x03 ≤ (a-1)*(b-1))
    (db : x01+x12+x13 ≤ (b-1)*(a-1))
    (rc : n/2 ≤ b+c → n^2*(b-1) < 50*(n/2-(c+1))*x12)
    (rd : n/2 ≤ b+d → n^2*(b-1) < 50*(n/2-(d+1))*x13)
    (cut : ∀ (W : ℕ) (w : Fin 6 → ℕ), 0 < W → (∀ i, w i ≤ W) →
      (n/2)*W ≤ (a-1)*w 0+(b-1)*w 1+c*w 2+d*w 3+w 4+w 5 →
      n^2*W^2 < 50*(x01*w 0*w 1+x02*w 0*w 2+x03*w 0*w 3+x12*w 1*w 2+
        x13*w 1*w 3+x23*w 2*w 3+(a-1)*w 0*w 4+(b-1)*w 1*w 5+w 4*w 5)) : False := by
  interval_cases n <;> norm_num at he
  · have degreeCases : (a = 4 ∧ b = 7) ∨
      (a = 5 ∧ b = 7) := by
      clear * - ha hab hb hsize hrlo hrhi hc hd hc' hd' he
      omega
    rcases degreeCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have colorCases : (c = 6 ∧ d = 7) ∨
        (c = 7 ∧ d = 6) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 24^2*2^2 < 50*(x01*0*0+x02*0*1+x03*0*2+x12*0*1+
            x13*0*2+x23*1*2+(4-1)*0*2+(7-1)*0*2+2*2) :=
          cut 2 ![0, 0, 1, 2, 2, 2] (by decide) (by decide) (by decide)
        have cut5 : 24^2*3^2 < 50*(x01*3*3+x02*3*1+x03*3*0+x12*3*1+
            x13*3*0+x23*1*0+(4-1)*3*3+(7-1)*3*0+3*0) :=
          cut 3 ![3, 3, 1, 0, 3, 0] (by decide) (by decide) (by decide)
        have cut6 : 24^2*7^2 < 50*(x01*7*7+x02*7*0+x03*7*2+x12*7*0+
            x13*7*2+x23*0*2+(4-1)*7*7+(7-1)*7*0+7*0) :=
          cut 7 ![7, 7, 0, 2, 7, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 24^2*7^2 < 50*(x01*7*7+x02*7*2+x03*7*0+x12*7*2+
            x13*7*0+x23*2*0+(4-1)*7*7+(7-1)*7*0+7*0) :=
          cut 7 ![7, 7, 2, 0, 7, 0] (by decide) (by decide) (by decide)
        have cut5 : 24^2*2^2 < 50*(x01*0*0+x02*0*2+x03*0*1+x12*0*2+
            x13*0*1+x23*2*1+(4-1)*0*2+(7-1)*0*2+2*2) :=
          cut 2 ![0, 0, 2, 1, 2, 2] (by decide) (by decide) (by decide)
        have cut6 : 24^2*3^2 < 50*(x01*3*3+x02*3*0+x03*3*1+x12*3*0+
            x13*3*1+x23*0*1+(4-1)*3*3+(7-1)*3*0+3*0) :=
          cut 3 ![3, 3, 0, 1, 3, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
    · have colorCases : (c = 6 ∧ d = 6) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 24^2*3^2 < 50*(x01*0*0+x02*0*2+x03*0*3+x12*0*2+
            x13*0*3+x23*2*3+(5-1)*0*3+(7-1)*0*3+3*3) :=
          cut 3 ![0, 0, 2, 3, 3, 3] (by decide) (by decide) (by decide)
        have cut5 : 24^2*6^2 < 50*(x01*6*6+x02*6*1+x03*6*0+x12*6*1+
            x13*6*0+x23*1*0+(5-1)*6*6+(7-1)*6*0+6*0) :=
          cut 6 ![6, 6, 1, 0, 6, 0] (by decide) (by decide) (by decide)
        have cut6 : 24^2*6^2 < 50*(x01*6*6+x02*6*0+x03*6*1+x12*6*0+
            x13*6*1+x23*0*1+(5-1)*6*6+(7-1)*6*0+6*0) :=
          cut 6 ![6, 6, 0, 1, 6, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
  · omega
  · have degreeCases : (a = 5 ∧ b = 7) ∨
      (a = 5 ∧ b = 8) := by
      clear * - ha hab hb hsize hrlo hrhi hc hd hc' hd' he
      omega
    rcases degreeCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have colorCases : (c = 7 ∧ d = 7) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 26^2*7^2 < 50*(x01*0*0+x02*0*4+x03*0*7+x12*0*4+
            x13*0*7+x23*4*7+(5-1)*0*7+(7-1)*0*7+7*7) :=
          cut 7 ![0, 0, 4, 7, 7, 7] (by decide) (by decide) (by decide)
        have cut5 : 26^2*7^2 < 50*(x01*7*7+x02*7*3+x03*7*0+x12*7*3+
            x13*7*0+x23*3*0+(5-1)*7*0+(7-1)*7*0+0*0) :=
          cut 7 ![7, 7, 3, 0, 0, 0] (by decide) (by decide) (by decide)
        have cut6 : 26^2*7^2 < 50*(x01*7*7+x02*7*0+x03*7*3+x12*7*0+
            x13*7*3+x23*0*3+(5-1)*7*0+(7-1)*7*0+0*0) :=
          cut 7 ![7, 7, 0, 3, 0, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
    · have colorCases : (c = 6 ∧ d = 7) ∨
        (c = 7 ∧ d = 6) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 26^2*6^2 < 50*(x01*6*6+x02*6*1+x03*6*0+x12*6*1+
            x13*6*0+x23*1*0+(5-1)*6*6+(8-1)*6*0+6*0) :=
          cut 6 ![6, 6, 1, 0, 6, 0] (by decide) (by decide) (by decide)
        have cut5 : 26^2*7^2 < 50*(x01*7*7+x02*7*0+x03*7*1+x12*7*0+
            x13*7*1+x23*0*1+(5-1)*7*7+(8-1)*7*0+7*0) :=
          cut 7 ![7, 7, 0, 1, 7, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 26^2*7^2 < 50*(x01*7*7+x02*7*1+x03*7*0+x12*7*1+
            x13*7*0+x23*1*0+(5-1)*7*7+(8-1)*7*0+7*0) :=
          cut 7 ![7, 7, 1, 0, 7, 0] (by decide) (by decide) (by decide)
        have cut5 : 26^2*6^2 < 50*(x01*6*6+x02*6*0+x03*6*1+x12*6*0+
            x13*6*1+x23*0*1+(5-1)*6*6+(8-1)*6*0+6*0) :=
          cut 6 ![6, 6, 0, 1, 6, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
  · have degreeCases : (a = 5 ∧ b = 8) := by
      clear * - ha hab hb hsize hrlo hrhi hc hd hc' hd' he
      omega
    rcases degreeCases with ⟨rfl,rfl⟩
    · have colorCases : (c = 7 ∧ d = 7) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 27^2*7^2 < 50*(x01*7*7+x02*7*1+x03*7*0+x12*7*1+
            x13*7*0+x23*1*0+(5-1)*7*7+(8-1)*7*0+7*0) :=
          cut 7 ![7, 7, 1, 0, 7, 0] (by decide) (by decide) (by decide)
        have cut5 : 27^2*7^2 < 50*(x01*7*7+x02*7*0+x03*7*1+x12*7*0+
            x13*7*1+x23*0*1+(5-1)*7*7+(8-1)*7*0+7*0) :=
          cut 7 ![7, 7, 0, 1, 7, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
  · have degreeCases : (a = 5 ∧ b = 8) ∨
      (a = 6 ∧ b = 8) := by
      clear * - ha hab hb hsize hrlo hrhi hc hd hc' hd' he
      omega
    rcases degreeCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have colorCases : (c = 7 ∧ d = 8) ∨
        (c = 8 ∧ d = 7) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 28^2*7^2 < 50*(x01*0*0+x02*0*4+x03*0*7+x12*0*4+
            x13*0*7+x23*4*7+(5-1)*0*7+(8-1)*0*7+7*7) :=
          cut 7 ![0, 0, 4, 7, 7, 7] (by decide) (by decide) (by decide)
        have cut5 : 28^2*7^2 < 50*(x01*7*7+x02*7*2+x03*7*0+x12*7*2+
            x13*7*0+x23*2*0+(5-1)*7*7+(8-1)*7*0+7*0) :=
          cut 7 ![7, 7, 2, 0, 7, 0] (by decide) (by decide) (by decide)
        have cut6 : 28^2*4^2 < 50*(x01*4*4+x02*4*0+x03*4*1+x12*4*0+
            x13*4*1+x23*0*1+(5-1)*4*4+(8-1)*4*0+4*0) :=
          cut 4 ![4, 4, 0, 1, 4, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 28^2*4^2 < 50*(x01*4*4+x02*4*1+x03*4*0+x12*4*1+
            x13*4*0+x23*1*0+(5-1)*4*4+(8-1)*4*0+4*0) :=
          cut 4 ![4, 4, 1, 0, 4, 0] (by decide) (by decide) (by decide)
        have cut5 : 28^2*7^2 < 50*(x01*0*0+x02*0*7+x03*0*4+x12*0*7+
            x13*0*4+x23*7*4+(5-1)*0*7+(8-1)*0*7+7*7) :=
          cut 7 ![0, 0, 7, 4, 7, 7] (by decide) (by decide) (by decide)
        have cut6 : 28^2*7^2 < 50*(x01*7*7+x02*7*0+x03*7*2+x12*7*0+
            x13*7*2+x23*0*2+(5-1)*7*7+(8-1)*7*0+7*0) :=
          cut 7 ![7, 7, 0, 2, 7, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
    · have colorCases : (c = 7 ∧ d = 7) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 28^2*7^2 < 50*(x01*0*0+x02*0*5+x03*0*7+x12*0*5+
            x13*0*7+x23*5*7+(6-1)*0*7+(8-1)*0*7+7*7) :=
          cut 7 ![0, 0, 5, 7, 7, 7] (by decide) (by decide) (by decide)
        have cut5 : 28^2*7^2 < 50*(x01*7*7+x02*7*2+x03*7*0+x12*7*2+
            x13*7*0+x23*2*0+(6-1)*7*0+(8-1)*7*0+0*0) :=
          cut 7 ![7, 7, 2, 0, 0, 0] (by decide) (by decide) (by decide)
        have cut6 : 28^2*7^2 < 50*(x01*7*7+x02*7*0+x03*7*2+x12*7*0+
            x13*7*2+x23*0*2+(6-1)*7*0+(8-1)*7*0+0*0) :=
          cut 7 ![7, 7, 0, 2, 0, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
  · have degreeCases : (a = 5 ∧ b = 8) ∨
      (a = 5 ∧ b = 9) := by
      clear * - ha hab hb hsize hrlo hrhi hc hd hc' hd' he
      omega
    rcases degreeCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have colorCases : (c = 8 ∧ d = 8) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 29^2*2^2 < 50*(x01*0*0+x02*0*1+x03*0*2+x12*0*1+
            x13*0*2+x23*1*2+(5-1)*0*2+(8-1)*0*2+2*2) :=
          cut 2 ![0, 0, 1, 2, 2, 2] (by decide) (by decide) (by decide)
        have cut5 : 29^2*4^2 < 50*(x01*4*4+x02*4*1+x03*4*0+x12*4*1+
            x13*4*0+x23*1*0+(5-1)*4*4+(8-1)*4*0+4*0) :=
          cut 4 ![4, 4, 1, 0, 4, 0] (by decide) (by decide) (by decide)
        have cut6 : 29^2*4^2 < 50*(x01*4*4+x02*4*0+x03*4*1+x12*4*0+
            x13*4*1+x23*0*1+(5-1)*4*4+(8-1)*4*0+4*0) :=
          cut 4 ![4, 4, 0, 1, 4, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
    · have colorCases : (c = 7 ∧ d = 8) ∨
        (c = 8 ∧ d = 7) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 29^2*7^2 < 50*(x01*7*7+x02*7*1+x03*7*0+x12*7*1+
            x13*7*0+x23*1*0+(5-1)*7*7+(9-1)*7*0+7*0) :=
          cut 7 ![7, 7, 1, 0, 7, 0] (by decide) (by decide) (by decide)
        have cut5 : 29^2*8^2 < 50*(x01*8*8+x02*8*0+x03*8*1+x12*8*0+
            x13*8*1+x23*0*1+(5-1)*8*8+(9-1)*8*0+8*0) :=
          cut 8 ![8, 8, 0, 1, 8, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 29^2*8^2 < 50*(x01*8*8+x02*8*1+x03*8*0+x12*8*1+
            x13*8*0+x23*1*0+(5-1)*8*8+(9-1)*8*0+8*0) :=
          cut 8 ![8, 8, 1, 0, 8, 0] (by decide) (by decide) (by decide)
        have cut5 : 29^2*7^2 < 50*(x01*7*7+x02*7*0+x03*7*1+x12*7*0+
            x13*7*1+x23*0*1+(5-1)*7*7+(9-1)*7*0+7*0) :=
          cut 7 ![7, 7, 0, 1, 7, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
  · have degreeCases : (a = 5 ∧ b = 9) ∨
      (a = 6 ∧ b = 8) ∨
      (a = 6 ∧ b = 9) := by
      clear * - ha hab hb hsize hrlo hrhi hc hd hc' hd' he
      omega
    rcases degreeCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have colorCases : (c = 7 ∧ d = 9) ∨
        (c = 8 ∧ d = 8) ∨
        (c = 9 ∧ d = 7) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 30^2*7^2 < 50*(x01*7*7+x02*7*2+x03*7*0+x12*7*2+
            x13*7*0+x23*2*0+(5-1)*7*7+(9-1)*7*0+7*0) :=
          cut 7 ![7, 7, 2, 0, 7, 0] (by decide) (by decide) (by decide)
        have cut5 : 30^2*9^2 < 50*(x01*9*9+x02*9*0+x03*9*2+x12*9*0+
            x13*9*2+x23*0*2+(5-1)*9*9+(9-1)*9*0+9*0) :=
          cut 9 ![9, 9, 0, 2, 9, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 30^2*4^2 < 50*(x01*4*4+x02*4*1+x03*4*0+x12*4*1+
            x13*4*0+x23*1*0+(5-1)*4*4+(9-1)*4*0+4*0) :=
          cut 4 ![4, 4, 1, 0, 4, 0] (by decide) (by decide) (by decide)
        have cut5 : 30^2*4^2 < 50*(x01*4*4+x02*4*0+x03*4*1+x12*4*0+
            x13*4*1+x23*0*1+(5-1)*4*4+(9-1)*4*0+4*0) :=
          cut 4 ![4, 4, 0, 1, 4, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 30^2*9^2 < 50*(x01*9*9+x02*9*2+x03*9*0+x12*9*2+
            x13*9*0+x23*2*0+(5-1)*9*9+(9-1)*9*0+9*0) :=
          cut 9 ![9, 9, 2, 0, 9, 0] (by decide) (by decide) (by decide)
        have cut5 : 30^2*7^2 < 50*(x01*7*7+x02*7*0+x03*7*2+x12*7*0+
            x13*7*2+x23*0*2+(5-1)*7*7+(9-1)*7*0+7*0) :=
          cut 7 ![7, 7, 0, 2, 7, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
    · have colorCases : (c = 8 ∧ d = 8) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 30^2*8^2 < 50*(x01*0*0+x02*0*5+x03*0*8+x12*0*5+
            x13*0*8+x23*5*8+(6-1)*0*8+(8-1)*0*8+8*8) :=
          cut 8 ![0, 0, 5, 8, 8, 8] (by decide) (by decide) (by decide)
        have cut5 : 30^2*8^2 < 50*(x01*8*8+x02*8*3+x03*8*0+x12*8*3+
            x13*8*0+x23*3*0+(6-1)*8*0+(8-1)*8*0+0*0) :=
          cut 8 ![8, 8, 3, 0, 0, 0] (by decide) (by decide) (by decide)
        have cut6 : 30^2*8^2 < 50*(x01*8*8+x02*8*0+x03*8*3+x12*8*0+
            x13*8*3+x23*0*3+(6-1)*8*0+(8-1)*8*0+0*0) :=
          cut 8 ![8, 8, 0, 3, 0, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
    · have colorCases : (c = 7 ∧ d = 8) ∨
        (c = 8 ∧ d = 7) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 30^2*7^2 < 50*(x01*7*7+x02*7*1+x03*7*0+x12*7*1+
            x13*7*0+x23*1*0+(6-1)*7*7+(9-1)*7*0+7*0) :=
          cut 7 ![7, 7, 1, 0, 7, 0] (by decide) (by decide) (by decide)
        have cut5 : 30^2*8^2 < 50*(x01*8*8+x02*8*0+x03*8*1+x12*8*0+
            x13*8*1+x23*0*1+(6-1)*8*8+(9-1)*8*0+8*0) :=
          cut 8 ![8, 8, 0, 1, 8, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 30^2*8^2 < 50*(x01*8*8+x02*8*1+x03*8*0+x12*8*1+
            x13*8*0+x23*1*0+(6-1)*8*8+(9-1)*8*0+8*0) :=
          cut 8 ![8, 8, 1, 0, 8, 0] (by decide) (by decide) (by decide)
        have cut5 : 30^2*7^2 < 50*(x01*7*7+x02*7*0+x03*7*1+x12*7*0+
            x13*7*1+x23*0*1+(6-1)*7*7+(9-1)*7*0+7*0) :=
          cut 7 ![7, 7, 0, 1, 7, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
  · have degreeCases : (a = 6 ∧ b = 9) := by
      clear * - ha hab hb hsize hrlo hrhi hc hd hc' hd' he
      omega
    rcases degreeCases with ⟨rfl,rfl⟩
    · have colorCases : (c = 8 ∧ d = 8) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 31^2*8^2 < 50*(x01*8*8+x02*8*1+x03*8*0+x12*8*1+
            x13*8*0+x23*1*0+(6-1)*8*8+(9-1)*8*0+8*0) :=
          cut 8 ![8, 8, 1, 0, 8, 0] (by decide) (by decide) (by decide)
        have cut5 : 31^2*8^2 < 50*(x01*8*8+x02*8*0+x03*8*1+x12*8*0+
            x13*8*1+x23*0*1+(6-1)*8*8+(9-1)*8*0+8*0) :=
          cut 8 ![8, 8, 0, 1, 8, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
  · have degreeCases : (a = 6 ∧ b = 9) ∨
      (a = 7 ∧ b = 9) := by
      clear * - ha hab hb hsize hrlo hrhi hc hd hc' hd' he
      omega
    rcases degreeCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have colorCases : (c = 8 ∧ d = 9) ∨
        (c = 9 ∧ d = 8) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 32^2*8^2 < 50*(x01*0*0+x02*0*5+x03*0*8+x12*0*5+
            x13*0*8+x23*5*8+(6-1)*0*8+(9-1)*0*8+8*8) :=
          cut 8 ![0, 0, 5, 8, 8, 8] (by decide) (by decide) (by decide)
        have cut5 : 32^2*4^2 < 50*(x01*4*4+x02*4*1+x03*4*0+x12*4*1+
            x13*4*0+x23*1*0+(6-1)*4*4+(9-1)*4*0+4*0) :=
          cut 4 ![4, 4, 1, 0, 4, 0] (by decide) (by decide) (by decide)
        have cut6 : 32^2*9^2 < 50*(x01*9*9+x02*9*0+x03*9*2+x12*9*0+
            x13*9*2+x23*0*2+(6-1)*9*9+(9-1)*9*0+9*0) :=
          cut 9 ![9, 9, 0, 2, 9, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 32^2*9^2 < 50*(x01*9*9+x02*9*2+x03*9*0+x12*9*2+
            x13*9*0+x23*2*0+(6-1)*9*9+(9-1)*9*0+9*0) :=
          cut 9 ![9, 9, 2, 0, 9, 0] (by decide) (by decide) (by decide)
        have cut5 : 32^2*8^2 < 50*(x01*0*0+x02*0*8+x03*0*5+x12*0*8+
            x13*0*5+x23*8*5+(6-1)*0*8+(9-1)*0*8+8*8) :=
          cut 8 ![0, 0, 8, 5, 8, 8] (by decide) (by decide) (by decide)
        have cut6 : 32^2*4^2 < 50*(x01*4*4+x02*4*0+x03*4*1+x12*4*0+
            x13*4*1+x23*0*1+(6-1)*4*4+(9-1)*4*0+4*0) :=
          cut 4 ![4, 4, 0, 1, 4, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
    · have colorCases : (c = 8 ∧ d = 8) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 32^2*4^2 < 50*(x01*0*0+x02*0*3+x03*0*4+x12*0*3+
            x13*0*4+x23*3*4+(7-1)*0*4+(9-1)*0*4+4*4) :=
          cut 4 ![0, 0, 3, 4, 4, 4] (by decide) (by decide) (by decide)
        have cut5 : 32^2*4^2 < 50*(x01*4*4+x02*4*1+x03*4*0+x12*4*1+
            x13*4*0+x23*1*0+(7-1)*4*0+(9-1)*4*0+0*0) :=
          cut 4 ![4, 4, 1, 0, 0, 0] (by decide) (by decide) (by decide)
        have cut6 : 32^2*4^2 < 50*(x01*4*4+x02*4*0+x03*4*1+x12*4*0+
            x13*4*1+x23*0*1+(7-1)*4*0+(9-1)*4*0+0*0) :=
          cut 4 ![4, 4, 0, 1, 0, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
  · have degreeCases : (a = 6 ∧ b = 9) ∨
      (a = 6 ∧ b = 10) := by
      clear * - ha hab hb hsize hrlo hrhi hc hd hc' hd' he
      omega
    rcases degreeCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have colorCases : (c = 9 ∧ d = 9) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 33^2*9^2 < 50*(x01*0*0+x02*0*5+x03*0*9+x12*0*5+
            x13*0*9+x23*5*9+(6-1)*0*9+(9-1)*0*9+9*9) :=
          cut 9 ![0, 0, 5, 9, 9, 9] (by decide) (by decide) (by decide)
        have cut5 : 33^2*9^2 < 50*(x01*9*9+x02*9*2+x03*9*0+x12*9*2+
            x13*9*0+x23*2*0+(6-1)*9*9+(9-1)*9*0+9*0) :=
          cut 9 ![9, 9, 2, 0, 9, 0] (by decide) (by decide) (by decide)
        have cut6 : 33^2*9^2 < 50*(x01*9*9+x02*9*0+x03*9*2+x12*9*0+
            x13*9*2+x23*0*2+(6-1)*9*9+(9-1)*9*0+9*0) :=
          cut 9 ![9, 9, 0, 2, 9, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
    · have colorCases : (c = 8 ∧ d = 9) ∨
        (c = 9 ∧ d = 8) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 33^2*8^2 < 50*(x01*8*8+x02*8*1+x03*8*0+x12*8*1+
            x13*8*0+x23*1*0+(6-1)*8*8+(10-1)*8*0+8*0) :=
          cut 8 ![8, 8, 1, 0, 8, 0] (by decide) (by decide) (by decide)
        have cut5 : 33^2*9^2 < 50*(x01*9*9+x02*9*0+x03*9*1+x12*9*0+
            x13*9*1+x23*0*1+(6-1)*9*9+(10-1)*9*0+9*0) :=
          cut 9 ![9, 9, 0, 1, 9, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 33^2*9^2 < 50*(x01*9*9+x02*9*1+x03*9*0+x12*9*1+
            x13*9*0+x23*1*0+(6-1)*9*9+(10-1)*9*0+9*0) :=
          cut 9 ![9, 9, 1, 0, 9, 0] (by decide) (by decide) (by decide)
        have cut5 : 33^2*8^2 < 50*(x01*8*8+x02*8*0+x03*8*1+x12*8*0+
            x13*8*1+x23*0*1+(6-1)*8*8+(10-1)*8*0+8*0) :=
          cut 8 ![8, 8, 0, 1, 8, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
  · have degreeCases : (a = 6 ∧ b = 10) ∨
      (a = 7 ∧ b = 9) ∨
      (a = 7 ∧ b = 10) := by
      clear * - ha hab hb hsize hrlo hrhi hc hd hc' hd' he
      omega
    rcases degreeCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have colorCases : (c = 8 ∧ d = 10) ∨
        (c = 9 ∧ d = 9) ∨
        (c = 10 ∧ d = 8) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 34^2*4^2 < 50*(x01*4*4+x02*4*1+x03*4*0+x12*4*1+
            x13*4*0+x23*1*0+(6-1)*4*4+(10-1)*4*0+4*0) :=
          cut 4 ![4, 4, 1, 0, 4, 0] (by decide) (by decide) (by decide)
        have cut5 : 34^2*5^2 < 50*(x01*5*5+x02*5*0+x03*5*1+x12*5*0+
            x13*5*1+x23*0*1+(6-1)*5*5+(10-1)*5*0+5*0) :=
          cut 5 ![5, 5, 0, 1, 5, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 34^2*9^2 < 50*(x01*9*9+x02*9*2+x03*9*0+x12*9*2+
            x13*9*0+x23*2*0+(6-1)*9*9+(10-1)*9*0+9*0) :=
          cut 9 ![9, 9, 2, 0, 9, 0] (by decide) (by decide) (by decide)
        have cut5 : 34^2*9^2 < 50*(x01*9*9+x02*9*0+x03*9*2+x12*9*0+
            x13*9*2+x23*0*2+(6-1)*9*9+(10-1)*9*0+9*0) :=
          cut 9 ![9, 9, 0, 2, 9, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 34^2*5^2 < 50*(x01*5*5+x02*5*1+x03*5*0+x12*5*1+
            x13*5*0+x23*1*0+(6-1)*5*5+(10-1)*5*0+5*0) :=
          cut 5 ![5, 5, 1, 0, 5, 0] (by decide) (by decide) (by decide)
        have cut5 : 34^2*4^2 < 50*(x01*4*4+x02*4*0+x03*4*1+x12*4*0+
            x13*4*1+x23*0*1+(6-1)*4*4+(10-1)*4*0+4*0) :=
          cut 4 ![4, 4, 0, 1, 4, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
    · have colorCases : (c = 9 ∧ d = 9) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 34^2*3^2 < 50*(x01*0*0+x02*0*2+x03*0*3+x12*0*2+
            x13*0*3+x23*2*3+(7-1)*0*3+(9-1)*0*3+3*3) :=
          cut 3 ![0, 0, 2, 3, 3, 3] (by decide) (by decide) (by decide)
        have cut5 : 34^2*3^2 < 50*(x01*3*3+x02*3*1+x03*3*0+x12*3*1+
            x13*3*0+x23*1*0+(7-1)*3*0+(9-1)*3*0+0*0) :=
          cut 3 ![3, 3, 1, 0, 0, 0] (by decide) (by decide) (by decide)
        have cut6 : 34^2*3^2 < 50*(x01*3*3+x02*3*0+x03*3*1+x12*3*0+
            x13*3*1+x23*0*1+(7-1)*3*0+(9-1)*3*0+0*0) :=
          cut 3 ![3, 3, 0, 1, 0, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
    · have colorCases : (c = 8 ∧ d = 9) ∨
        (c = 9 ∧ d = 8) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 34^2*4^2 < 50*(x01*4*4+x02*4*1+x03*4*0+x12*4*1+
            x13*4*0+x23*1*0+(7-1)*4*0+(10-1)*4*0+0*0) :=
          cut 4 ![4, 4, 1, 0, 0, 0] (by decide) (by decide) (by decide)
        have cut5 : 34^2*9^2 < 50*(x01*9*9+x02*9*0+x03*9*2+x12*9*0+
            x13*9*2+x23*0*2+(7-1)*9*0+(10-1)*9*0+0*0) :=
          cut 9 ![9, 9, 0, 2, 0, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 34^2*9^2 < 50*(x01*9*9+x02*9*2+x03*9*0+x12*9*2+
            x13*9*0+x23*2*0+(7-1)*9*0+(10-1)*9*0+0*0) :=
          cut 9 ![9, 9, 2, 0, 0, 0] (by decide) (by decide) (by decide)
        have cut5 : 34^2*4^2 < 50*(x01*4*4+x02*4*0+x03*4*1+x12*4*0+
            x13*4*1+x23*0*1+(7-1)*4*0+(10-1)*4*0+0*0) :=
          cut 4 ![4, 4, 0, 1, 0, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
  · have degreeCases : (a = 6 ∧ b = 10) ∨
      (a = 7 ∧ b = 10) := by
      clear * - ha hab hb hsize hrlo hrhi hc hd hc' hd' he
      omega
    rcases degreeCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have colorCases : (c = 9 ∧ d = 10) ∨
        (c = 10 ∧ d = 9) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 35^2*9^2 < 50*(x01*0*0+x02*0*5+x03*0*9+x12*0*5+
            x13*0*9+x23*5*9+(6-1)*0*9+(10-1)*0*9+9*9) :=
          cut 9 ![0, 0, 5, 9, 9, 9] (by decide) (by decide) (by decide)
        have cut5 : 35^2*9^2 < 50*(x01*9*9+x02*9*2+x03*9*0+x12*9*2+
            x13*9*0+x23*2*0+(6-1)*9*9+(10-1)*9*0+9*0) :=
          cut 9 ![9, 9, 2, 0, 9, 0] (by decide) (by decide) (by decide)
        have cut6 : 35^2*5^2 < 50*(x01*5*5+x02*5*0+x03*5*1+x12*5*0+
            x13*5*1+x23*0*1+(6-1)*5*5+(10-1)*5*0+5*0) :=
          cut 5 ![5, 5, 0, 1, 5, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 35^2*5^2 < 50*(x01*5*5+x02*5*1+x03*5*0+x12*5*1+
            x13*5*0+x23*1*0+(6-1)*5*5+(10-1)*5*0+5*0) :=
          cut 5 ![5, 5, 1, 0, 5, 0] (by decide) (by decide) (by decide)
        have cut5 : 35^2*9^2 < 50*(x01*0*0+x02*0*9+x03*0*5+x12*0*9+
            x13*0*5+x23*9*5+(6-1)*0*9+(10-1)*0*9+9*9) :=
          cut 9 ![0, 0, 9, 5, 9, 9] (by decide) (by decide) (by decide)
        have cut6 : 35^2*9^2 < 50*(x01*9*9+x02*9*0+x03*9*2+x12*9*0+
            x13*9*2+x23*0*2+(6-1)*9*9+(10-1)*9*0+9*0) :=
          cut 9 ![9, 9, 0, 2, 9, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
    · have colorCases : (c = 9 ∧ d = 9) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 35^2*3^2 < 50*(x01*0*0+x02*0*2+x03*0*3+x12*0*2+
            x13*0*3+x23*2*3+(7-1)*0*3+(10-1)*0*3+3*3) :=
          cut 3 ![0, 0, 2, 3, 3, 3] (by decide) (by decide) (by decide)
        have cut5 : 35^2*9^2 < 50*(x01*9*9+x02*9*2+x03*9*0+x12*9*2+
            x13*9*0+x23*2*0+(7-1)*9*0+(10-1)*9*0+0*0) :=
          cut 9 ![9, 9, 2, 0, 0, 0] (by decide) (by decide) (by decide)
        have cut6 : 35^2*9^2 < 50*(x01*9*9+x02*9*0+x03*9*2+x12*9*0+
            x13*9*2+x23*0*2+(7-1)*9*0+(10-1)*9*0+0*0) :=
          cut 9 ![9, 9, 0, 2, 0, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
  · have degreeCases : (a = 6 ∧ b = 11) ∨
      (a = 7 ∧ b = 10) ∨
      (a = 7 ∧ b = 11) ∨
      (a = 8 ∧ b = 10) := by
      clear * - ha hab hb hsize hrlo hrhi hc hd hc' hd' he
      omega
    rcases degreeCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have colorCases : (c = 8 ∧ d = 11) ∨
        (c = 9 ∧ d = 10) ∨
        (c = 10 ∧ d = 9) ∨
        (c = 11 ∧ d = 8) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 36^2*4^2 < 50*(x01*4*4+x02*4*1+x03*4*0+x12*4*1+
            x13*4*0+x23*1*0+(6-1)*4*4+(11-1)*4*0+4*0) :=
          cut 4 ![4, 4, 1, 0, 4, 0] (by decide) (by decide) (by decide)
        have cut5 : 36^2*11^2 < 50*(x01*11*11+x02*11*0+x03*11*2+x12*11*0+
            x13*11*2+x23*0*2+(6-1)*11*11+(11-1)*11*0+11*0) :=
          cut 11 ![11, 11, 0, 2, 11, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 36^2*9^2 < 50*(x01*9*9+x02*9*2+x03*9*0+x12*9*2+
            x13*9*0+x23*2*0+(6-1)*9*9+(11-1)*9*0+9*0) :=
          cut 9 ![9, 9, 2, 0, 9, 0] (by decide) (by decide) (by decide)
        have cut5 : 36^2*5^2 < 50*(x01*5*5+x02*5*0+x03*5*1+x12*5*0+
            x13*5*1+x23*0*1+(6-1)*5*5+(11-1)*5*0+5*0) :=
          cut 5 ![5, 5, 0, 1, 5, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 36^2*5^2 < 50*(x01*5*5+x02*5*1+x03*5*0+x12*5*1+
            x13*5*0+x23*1*0+(6-1)*5*5+(11-1)*5*0+5*0) :=
          cut 5 ![5, 5, 1, 0, 5, 0] (by decide) (by decide) (by decide)
        have cut5 : 36^2*9^2 < 50*(x01*9*9+x02*9*0+x03*9*2+x12*9*0+
            x13*9*2+x23*0*2+(6-1)*9*9+(11-1)*9*0+9*0) :=
          cut 9 ![9, 9, 0, 2, 9, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 36^2*11^2 < 50*(x01*11*11+x02*11*2+x03*11*0+x12*11*2+
            x13*11*0+x23*2*0+(6-1)*11*11+(11-1)*11*0+11*0) :=
          cut 11 ![11, 11, 2, 0, 11, 0] (by decide) (by decide) (by decide)
        have cut5 : 36^2*4^2 < 50*(x01*4*4+x02*4*0+x03*4*1+x12*4*0+
            x13*4*1+x23*0*1+(6-1)*4*4+(11-1)*4*0+4*0) :=
          cut 4 ![4, 4, 0, 1, 4, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
    · have colorCases : (c = 9 ∧ d = 10) ∨
        (c = 10 ∧ d = 9) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 36^2*3^2 < 50*(x01*0*0+x02*0*2+x03*0*3+x12*0*2+
            x13*0*3+x23*2*3+(7-1)*0*3+(10-1)*0*3+3*3) :=
          cut 3 ![0, 0, 2, 3, 3, 3] (by decide) (by decide) (by decide)
        have cut5 : 36^2*3^2 < 50*(x01*3*3+x02*3*1+x03*3*0+x12*3*1+
            x13*3*0+x23*1*0+(7-1)*3*0+(10-1)*3*0+0*0) :=
          cut 3 ![3, 3, 1, 0, 0, 0] (by decide) (by decide) (by decide)
        have cut6 : 36^2*10^2 < 50*(x01*10*10+x02*10*0+x03*10*3+x12*10*0+
            x13*10*3+x23*0*3+(7-1)*10*0+(10-1)*10*0+0*0) :=
          cut 10 ![10, 10, 0, 3, 0, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 36^2*10^2 < 50*(x01*10*10+x02*10*3+x03*10*0+x12*10*3+
            x13*10*0+x23*3*0+(7-1)*10*0+(10-1)*10*0+0*0) :=
          cut 10 ![10, 10, 3, 0, 0, 0] (by decide) (by decide) (by decide)
        have cut5 : 36^2*3^2 < 50*(x01*0*0+x02*0*3+x03*0*2+x12*0*3+
            x13*0*2+x23*3*2+(7-1)*0*3+(10-1)*0*3+3*3) :=
          cut 3 ![0, 0, 3, 2, 3, 3] (by decide) (by decide) (by decide)
        have cut6 : 36^2*3^2 < 50*(x01*3*3+x02*3*0+x03*3*1+x12*3*0+
            x13*3*1+x23*0*1+(7-1)*3*0+(10-1)*3*0+0*0) :=
          cut 3 ![3, 3, 0, 1, 0, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega
    · have colorCases : (c = 8 ∧ d = 10) ∨
        (c = 9 ∧ d = 9) ∨
        (c = 10 ∧ d = 8) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 36^2*8^2 < 50*(x01*8*8+x02*8*1+x03*8*0+x12*8*1+
            x13*8*0+x23*1*0+(7-1)*8*8+(11-1)*8*0+8*0) :=
          cut 8 ![8, 8, 1, 0, 8, 0] (by decide) (by decide) (by decide)
        have cut5 : 36^2*10^2 < 50*(x01*10*10+x02*10*0+x03*10*1+x12*10*0+
            x13*10*1+x23*0*1+(7-1)*10*10+(11-1)*10*0+10*0) :=
          cut 10 ![10, 10, 0, 1, 10, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 36^2*9^2 < 50*(x01*9*9+x02*9*1+x03*9*0+x12*9*1+
            x13*9*0+x23*1*0+(7-1)*9*9+(11-1)*9*0+9*0) :=
          cut 9 ![9, 9, 1, 0, 9, 0] (by decide) (by decide) (by decide)
        have cut5 : 36^2*9^2 < 50*(x01*9*9+x02*9*0+x03*9*1+x12*9*0+
            x13*9*1+x23*0*1+(7-1)*9*9+(11-1)*9*0+9*0) :=
          cut 9 ![9, 9, 0, 1, 9, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 36^2*10^2 < 50*(x01*10*10+x02*10*1+x03*10*0+x12*10*1+
            x13*10*0+x23*1*0+(7-1)*10*10+(11-1)*10*0+10*0) :=
          cut 10 ![10, 10, 1, 0, 10, 0] (by decide) (by decide) (by decide)
        have cut5 : 36^2*8^2 < 50*(x01*8*8+x02*8*0+x03*8*1+x12*8*0+
            x13*8*1+x23*0*1+(7-1)*8*8+(11-1)*8*0+8*0) :=
          cut 8 ![8, 8, 0, 1, 8, 0] (by decide) (by decide) (by decide)
        clear * - da db rC rD cut4 cut5
        norm_num at da db rC rD cut4 cut5
        omega
    · have colorCases : (c = 9 ∧ d = 9) := by
        clear * - hsize hrlo hrhi hc hd hc' hd'
        omega
      rcases colorCases with ⟨rfl,rfl⟩
      · have rC := rc (by decide)
        have rD := rd (by decide)
        have cut4 : 36^2*9^2 < 50*(x01*0*0+x02*0*7+x03*0*9+x12*0*7+
            x13*0*9+x23*7*9+(8-1)*0*9+(10-1)*0*9+9*9) :=
          cut 9 ![0, 0, 7, 9, 9, 9] (by decide) (by decide) (by decide)
        have cut5 : 36^2*9^2 < 50*(x01*9*9+x02*9*2+x03*9*0+x12*9*2+
            x13*9*0+x23*2*0+(8-1)*9*0+(10-1)*9*0+0*0) :=
          cut 9 ![9, 9, 2, 0, 0, 0] (by decide) (by decide) (by decide)
        have cut6 : 36^2*9^2 < 50*(x01*9*9+x02*9*0+x03*9*2+x12*9*0+
            x13*9*2+x23*0*2+(8-1)*9*0+(10-1)*9*0+0*0) :=
          cut 9 ![9, 9, 0, 2, 0, 0] (by decide) (by decide) (by decide)
        clear * - ehi db rC rD cut4 cut5 cut6
        norm_num at ehi db rC rD cut4 cut5 cut6
        omega

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro reach short V _ _ G _ u v p
  dsimp only
  intro hn ht h3 he9 he8 hD hmom hind h5 hpair htriple hquad hcub hcomp
    hdeg huv hord hdu he4 hmax hR hrlo hrhi hRlo hRhi hp hproper h4 hrem hfloor hs hcut
  let a := (G.neighborSet u).ncard
  let b := (G.neighborSet v).ncard
  let C (i : Fin 2) := (univ : Finset V).filter (p · = .inr i)
  let c := #(C 0)
  let d := #(C 1)
  obtain ⟨x01,x02,x03,x12,x13,x23,hsize,he,da,db,hm0,hm1,hcuts⟩ :=
    anchor_palette G u v p huv hp hproper hmax hcut a b c d rfl rfl rfl rfl
  have hr : (Set.univ \ (G.neighborSet u ∪ G.neighborSet v)).ncard = c+d := by
    change a+b+(Set.univ \ (G.neighborSet u ∪ G.neighborSet v)).ncard = _ at hR
    omega
  have hs0 : a+c < Fintype.card V/2 := hs 0
  have hs1 : a+d < Fintype.card V/2 := hs 1
  have hgap : 4*a+4 ≤ Fintype.card V ∧ a+2+Fintype.card V%2 ≤ b := by omega
  have hlarge : 37 ≤ Fintype.card V := by
    by_contra! h
    have hc (i : Fin 2) : 8*(C i).card < 3*Fintype.card V := by
      rw [← Set.ncard_coe_finset]
      apply hind
      intro x hx y hy _
      exact fun hxy => hproper x y hxy
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have heb : Fintype.card V^2 < 9*(Fintype.card V*(a+b)/4) := by
      change 4*G.edgeSet.ncard ≤ Fintype.card V*(a+b) at he4
      omega
    have hf0 (hf : Fintype.card V/2 ≤ b+c) :
        Fintype.card V^2*(b-1) < 50*(Fintype.card V/2-(c+1))*x12 := by
      rw [← hm0]
      exact hfloor v u 0 (Or.inr ⟨rfl,rfl⟩) hf
    have hf1 (hf : Fintype.card V/2 ≤ b+d) :
        Fintype.card V^2*(b-1) < 50*(Fintype.card V/2-(d+1))*x13 := by
      rw [← hm1]
      exact hfloor v u 1 (Or.inr ⟨rfl,rfl⟩) hf
    exact small_order (Fintype.card V) a b c d x01 x02 x03 x12 x13 x23 hn (by omega)
      hdu hord (hdeg v) hsize (hr ▸ hrlo) (hr ▸ hrhi) (hs 0) (hs 1) (hc 0) (hc 1) heb
      (he ▸ he4) da db hf0 hf1 hcuts
  by_cases hv : ∃ i : Fin 2, Fintype.card V/2 ≤ b+(C i).card
  · exact reach V G u v p hlarge ht h3 he9 he8 hD hmom hind h5 hpair htriple hquad hcub hcomp
      hdeg huv hord hdu he4 hmax hR hrlo hrhi hRlo hRhi hp hproper h4 hrem hfloor hs hgap hv hcut
  · exact short V G u v p hlarge ht h3 he9 he8 hD hmom hind h5 hpair htriple hquad hcub hcomp
      hdeg huv hord hdu he4 hmax hR hrlo hrhi hRlo hRhi hp hproper h4 hrem hfloor hs hgap
      (fun i => Nat.lt_of_not_ge fun hi => hv ⟨i, hi⟩) hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

