import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Split according to whether the residual set has exactly half the vertices.
Apply uniform rational weights to the residual set and to complements of
nonadjacent neighborhood unions. In the equality case the union of the
anchor neighborhoods also supplies a half-order cut.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (p : V → Fin 2 ⊕ Fin 2),
    let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
    let d x := (N x).ncard; let D := ∑ x, d x^2
    let E (S : Set V) := (G.induce S).edgeSet.ncard
    let A := N u ∪ N v; let R := Set.univ \ A; let r := R.ncard; let k := n/2
    let C i := univ.filter (p · = .inr i)
    let m x y i := ∑ z ∈ insert y (C i), (((univ.filter (G.Adj x)).erase y).filter (G.Adj z)).card
    52 ≤ n → n%2=0 → G.CliqueFree 3 → ¬G.Colorable 3 →
    n^2 < 9*e → 8*e ≤ n^2 → 2*D ≤ n*e → 11240*D+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬G.Adj x y → let S := N x ∪ N y
      2*S.ncard < n ∧ 2*(Sᶜ).ncard^2 < 25*E (Sᶜ)) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a≠b ∧ a≠c ∧ b≠c ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c ∧
      n ≤ 2*S.ncard ∧ n^2 < 50*E S) →
    10*n*e < 6*D+n^3 → 3*n*D+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 1000*d x < 312*n) → G.Adj u v → d u ≤ d v → 41*n < 250*d u →
    4*e ≤ n*(d u+d v) → (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    d u+d v+r=n → n=2*r → n^2<50*E A →
    2*r^2 < 25*E R → 1000*E R < 47*n^2 →
    (∀ x, (p x=.inl 0 ↔ G.Adj u x) ∧ (p x=.inl 1 ↔ G.Adj v x)) →
    (∀ x y, G.Adj x y → p x≠p y) →
    (∃ a b c d, a≠c ∧ b≠d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard < r) →
    (∀ x y i, (x=u ∧ y=v ∨ x=v ∧ y=u) → k ≤ d x+(C i).card →
      n^2*(d x-1) < 50*(k-((C i).card+1))*m x y i) →
    (∃ i, k ≤ d u+(C i).card) →
    (∀ z t (w : V → ℚ), (∀ x y, x∉({u,v} : Set V) → y∉({u,v} : Set V) → p x=p y →
      (G.Adj z x ↔ G.Adj z y) → (G.Adj t x ↔ G.Adj t y) → w x=w y) →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (k : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (p : V → Fin 2 ⊕ Fin 2),
    let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
    let d x := (N x).ncard; let D := ∑ x, d x^2
    let E (S : Set V) := (G.induce S).edgeSet.ncard
    let A := N u ∪ N v; let R := Set.univ \ A; let r := R.ncard; let k := n/2
    let C i := univ.filter (p · = .inr i)
    let m x y i := ∑ z ∈ insert y (C i), (((univ.filter (G.Adj x)).erase y).filter (G.Adj z)).card
    52 ≤ n → n%2=0 → G.CliqueFree 3 → ¬G.Colorable 3 →
    n^2 < 9*e → 8*e ≤ n^2 → 2*D ≤ n*e → 11240*D+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬G.Adj x y → let S := N x ∪ N y
      2*S.ncard < n ∧ 2*(Sᶜ).ncard^2 < 25*E (Sᶜ)) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a≠b ∧ a≠c ∧ b≠c ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c ∧
      n ≤ 2*S.ncard ∧ n^2 < 50*E S) →
    10*n*e < 6*D+n^3 → 3*n*D+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 1000*d x < 312*n) → G.Adj u v → d u ≤ d v → 41*n < 250*d u →
    4*e ≤ n*(d u+d v) → (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    d u+d v+r=n → n+2≤2*r → 9*r<5*n →
    2*r^2 < 25*E R → 1000*E R < 47*n^2 →
    (∀ x, (p x=.inl 0 ↔ G.Adj u x) ∧ (p x=.inl 1 ↔ G.Adj v x)) →
    (∀ x y, G.Adj x y → p x≠p y) →
    (∃ a b c d, a≠c ∧ b≠d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard < r) →
    (∀ x y i, (x=u ∧ y=v ∨ x=v ∧ y=u) → k ≤ d x+(C i).card →
      n^2*(d x-1) < 50*(k-((C i).card+1))*m x y i) →
    (∃ i, k ≤ d u+(C i).card) →
    (∀ z t (w : V → ℚ), (∀ x y, x∉({u,v} : Set V) → y∉({u,v} : Set V) → p x=p y →
      (G.Adj z x ↔ G.Adj z y) → (G.Adj t x ↔ G.Adj t y) → w x=w y) →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (k : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) → False

section Helpers

private lemma r_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Set V) [DecidablePred (· ∈ R)] (x : V) :
    (G.neighborSet x ∩ R).ncard = #(R.toFinset.filter (G.Adj x)) := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborSet, and_comm]

private lemma sum_r_eq_two_mul_E {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Set V) [DecidablePred (· ∈ R)] :
    ∑ x ∈ R.toFinset, (G.neighborSet x ∩ R).ncard =
      2 * (G.induce R).edgeSet.ncard := by
  classical
  have hdeg : ∀ x : R, (G.induce R).degree x = (G.neighborSet x.1 ∩ R).ncard := by
    intro x
    rw [r_eq_card_filter, SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ R))]
    congr 1
    ext y
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
      Function.Embedding.coe_subtype, Set.mem_toFinset, Finset.mem_filter]
    constructor
    · rintro ⟨⟨w, hw⟩, hadj, rfl⟩
      exact ⟨hw, hadj⟩
    · rintro ⟨hy, hadj⟩
      exact ⟨⟨y, hy⟩, hadj, rfl⟩
  have h1 : (G.induce R).edgeSet.ncard = #(G.induce R).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp_rw [hdeg]
  rw [← Finset.sum_coe_sort R.toFinset (fun x => (G.neighborSet x ∩ R).ncard)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ => Set.mem_toFinset)) _ _ (fun _ => rfl)

private lemma density_of_scaled_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    (hn : 0 < Fintype.card V) (heven : Fintype.card V % 2 = 0)
    (hhalf : Fintype.card V / 2 ≤ S.ncard)
    (hcut : ∀ (w : V → ℚ), (∀ x y, (x ∈ S ↔ y ∈ S) → w x=w y) →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((Fintype.card V/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) :
    2*S.ncard^2 < 25*(G.induce S).edgeSet.ncard := by
  classical
  let k := Fintype.card V / 2
  let r := S.ncard
  let q : ℚ := (k : ℚ)/r
  let w (x : V) : ℚ := if x ∈ S then q else 0
  have hk : 0 < k := by dsimp [k]; omega
  have hr : 0 < (r : ℚ) := by exact_mod_cast (lt_of_lt_of_le hk hhalf)
  have hqr : 0 < q := div_pos (by exact_mod_cast hk) hr
  have hqle : q ≤ 1 := (div_le_one hr).2 (by exact_mod_cast hhalf)
  have hmass : (∑ x, w x) = (k : ℚ) := by
    simp only [w, ← Finset.sum_filter]
    rw [show univ.filter (· ∈ S) = S.toFinset by ext x; simp,
      Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card']
    change (r : ℚ) * ((k : ℚ)/r) = (k : ℚ)
    field_simp
  have hquad : (∑ x, ∑ y, if G.Adj x y then w x*w y else 0) =
      2 * ((G.induce S).edgeSet.ncard : ℚ) * q^2 := by
    have hrow (x : V) : (∑ y, if G.Adj x y then w x*w y else 0) =
        if x ∈ S then (((G.neighborSet x ∩ S).ncard : ℕ) : ℚ)*q^2 else 0 := by
      by_cases hx : x ∈ S
      · rw [if_pos hx, r_eq_card_filter]
        simp only [w, if_pos hx]
        simp_rw [mul_ite, mul_zero, ← ite_and, ← Finset.sum_filter]
        rw [show univ.filter (fun y => G.Adj x y ∧ y ∈ S) = S.toFinset.filter (G.Adj x) by
          ext y
          simp [and_comm]]
        simp [pow_two, nsmul_eq_mul]
      · simp [w, hx]
    simp_rw [hrow, ← Finset.sum_filter, ← Finset.sum_mul]
    rw [show univ.filter (· ∈ S) = S.toFinset by ext x; simp]
    rw [← Nat.cast_sum, sum_r_eq_two_mul_E]
    push_cast
    ring
  have hc := hcut w (fun x y h => by simp [w, h]) (fun x => by
    by_cases hx : x ∈ S
    · simpa [w, hx] using And.intro hqr.le hqle
    · simp [w, hx]) hmass.ge
  rw [hquad] at hc
  have hnK : (Fintype.card V : ℚ) = 2*(k : ℚ) := by
    exact_mod_cast (show Fintype.card V = 2*k by dsimp [k]; omega)
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
  rw [hnK] at hc
  have hmul : (2*(k : ℚ))^2*(r : ℚ)^2 <
      25*(2*((G.induce S).edgeSet.ncard : ℚ)*q^2)*(r : ℚ)^2 :=
    mul_lt_mul_of_pos_right hc (sq_pos_of_pos hr)
  have hnum : (q : ℚ)^2 * (r : ℚ)^2 = (k : ℚ)^2 := by
    dsimp [q]
    field_simp
  rw [mul_assoc (25 : ℚ), mul_assoc (2 * _ : ℚ), hnum] at hmul
  have hfinal : 2*(r : ℚ)^2 < 25*((G.induce S).edgeSet.ncard : ℚ) := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (k : ℚ))
    calc
      _ = ((2*(k : ℚ))^2*(r : ℚ)^2)/2 := by ring
      _ < (25*(2*((G.induce S).edgeSet.ncard : ℚ)*(k : ℚ)^2))/2 :=
        div_lt_div_of_pos_right hmul (by norm_num)
      _ = _ := by ring
  exact_mod_cast hfinal

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hsat hgap V _ _ G _ u v p
  dsimp only
  intro hn hev ht h3 he9 he8 hD hmom hind h5 hpair htriple hquad hcub hcomp
    hdeg huv hord hdu he4 hmax hR hrlo hrhi hRlo hRhi hp hproper h4 hrem hfloor hreach hcut
  let A := G.neighborSet u ∪ G.neighborSet v
  let R := Set.univ \ A
  let n := Fintype.card V
  change 52 ≤ n at hn
  change n % 2 = 0 at hev
  change n ≤ 2*R.ncard at hrlo
  have hcompCard (S : Set V) : S.ncard + (Sᶜ).ncard = n := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  have hdR : 2*R.ncard^2 < 25*(G.induce R).edgeSet.ncard := by
    apply density_of_scaled_cut G R (show 0 < n by omega) hev
    · change n/2 ≤ R.ncard
      omega
    · intro w hw
      apply hcut u v w
      intro x y _ _ _ hx hy
      apply hw
      simp [R, A, SimpleGraph.mem_neighborSet, hx, hy]
  have hpair' (z t : V) (hzt : ¬G.Adj z t) :
      let S := G.neighborSet z ∪ G.neighborSet t
      2*S.ncard < n ∧ 2*(Sᶜ).ncard^2 < 25*(G.induce (Sᶜ)).edgeSet.ncard := by
    let S := G.neighborSet z ∪ G.neighborSet t
    have hs : 2*S.ncard < n := hpair z t hzt
    have hcard : S.ncard+(Sᶜ).ncard=n := hcompCard S
    refine ⟨hs, density_of_scaled_cut G (Sᶜ) (by omega) hev (by omega) ?_⟩
    intro w hw
    apply hcut z t w
    intro x y _ _ _ hx hy
    apply hw
    change (¬(G.Adj z x ∨ G.Adj t x)) ↔ ¬(G.Adj z y ∨ G.Adj t y)
    rw [hx, hy]
  by_cases heq : n=2*R.ncard
  · have hcard : A.ncard+R.ncard=n := by
      simpa only [R, Set.compl_eq_univ_sdiff] using hcompCard A
    have hdA := density_of_scaled_cut G A (show 0 < n by omega) hev
      (show n/2 ≤ A.ncard by omega) (by
        intro w hw
        apply hcut u v w
        intro x y _ _ _ hx hy
        apply hw
        change (G.Adj u x ∨ G.Adj v x) ↔ (G.Adj u y ∨ G.Adj v y)
        rw [hx, hy])
    have heA : n^2 < 50*(G.induce A).edgeSet.ncard := by
      have heqA : n = 2*A.ncard := by omega
      rw [heqA]
      nlinarith
    exact hsat V G u v p hn hev ht h3 he9 he8 hD hmom hind h5 hpair' htriple hquad hcub hcomp
      hdeg huv hord hdu he4 hmax hR heq heA hdR hRhi hp hproper h4 hrem hfloor hreach hcut
  · have hstrict : n+2 ≤ 2*R.ncard := by omega
    exact hgap V G u v p hn hev ht h3 he9 he8 hD hmom hind h5 hpair' htriple hquad hcub hcomp
      hdeg huv hord hdu he4 hmax hR hstrict hrhi hdR hRhi hp hproper h4 hrem hfloor hreach hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
