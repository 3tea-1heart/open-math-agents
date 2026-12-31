import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-!
Rotate the cycle so the external vertex meets positions zero and two.
Keep a residual witness if one exists. Otherwise every external double
attachment meets an endpoint of the maximal edge. Replacing position one
by the witness gives a second degree sum bound.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (not_adj_of_cliqueFree_three)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let A := G.Adj
  G.CliqueFree 3 → 26 ≤ n → 197*n^2 < 2000*e → 9*e ≤ n^2 → ¬ G.Colorable 4 →
  11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ c : V → Fin 5, ∀ x y, A x y → c x+1 = c y ∨ c y+1 = c x) →
  (∀ x y, ¬ A x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*(∑ x, d x^2)+n^3 →
  3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∀ x, 200*d x < 69*n) → (∃ x, 4*d x < n) →
  A u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u → 8*(d u+d v) < 5*n →
  (∀ x y, A x y → d x+d y ≤ d u+d v) →
  3*n^2 < 500*E R → 250*E R < 11*n^2 →
  (∃ x y, A x y ∧ 2*(d x+d y) < n) →
  (∃ x y z, ¬ A x y ∧ ¬ A x z ∧ ¬ A y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
  (let q := E (N u ∪ N v)
   n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
  ∀ (f : Fin 5 → R) (z : V),
  let g := fun i => (f i).1
  Function.Injective f → (∀ i, A (g i) (g (i+1))) →
  (∀ x, #((univ : Finset (Fin 5)).filter fun i => A x (g i)) ≤ 2) →
  (∀ i, z ≠ g i) → (∀ i, A z (g i) ↔ i=0 ∨ i=2) →
  2*((∑ i, d (g i))-d (g 1)+max (d z) (d (g 1))) ≤ 5*(d u+d v) →
  z ∈ R →
  (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
  let c (x : V) : Fin 5 := if x=u then 3 else if x=v then 4 else
    if A u x then 0 else if A v x then 1 else 2
  let p (x : V) := (c x,fun i => (decide (x=g i),decide (A x (g i))))
  (∀ w : Fin 5 × (Fin 5 → Bool × Bool) → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
   ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
   (n : ℚ)^2 < 25*∑ x, ∑ y, if A x y then w (p x)*w (p y) else 0) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let A := G.Adj
  G.CliqueFree 3 → 26 ≤ n → 197*n^2 < 2000*e → 9*e ≤ n^2 → ¬ G.Colorable 4 →
  11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ c : V → Fin 5, ∀ x y, A x y → c x+1 = c y ∨ c y+1 = c x) →
  (∀ x y, ¬ A x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*(∑ x, d x^2)+n^3 →
  3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∀ x, 200*d x < 69*n) → (∃ x, 4*d x < n) →
  A u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u → 8*(d u+d v) < 5*n →
  (∀ x y, A x y → d x+d y ≤ d u+d v) →
  3*n^2 < 500*E R → 250*E R < 11*n^2 →
  (∃ x y, A x y ∧ 2*(d x+d y) < n) →
  (∃ x y z, ¬ A x y ∧ ¬ A x z ∧ ¬ A y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
  (let q := E (N u ∪ N v)
   n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
  ∀ (f : Fin 5 → R) (z : V),
  let g := fun i => (f i).1
  Function.Injective f → (∀ i, A (g i) (g (i+1))) →
  (∀ x, #((univ : Finset (Fin 5)).filter fun i => A x (g i)) ≤ 2) →
  (∀ i, z ≠ g i) → (∀ i, A z (g i) ↔ i=0 ∨ i=2) →
  2*((∑ i, d (g i))-d (g 1)+max (d z) (d (g 1))) ≤ 5*(d u+d v) →
  z ∉ R → (∀ x ∈ R, (∀ j, x ≠ g j) → ∀ i, A x (g i) → ¬ A x (g (i+2))) →
  (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
  let c (x : V) : Fin 5 := if x=u then 3 else if x=v then 4 else
    if A u x then 0 else if A v x then 1 else 2
  let p (x : V) := (c x,fun i => (decide (x=g i),decide (A x (g i))))
  (∀ w : Fin 5 × (Fin 5 → Bool × Bool) → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
   ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
   (n : ℚ)^2 < 25*∑ x, ∑ y, if A x y then w (p x)*w (p y) else 0) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ V _ _ G _ u v n e N d E R hTF hn hlo hhi hnot4 hmom hα hC5 hpair
    hquad hcub hcompl hΔ hδ hmaxEdge huv hord hheavy hdu hmax hRlo hRhi hlight htriple _
    hq f hf hcycle hcap _ hdouble hInt c p hcut
  classical
  let hit (z : V) (i : Fin 5) :=
    (∀ k, z ≠ (f k).1) ∧ G.Adj z (f i).1 ∧ G.Adj z (f (i+2)).1
  have rotate (z : V) (i : Fin 5) (hz : hit z i) :
      let r (j : Fin 5) := f (j+i)
      let g (j : Fin 5) := (r j).1
      Function.Injective r ∧ (∀ j, G.Adj (g j) (g (j+1))) ∧
      (∀ x, #((univ : Finset (Fin 5)).filter fun j => G.Adj x (g j)) ≤ 2) ∧
      (∀ j, z ≠ g j) ∧ (∀ j, G.Adj z (g j) ↔ j=0 ∨ j=2) ∧
      2*((∑ j, d (g j))-d (g 1)+max (d z) (d (g 1))) ≤ 5*(d u+d v) := by
    dsimp only
    let r (j : Fin 5) := f (j+i)
    let g (j : Fin 5) := (r j).1
    have hr : Function.Injective r := fun _ _ h => add_right_cancel (hf h)
    have hg (j : Fin 5) : G.Adj (g j) (g (j+1)) := by
      simpa only [g, r, add_right_comm] using hcycle (j+i)
    have h0 : G.Adj z (g 0) := by simpa only [g, r, zero_add] using hz.2.1
    have h2 : G.Adj z (g 2) := by simpa only [g, r, add_comm] using hz.2.2
    refine ⟨hr, hg, ?_, fun j => hz.1 (j+i), ?_, ?_⟩
    · intro x
      let σ : Fin 5 ≃ Fin 5 := Equiv.addRight i
      have heq : ((univ : Finset (Fin 5)).filter fun j => G.Adj x (g j)).map
          σ.toEmbedding = univ.filter (fun j => G.Adj x (f j).1) := by
        ext j
        simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact hk
        · intro hj
          refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
          change G.Adj x (f (σ (σ.symm j))).1
          rwa [σ.apply_symm_apply j]
      rw [← card_map σ.toEmbedding, heq]
      exact hcap x
    · intro j
      fin_cases j
      · exact iff_of_true h0 (by decide)
      · exact iff_of_false (not_adj_of_cliqueFree_three hTF h0 (hg 0)) (by decide)
      · exact iff_of_true h2 (by decide)
      · exact iff_of_false (not_adj_of_cliqueFree_three hTF h2 (hg 2)) (by decide)
      · exact iff_of_false (not_adj_of_cliqueFree_three hTF h0 (hg 4).symm) (by decide)
    · have m0 : d (g 0) + d (g 1) ≤ d u + d v := hmax _ _ (hg 0)
      have m1 : d (g 1) + d (g 2) ≤ d u + d v := hmax _ _ (hg 1)
      have m2 : d (g 2) + d (g 3) ≤ d u + d v := hmax _ _ (hg 2)
      have m3 : d (g 3) + d (g 4) ≤ d u + d v := hmax _ _ (hg 3)
      have m4 : d (g 4) + d (g 0) ≤ d u + d v := hmax _ _ (hg 4)
      have mz0 := hmax _ _ h0
      have mz2 := hmax _ _ h2
      change 2*((∑ j, d (g j))-d (g 1)+max (d z) (d (g 1))) ≤ 5*(d u+d v)
      rw [Fin.sum_univ_five]
      omega
  have profile (i : Fin 5) (w : Fin 5 × (Fin 5 → Bool × Bool) → ℚ)
      (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
      (hm : ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (c x, fun j =>
        (decide (x=(f (j+i)).1), decide (G.Adj x (f (j+i)).1)))) :
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then
        w (c x, fun j => (decide (x=(f (j+i)).1), decide (G.Adj x (f (j+i)).1))) *
        w (c y, fun j => (decide (y=(f (j+i)).1), decide (G.Adj y (f (j+i)).1))) else 0 :=
    hcut (fun q => w (q.1, fun j => q.2 (j+i))) (fun q => hw _) hm
  by_cases hR : ∃ z ∈ R, ∃ i, hit z i
  · obtain ⟨z, hzR, i, hz⟩ := hR
    obtain ⟨hr, hg, hc, hne, hits, hdeg⟩ := rotate z i hz
    exact h₁ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu (hmaxEdge u v huv) hmax hRlo hRhi hlight htriple hq
      (fun j => f (j+i)) z hr hg hc hne hits hdeg hzR hInt (profile i)
  · obtain ⟨z, i, hz⟩ := hdouble
    obtain ⟨hr, hg, hc, hne, hits, hdeg⟩ := rotate z i hz
    have hno (x : V) (hx : x ∈ R) (hxne : ∀ j : Fin 5, x ≠ (f (j+i)).1)
        (j : Fin 5) (hxj : G.Adj x (f (j+i)).1) :
        ¬ G.Adj x (f ((j+2)+i)).1 := by
      intro hxj'
      apply hR
      refine ⟨x, hx, j+i, ?_, hxj, ?_⟩
      · intro k
        let σ : Fin 5 ≃ Fin 5 := Equiv.addRight i
        have hh := hxne (σ.symm k)
        change x ≠ (f (σ (σ.symm k))).1 at hh
        rwa [σ.apply_symm_apply k] at hh
      · simpa only [add_right_comm] using hxj'
    exact h₂ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu (hmaxEdge u v huv) hmax hRlo hRhi hlight htriple hq
      (fun j => f (j+i)) z hr hg hc hne hits hdeg (fun h => hR ⟨z, h, i, hz⟩)
      hno hInt (profile i)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
