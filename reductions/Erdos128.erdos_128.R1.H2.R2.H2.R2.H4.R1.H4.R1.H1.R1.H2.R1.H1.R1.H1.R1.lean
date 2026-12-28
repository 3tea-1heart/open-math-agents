import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1

/-!
The graph outside the residual cycle, together with any one cycle class,
is not bipartite. A two-coloring there would extend to four colors by
alternating two new colors on the six remaining cycle classes. Split on
whether all consecutive residual classes are joined completely.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 12≤n → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  G.Adj u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,G.Adj x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,G.Adj x y∧2*(d x+d y)<n) →
  (∃ x y z,¬G.Adj x y∧¬G.Adj x z∧¬G.Adj y z∧n≤2*(N x∪N y∪N z).ncard) →
  (26≤n → ∃ a b c s,a≠c∧b≠s∧G.Adj a b∧G.Adj b c∧G.Adj c s∧G.Adj s a) →
  ∀ f : Fin 7 → R, let a i (x : R) := G.Adj (f i).1 x.1
  Function.Injective f → (∀ i,a i (f (i+1))) →
  ∀ c : R→Fin 7, (∀ i,c (f i)=i) →
  (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
  (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  (∀ x y,c x+1=c y∨c y+1=c x → G.Adj x.1 y.1) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 12≤n → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  G.Adj u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,G.Adj x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,G.Adj x y∧2*(d x+d y)<n) →
  (∃ x y z,¬G.Adj x y∧¬G.Adj x z∧¬G.Adj y z∧n≤2*(N x∪N y∪N z).ncard) →
  (26≤n → ∃ a b c s,a≠c∧b≠s∧G.Adj a b∧G.Adj b c∧G.Adj c s∧G.Adj s a) →
  ∀ f : Fin 7 → R, let a i (x : R) := G.Adj (f i).1 x.1
  Function.Injective f → (∀ i,a i (f (i+1))) →
  ∀ c : R→Fin 7, (∀ i,c (f i)=i) →
  (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
  (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  (∃ x y,c x+1=c y∧¬G.Adj x.1 y.1) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

section CycleColoring

private lemma alternate (i x y : Fin 7) (hx : x ≠ i) (hy : y ≠ i)
    (hxy : x + 1 = y ∨ y + 1 = x) :
    (x-i).val % 2 ≠ (y-i).val % 2 :=
  (by decide : ∀ a b c : Fin 7, b ≠ a → c ≠ a →
    (b + 1 = c ∨ c + 1 = b) → (b-a).val % 2 ≠ (c-a).val % 2)
    i x y hx hy hxy

private lemma extend_two_color {V : Type} (G : SimpleGraph V) (R : Set V)
    (c : R → Fin 7)
    (hstep : ∀ x y, G.Adj x.1 y.1 → c x + 1 = c y ∨ c y + 1 = c x)
    (i : Fin 7) (h : (G.induce {x | ∀ hx : x ∈ R, c ⟨x,hx⟩ = i}).Colorable 2) :
    G.Colorable 4 := by
  classical
  obtain ⟨g⟩ := h
  let P : Set V := {x | ∀ hx : x ∈ R, c ⟨x,hx⟩ = i}
  have outside (x : V) (hx : x ∉ P) : x ∈ R := by
    by_contra hn
    exact hx (fun hr => (hn hr).elim)
  have different (x : V) (hx : x ∉ P) : c ⟨x, outside x hx⟩ ≠ i := by
    intro he
    exact hx (fun _ => he)
  let color (x : V) : Fin 4 :=
    if hx : x ∈ P then
      ⟨(g ⟨x,hx⟩).val, Nat.lt_trans (g ⟨x,hx⟩).isLt (by decide)⟩
    else
      ⟨2 + (c ⟨x, outside x hx⟩ - i).val % 2, by omega⟩
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro x y hxy he
  have hv := congrArg Fin.val he
  by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
  · simp only [color, dif_pos hx, dif_pos hy] at hv
    exact g.valid (show (G.induce P).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy) (Fin.ext hv)
  · have hl := (g ⟨x,hx⟩).isLt
    simp only [color, dif_pos hx, dif_neg hy] at hv
    omega
  · have hl := (g ⟨y,hy⟩).isLt
    simp only [color, dif_neg hx, dif_pos hy] at hv
    omega
  · simp only [color, dif_neg hx, dif_neg hy] at hv
    exact alternate i _ _ (different x hx) (different y hy) (hstep _ _ hxy)
      (Nat.add_left_cancel hv)

end CycleColoring

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro hfull hmissing V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step cut
  have obstruct (i : Fin 7) : ¬(G.induce
      {x | ∀ hx : x ∈ Set.univ \ (G.neighborSet u ∪ G.neighborSet v), c ⟨x,hx⟩=i}).Colorable 2 :=
    fun h => hcol (extend_two_color G _ c step i h)
  by_cases hc : ∀ x y, c x + 1 = c y → G.Adj x.1 y.1
  · have back (x y : ↥(Set.univ \ (G.neighborSet u ∪ G.neighborSet v)))
        (h : c x + 1 = c y ∨ c y + 1 = c x) : G.Adj x.1 y.1 :=
      h.elim (hc x y) (fun h' => (hc y x h').symm)
    exact hfull V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
      obstruct back cut
  · push Not at hc
    exact hmissing V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
      obstruct hc cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
