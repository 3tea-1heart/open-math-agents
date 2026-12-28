import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
The root neighborhoods and the seven nonempty cycle classes leave at least
four vertices outside the selected triple. Every triple vertex has at
least two residual neighbors. The resulting integer bounds exclude small
orders before the split by the smaller root degree. Both children retain
the exact size and residual degree sum of the selected triple.
-/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n:= Fintype.card V
  let e:= G.edgeSet.ncard
  let N:= G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R:= Set.univ \ (N u∪N v)
  G.CliqueFree 3 → (n=21∨23≤n∧n≠26) → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  G.Adj u v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,G.Adj x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,G.Adj x y∧2*(d x+d y)<n) →
  ∀ c : R→Fin 7, let s i := Nat.card {x : R // c x=i}
  Function.Surjective c →
  (∀ x y,G.Adj x.1 y.1 ↔ c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  E R=(∑ i,s i*s (i+1)) →
  (∀ x : R,((G.induce R).neighborSet x).ncard=s (c x+1)+s (c x-1)) →
  (∑ i,s i)+d u+d v=n →
  (∀ x,∃ i,∀ y : R,G.Adj x y.1 → c y=i∨c y=i+2∨c y=i+4) →
  (∀ i (x y : R),c x=i+1 → c y=i+3 →
    2*(((N x.1∪N y.1)\R).ncard+s i+s (i+2)+s (i+4))<n) →
  (∀ (x : R) a,a=u∨a=v →
    2*(d a+((N x.1\R)\N a).ncard+s (c x+1)+s (c x-1))<n) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∀ i, let T : Set V := {x | ∃ h : x∈R, c ⟨x,h⟩=i∨c ⟨x,h⟩=i+2∨c ⟨x,h⟩=i+4}
  let k:= T.ncard
  let P a := E (N a∪T)
  let J := ∑ x∈T.toFinset,(N x∩R).ncard
  let I : Finset (Fin 7) := {i,i+2,i+4}
  (∀ j,k≥s j+s (j+2)+s (j+4)) → n/2≤d u+k →
  d u<k∧k≤d v → 4*d u≤n →
  n^2*d u<50*P u*(n/2-k) →
  n^2*k<50*P v*(n/2-d v) →
  P u+J≤k*((n-1)/2-d v) → P v+J≤k*((n-1)/2-d u) →
  P u≤P v → d u+d v+k+4≤n → k=∑ j∈I,s j → J=∑ j∈I,s j*(s (j+1)+s (j-1)) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n:= Fintype.card V
  let e:= G.edgeSet.ncard
  let N:= G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R:= Set.univ \ (N u∪N v)
  G.CliqueFree 3 → (n=21∨23≤n∧n≠26) → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  G.Adj u v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,G.Adj x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,G.Adj x y∧2*(d x+d y)<n) →
  ∀ c : R→Fin 7, let s i := Nat.card {x : R // c x=i}
  Function.Surjective c →
  (∀ x y,G.Adj x.1 y.1 ↔ c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  E R=(∑ i,s i*s (i+1)) →
  (∀ x : R,((G.induce R).neighborSet x).ncard=s (c x+1)+s (c x-1)) →
  (∑ i,s i)+d u+d v=n →
  (∀ x,∃ i,∀ y : R,G.Adj x y.1 → c y=i∨c y=i+2∨c y=i+4) →
  (∀ i (x y : R),c x=i+1 → c y=i+3 →
    2*(((N x.1∪N y.1)\R).ncard+s i+s (i+2)+s (i+4))<n) →
  (∀ (x : R) a,a=u∨a=v →
    2*(d a+((N x.1\R)\N a).ncard+s (c x+1)+s (c x-1))<n) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∀ i, let T : Set V := {x | ∃ h : x∈R, c ⟨x,h⟩=i∨c ⟨x,h⟩=i+2∨c ⟨x,h⟩=i+4}
  let k:= T.ncard
  let P a := E (N a∪T)
  let J := ∑ x∈T.toFinset,(N x∩R).ncard
  let I : Finset (Fin 7) := {i,i+2,i+4}
  (∀ j,k≥s j+s (j+2)+s (j+4)) → n/2≤d u+k →
  d u<k∧k≤d v → n<4*d u →
  n^2*d u<50*P u*(n/2-k) →
  n^2*k<50*P v*(n/2-d v) →
  P u+J≤k*((n-1)/2-d v) → P v+J≤k*((n-1)/2-d u) →
  P u≤P v → d u+d v+k+4≤n → k=∑ j∈I,s j → J=∑ j∈I,s j*(s (j+1)+s (j-1)) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

section

private lemma smallNumbers (n a b k P J : ℕ)
    (hn : 12 ≤ n) (hn20 : n ≤ 20) (ht : a+b+k+4 ≤ n)
    (hheavy : n < 2*(a+b)) (horder : a < k ∧ k ≤ b) (hmaxB : 200*b < 69*n)
    (fu : n^2*a < 50*P*(n/2-k)) (huCap : P+J ≤ k*((n-1)/2-b))
    (hj : 2*k ≤ J) : False := by
  have hnCases : n=19 ∧ a=4 ∧ b=6 ∧ k=5 := by
    clear fu huCap hj
    interval_cases n <;> omega
  rcases hnCases with ⟨rfl,rfl,rfl,rfl⟩
  norm_num at fu huCap hj
  omega

private lemma tripleStats {V : Type} [Fintype V] (G : SimpleGraph V) {R : Set V}
    [Fintype R] (c : R → Fin 7) (i : Fin 7)
    (hrdeg : ∀ x : R, ((G.induce R).neighborSet x).ncard =
      Nat.card {y : R // c y = c x+1} + Nat.card {y : R // c y = c x-1}) :
    let T : Set V := {x | ∃ h : x ∈ R, c ⟨x,h⟩=i ∨ c ⟨x,h⟩=i+2 ∨ c ⟨x,h⟩=i+4}
    let s (j : Fin 7) := Nat.card {x : R // c x=j}
    let I : Finset (Fin 7) := {i,i+2,i+4}
    ∀ (ft : Fintype T), T.ncard = (∑ j ∈ I,s j) ∧
      (∑ x ∈ @Set.toFinset V T ft, (G.neighborSet x ∩ R).ncard) =
        ∑ j ∈ I,s j*(s (j+1)+s (j-1)) := by
  classical
  dsimp only
  let T : Set V := {x | ∃ h : x ∈ R, c ⟨x,h⟩=i ∨ c ⟨x,h⟩=i+2 ∨ c ⟨x,h⟩=i+4}
  let s (j : Fin 7) := Nat.card {x : R // c x=j}
  let I : Finset (Fin 7) := {i,i+2,i+4}
  let U : Finset R := univ.filter (fun x => c x ∈ I)
  let f : R ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  intro ft

  have hU : U.map f = @Set.toFinset V T ft := by
    ext x
    simp [U, f, T, I]
  have hfib (j : Fin 7) (hj : j ∈ I) : (U.filter (fun x => c x=j)).card = s j := by
    have hfe : U.filter (fun x => c x=j) = univ.filter (fun x => c x=j) := by
      ext x
      simp only [U, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨h ▸ hj, h⟩⟩
    rw [hfe, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hmaps : ∀ x ∈ U, c x ∈ I := fun _ hx => (mem_filter.mp hx).2
  have hsum (g : Fin 7 → ℕ) : ∑ x ∈ U, g (c x) = ∑ j ∈ I, s j*g j := by
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps g]
    exact Finset.sum_congr rfl (fun j hj => by rw [Finset.sum_const, Nat.nsmul_eq_mul,hfib j hj])
  have hdeg (x : R) : (G.neighborSet x.1 ∩ R).ncard = s (c x+1)+s (c x-1) := by
    have him : Subtype.val '' (G.induce R).neighborSet x = G.neighborSet x.1 ∩ R := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, z.property⟩
      · rintro ⟨hy, hz⟩
        exact ⟨⟨y,hz⟩, hy, rfl⟩
    rw [← him, Set.ncard_image_of_injective _ Subtype.val_injective, hrdeg]
  change T.ncard = ∑ j ∈ I,s j ∧
    (∑ x ∈ @Set.toFinset V T ft, (G.neighborSet x ∩ R).ncard) = ∑ j ∈ I,s j*(s (j+1)+s (j-1))
  rw [@Set.ncard_eq_toFinset_card' V T ft, ← hU, Finset.card_map, Finset.sum_map]
  constructor
  · simpa using hsum (fun _ => 1)
  · simp only [f, Function.Embedding.coeFn_mk, hdeg]
    exact hsum (fun j => s (j+1)+s (j-1))

private lemma tripleDegreeLower (s : Fin 7 → ℕ) (i : Fin 7) (hs : ∀ j, 0 < s j) :
    let I : Finset (Fin 7) := {i,i+2,i+4}
    (∑ j,s j) + (∑ j ∈ I,s j) ≤ (∑ j ∈ I,s j*(s (j+1)+s (j-1))) + 4 := by
  dsimp only
  have h02 : ∀ i : Fin 7, i ≠ i+2 := by decide
  have h04 : ∀ i : Fin 7, i ≠ i+4 := by decide
  have h24 : ∀ i : Fin 7, i+2 ≠ i+4 := by decide
  have hcycle : ∀ j : Fin 7, j ∈ ({i,i+1,i+2,i+3,i+4,i+5,i+6} : Finset (Fin 7)) := by
    have h : ∀ i j : Fin 7, j ∈ ({i,i+1,i+2,i+3,i+4,i+5,i+6} : Finset (Fin 7)) := by decide
    exact h i
  have hfull : ({i,i+1,i+2,i+3,i+4,i+5,i+6} : Finset (Fin 7)) = univ := by
    ext j
    exact iff_of_true (hcycle j) (mem_univ j)
  have hsum (g : Fin 7 → ℕ) :
      (∑ j : Fin 7,g j) = g i+g (i+1)+g (i+2)+g (i+3)+g (i+4)+g (i+5)+g (i+6) := by
    rw [← hfull]
    fin_cases i <;> simp [Finset.sum_insert, Finset.sum_singleton] <;> omega
  have htri (g : Fin 7 → ℕ) :
      (∑ j ∈ ({i,i+2,i+4} : Finset (Fin 7)),g j) = g i+g (i+2)+g (i+4) := by
    simp [Finset.sum_insert, h02 i, h04 i, h24 i]
    omega
  have h1 : ∀ i : Fin 7, i-1=i+6 := by decide
  have h2 : ∀ i : Fin 7, i+2+1=i+3 := by decide
  have h3 : ∀ i : Fin 7, i+2-1=i+1 := by decide
  have h4 : ∀ i : Fin 7, i+4+1=i+5 := by decide
  have h5 : ∀ i : Fin 7, i+4-1=i+3 := by decide
  rw [hsum, htri, htri, h1, h2, h3, h4, h5]
  have bound (a b : ℕ) (ha : 0<a) (hb : 0<b) : a+b ≤ a*b+1 := by
    have hh : 0 ≤ ((a : ℤ)-1)*((b : ℤ)-1) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ha)) (sub_nonneg.mpr (by exact_mod_cast hb))
    exact_mod_cast (show (a : ℤ)+b ≤ (a : ℤ)*b+1 by linarith only [hh])
  have h01 := bound _ _ (hs i) (hs (i+1))
  have h06 := bound _ _ (hs i) (hs (i+6))
  have h23 := bound _ _ (hs (i+2)) (hs (i+3))
  have h45 := bound _ _ (hs (i+4)) (hs (i+5))
  have h21 : s (i+2) ≤ s (i+2)*s (i+1) := Nat.le_mul_of_pos_right _ (hs _)
  have h43 : s (i+4) ≤ s (i+4)*s (i+3) := Nat.le_mul_of_pos_right _ (hs _)
  simp only [Nat.mul_add]
  omega


private lemma possibleOrders (n a b k r P J : ℕ)
    (hn : 12 ≤ n) (ht : a+b+k+4 ≤ n) (hr : a+b+r=n)
    (hheavy : n < 2*(a+b)) (horder : a < k ∧ k ≤ b) (hb : 200*b < 69*n)
    (hcov : n/2 ≤ a+k) (ha : 93*n < 500*a)
    (hf : n^2*a < 50*P*(n/2-k)) (hc : P+J ≤ k*((n-1)/2-b))
    (hj : 2*k ≤ J) (hj' : r+k ≤ J+4) :
    n = 21 ∨ 23 ≤ n ∧ n ≠ 26 := by
  have hn21 : 21 ≤ n := by
    by_contra! h
    exact smallNumbers n a b k P J hn (by omega) ht hheavy horder hb hf hc hj
  by_contra! h
  have hnCases : n = 22 ∨ n = 26 := by omega
  rcases hnCases with rfl | rfl
  · norm_num at hb hcov hf hc
    have hb7 : b = 7 := by omega
    have hk : k = 6 ∨ k = 7 := by omega
    rcases hk with rfl | rfl <;> rw [hb7] at hc <;> norm_num at hf hc <;> omega
  · norm_num at hb hcov hf hc
    have hb8 : b = 8 := by omega
    have hk : k = 7 ∨ k = 8 := by omega
    rcases hk with rfl | rfl <;> rw [hb8] at hc <;> norm_num at hf hc <;> omega

end

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro low high V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple c surj hc obs he hrdeg hsize
    hprofile pair_cap root_cap cut i hmaxT hcovU horder fu fv huCap hvCap hle
  classical
  let n := Fintype.card V
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  let T : Set V := {x | ∃ hx : x∈R, c ⟨x,hx⟩=i∨c ⟨x,hx⟩=i+2∨c ⟨x,hx⟩=i+4}
  let P := (G.induce (N u ∪ T)).edgeSet.ncard
  let a := (N u).ncard
  let b := (N v).ncard
  let k := T.ncard
  let J := ∑ x ∈ T.toFinset, (N x ∩ R).ncard
  have huvDisj : Disjoint (N u) (N v) := by
    refine Set.disjoint_left.mpr fun x hxu hxv => ?_
    exact G.isIndepSet_neighborSet_of_triangleFree htf x hxu.symm hxv.symm huv.ne huv
  have hR : a+b+R.ncard=n := by
    have h := Set.ncard_add_ncard_compl (N u ∪ N v)
    rw [Set.ncard_union_eq huvDisj] at h
    simpa [n, Nat.card_eq_fintype_card, R, a, b, Set.compl_eq_univ_sdiff] using h
  let pick (j : Fin 7) : R := (surj j).choose
  have hp (j : Fin 7) : c (pick j)=j := (surj j).choose_spec
  have hpInj : Function.Injective pick := by
    intro x y h
    rw [← hp x, ← hp y, h]
  let color (j : Fin 4) : Fin 7 := i + (![1,3,5,6] : Fin 4 → Fin 7) j
  have hcolors : ∀ v : Fin 7, ∀ j : Fin 4,
      let x := v + (![1,3,5,6] : Fin 4 → Fin 7) j
      x ≠ v ∧ x ≠ v+2 ∧ x ≠ v+4 := by decide
  have hci : ∀ v : Fin 7, ∀ (j j' : Fin 4),
      v + (![1,3,5,6] : Fin 4 → Fin 7) j = v + (![1,3,5,6] : Fin 4 → Fin 7) j' → j=j' := by decide
  let extra : Set V := Set.range fun j : Fin 4 => (pick (color j)).1
  have heCard : extra.ncard=4 := by
    rw [Set.ncard_range_of_injective]
    · simp
    · exact Subtype.val_injective.comp (hpInj.comp (hci i))
  have haR : T ∪ extra ⊆ R := by
    intro x hx
    rcases hx with ⟨hx,_⟩ | ⟨j,rfl⟩
    · exact hx
    · exact (pick (color j)).property
  have hdisj : Disjoint T extra := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨hx, hx'⟩ ⟨j,rfl⟩
    change c (pick (color j))=i ∨ c (pick (color j))=i+2 ∨
      c (pick (color j))=i+4 at hx'
    rw [hp] at hx'
    exact hx'.elim (hcolors i j).1 (fun h => h.elim (hcolors i j).2.1 (hcolors i j).2.2)
  have hbR := Set.ncard_le_ncard haR
  rw [Set.ncard_union_eq hdisj, heCard] at hbR
  have htR : a+b+k+4≤n := by
    change k+4≤R.ncard at hbR
    omega
  have hj : 2*k≤J := by
    have hs (j : Fin 7) : 0 < Nat.card {x : R // c x=j} := by
      let : Nonempty {x : R // c x=j} := ⟨⟨pick j, hp j⟩⟩
      exact Nat.card_pos
    have hpoint (x : V) (hx : x∈T.toFinset) : 2 ≤ (N x ∩ R).ncard := by
      obtain ⟨hxR, _⟩ : x∈T := Set.mem_toFinset.mp hx
      let z : R := ⟨x,hxR⟩
      have hh : Subtype.val '' (G.induce R).neighborSet z = N x ∩ R := by
        ext y
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨hw,w.property⟩
        · rintro ⟨hxy, hy⟩
          exact ⟨⟨y,hy⟩,hxy,rfl⟩
      rw [← hh, Set.ncard_image_of_injective _ Subtype.val_injective,hrdeg z]
      have h1 := hs (c z+1)
      have h2 := hs (c z-1)
      exact Nat.add_le_add h1 h2
    have h := Finset.sum_le_sum hpoint
    simpa [J, k, Set.ncard_eq_toFinset_card', Nat.mul_comm] using h
  have htotal : (∑ j, Nat.card {x : R // c x=j}) + a + b = n := by
    change (∑ j, Nat.card {x : R // c x=j}) = R.ncard at hsize
    rw [hsize]
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hR
  let s (j : Fin 7) := Nat.card {x : R // c x=j}
  let I : Finset (Fin 7) := {i,i+2,i+4}
  have hk : k = ∑ j ∈ I,s j := (tripleStats G c i hrdeg (inferInstance : Fintype T)).1
  have hJ : J = ∑ j ∈ I,s j*(s (j+1)+s (j-1)) := (tripleStats G c i hrdeg (inferInstance : Fintype T)).2
  have hJ' (ft : Fintype T) : (∑ x ∈ @Set.toFinset V T ft, (N x ∩ R).ncard) =
      ∑ j ∈ I,s j*(s (j+1)+s (j-1)) := (tripleStats G c i hrdeg ft).2
  have hs (j : Fin 7) : 0 < s j := by
    let : Nonempty {x : R // c x=j} := ⟨⟨pick j, hp j⟩⟩
    exact Nat.card_pos
  have hbound := tripleDegreeLower s i hs
  change (∑ j,s j) + (∑ j ∈ I,s j) ≤ (∑ j ∈ I,s j*(s (j+1)+s (j-1))) + 4 at hbound
  have hsize' : (∑ j,s j) = R.ncard := hsize
  rw [hsize', ← hk, ← hJ] at hbound
  have hn' := possibleOrders n a b k R.ncard P J hn htR hR hheavy horder (hdeg v)
    hcovU hdu fu huCap hj hbound
  by_cases h : 4*a ≤ n
  · exact low V G u v htf hn' helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hheavy hdu hmax hsum hrlo hrhi hedge c surj hc obs he hrdeg htotal hprofile
      pair_cap root_cap cut i hmaxT hcovU horder h fu fv huCap hvCap hle htR hk (hJ' _)
  · exact high V G u v htf hn' helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hheavy hdu hmax hsum hrlo hrhi hedge c surj hc obs he hrdeg htotal hprofile
      pair_cap root_cap cut i hmaxT hcovU horder (lt_of_not_ge h) fu fv huCap hvCap hle htR hk (hJ' _)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
