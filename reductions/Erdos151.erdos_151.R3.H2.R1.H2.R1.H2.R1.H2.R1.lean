import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1

-- Reduction Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H2
-- Credit: @ThatServerGuy

/-!
Count edges from a minimal obstruction to the complement of any set
containing its nonisolated vertices. At threshold fourteen and order
73 an independent neighbourhood exchange sharpens the bounds.
-/
namespace OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1
open SimpleGraph Finset
open scoped Classical

def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  (∀ J : SimpleGraph (Fin n), J.edgeFinset.card < G.edgeFinset.card →
    J.cliqueTransversalNumber < G.cliqueTransversalNumber) →
  ∀ v, let p := (univ.filter (fun x => G.Adj v x ∧ ∃ z, G.Adj v z ∧ G.Adj x z)).card
  p = 0 ∨ 5 ≤ p

def H2 : Prop := ∀ (n b : ℕ) (G J : SimpleGraph (Fin n)),
  let q := fun x => (univ.filter (J.Adj x)).card
  let B := univ.filter fun x => 0 < q x
  let p := fun v => (univ.filter (fun x => G.Adj v x ∧ ∃ z, G.Adj v z ∧ G.Adj x z)).card
  (∀ S : Finset (Fin n), (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) → S.card ≤ b) →
  J ≤ G → J.edgeFinset.card ≤ (J.cliqueFinset 3).card →
  (∀ x ∈ B, 8 ≤ q x) →
  (∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z) →
  ∀ (D : Finset (Fin n)) (c : ℕ), B ⊆ D → c ≤ 8 → (∀ x ∈ D, c ≤ p x) →
  (4*n + c*b + (84 - 8*c))*B.card + 4*(∑ x ∈ B, (q x - 8)) +
    8*(B.filter (fun x => 9 ≤ q x)).card +
    6*(∑ x ∈ B, (b - (univ.filter (G.Adj x)).card)) +
    6*((J.cliqueFinset 3).card - J.edgeFinset.card) ≤
    (2*b*b + 4*b)*B.card + c*(∑ x ∈ B, (Dᶜ.filter (G.Adj x)).card)

def H3 : Prop := ∀ (n b : ℕ) (G : SimpleGraph (Fin n)),
  let p := fun v => (univ.filter (fun x => G.Adj v x ∧ ∃ z, G.Adj v z ∧ G.Adj x z)).card
  (∀ S : Finset (Fin n), (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) → S.card ≤ b) →
  (∀ v, p v = 0 ∨ 5 ≤ p v) →
  (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  ∃ J : SimpleGraph (Fin n),
    let q := fun x => (univ.filter (J.Adj x)).card
    let B := univ.filter fun x => 0 < q x
    let good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    J ≤ G ∧ ¬ good J ∧ (∀ L, L < J → good L) ∧
    J.edgeFinset.card ≤ (J.cliqueFinset 3).card ∧
    (∀ x ∈ B, 8 ≤ q x) ∧
    (∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z) ∧ B.Nonempty ∧
    (n = 73 → b = 13 → B.card ≤ 51 ∧ J.edgeFinset.card ≤ 205 ∧
      6*B.card ≤ 10*(B.filter fun x => q x = 8).card)

def H4 : Prop := ∀ (n : ℕ) (G J : SimpleGraph (Fin n)),
  let V := Fin n
  let b := Erdos151.H n - 1
  let T := G.cliqueFinset 3
  let E := fun t : Finset V => t.sym2.filter fun e => ¬e.IsDiag
  let A := T.biUnion E
  let f := fun (X : Finset (Sym2 V)) (t : Finset V) => ∃ e ∈ X, e ∈ E t
  let q := fun x => (univ.filter (J.Adj x)).card
  let B := univ.filter fun x => 0 < q x
  let p := fun x => (univ.filter (fun y => G.Adj x y ∧ ∃z,G.Adj x z ∧ G.Adj y z)).card
  let good := fun L : SimpleGraph V => ∃ F : SimpleGraph V,F ≤ L ∧ F.CliqueFree 3 ∧
    ∀t,G.IsBigMaximalClique t → L.IsClique ↑t → ∃x∈t,∃y∈t,F.Adj x y
  let m := J.edgeFinset.card
  let r := (J.cliqueFinset 3).card
  35 ≤ n → 11 ≤ b → Erdos151.H (n-1) = b →
  (∀v,(univ.filter (G.Adj v)).card ≤ b) →
  (∀L:SimpleGraph V,L.edgeFinset.card < G.edgeFinset.card →
    L.cliqueTransversalNumber < G.cliqueTransversalNumber) →
  (∀P⊆A,∀N⊆A,Disjoint P N → N.Nonempty → (∀t∈T,f P t ↔ f N t) → False) →
  (∀X⊆A,X.card ≤ (T.filter (f X)).card) → A.card < T.card →
  (∀X⊆A,∀t∈T,¬G.IsBigMaximalClique t → f X t → X.card < (T.filter (f X)).card) →
  J ≤ G → ¬good J → (∀L,L < J → good L) → m ≤ r →
  (∀x∈B,8 ≤ q x) → (∀x y,J.Adj x y → ∃z,J.Adj x z ∧ J.Adj y z) → B.Nonempty →
  (∀v,p v = 0 ∨ 5 ≤ p v) →
  (n=73 → b=13 → B.card ≤ 51 ∧ m ≤ 205 ∧ 6*B.card ≤ 10*(B.filter fun x => q x=8).card) →
  (∀(D:Finset V)(c:ℕ),B ⊆ D → c ≤ 8 → (∀x∈D,c ≤ p x) →
    (4*n+c*b+(84-8*c))*B.card+4*(∑ x∈B,(q x-8))+8*(B.filter fun x=>9≤q x).card+
      6*(∑ x∈B,(b-(univ.filter (G.Adj x)).card))+6*(r-m) ≤
      (2*b*b+4*b)*B.card+c*(∑ x∈B,(Dᶜ.filter (G.Adj x)).card)) →
  G.cliqueTransversalNumber ≤ n - Erdos151.H n

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro positive cut extract last n G hn hh jump deg crit active hits rigid hall extra strict
  let b := Erdos151.H n - 1
  have low : 11 ≤ b := by unfold b; omega
  have prev : Erdos151.H (n-1) = b := by unfold b; omega
  have degree (v) : (univ.filter (G.Adj v)).card ≤ b := by
    have := deg v
    unfold b
    omega
  let U := G.cliqueFinset 3
  let E := fun t : Finset (Fin n) => t.sym2.filter fun e => ¬ e.IsDiag
  let V := U.biUnion E
  let hit := fun (P : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) => ∃ e ∈ P, e ∈ E t
  have mem (e) : e ∈ V ↔ active e := by
    simp only [V,U,E,active,mem_biUnion,mem_filter]
  have same (X) (t) : hit X t ↔ hits X t := by
    simp only [hit,hits,E,mem_filter]
  have card : V.card < U.card := by
    rw [show V = univ.filter active from by ext e; simp only [mem,mem_filter,mem_univ,true_and]]
    exact extra
  have col : ∀ X ⊆ V, X.card ≤ (U.filter (hit X)).card := by
    intro X sub
    rw [show U.filter (hit X) = U.filter (hits X) from filter_congr (fun t _ => same X t)]
    exact hall X (fun e h => (mem e).mp (sub h))
  have deny : ∀ P ⊆ V, ∀ N ⊆ V, Disjoint P N → N.Nonempty →
      (∀ t ∈ U, hit P t ↔ hit N t) → False := by
    intro P hp N hn' dis ne bal
    exact rigid P N dis (fun e h => (mem e).mp (hp h)) (fun e h => (mem e).mp (hn' h))
      ne (fun t h => (same P t).symm.trans ((bal t h).trans (same N t)))
  have more : ∀ X ⊆ V, ∀ t ∈ U, ¬G.IsBigMaximalClique t → hit X t →
      X.card < (U.filter (hit X)).card := by
    intro X h t ht small inc
    rw [show U.filter (hit X) = U.filter (hits X) from filter_congr (fun s _ => same X s)]
    exact strict X (fun e he => (mem e).mp (h he)) t ht small ((same X t).mp inc)
  by_contra! bad
  have nh : ¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y := by
    rintro ⟨F,_,tf,h⟩
    exact bad.not_ge (OMA.R_Erdos151_erdos_151_R3.bound_of_hitting G F tf h)
  have cap (S : Finset (Fin n)) (free : ∀ t, G.IsBigMaximalClique t → ¬t ⊆ S) : S.card ≤ b := by
    have cover : G.IsCliqueTransversal Sᶜ := by
      intro t ht
      obtain ⟨x,hx,h⟩ := not_subset.mp (free _ ht)
      exact ⟨x,hx,mem_compl.mpr h⟩
    have h : G.cliqueTransversalNumber ≤ Sᶜ.card :=
      Nat.sInf_le (s := {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}) ⟨_,cover,rfl⟩
    rw [card_compl,Fintype.card_fin] at h
    unfold b
    omega
  have pos := positive n G crit
  obtain ⟨J,sub,fail,least,rank,big,act,ne,special⟩ := extract n b G cap pos nh
  have bound := cut n b G J cap sub rank big act
  exact bad.not_ge (last n G J hn low prev degree crit deny col card more
    sub fail least rank big act ne pos special bound)

end OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1
