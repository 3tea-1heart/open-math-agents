import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H3_R1_H3_R1

-- Reduction Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1 of step Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H3.R1.H3.R1.H3
-- Credit: @ThatServerGuy

/-!
Strengthen the order bound, force missed cliques on induced diamonds, and isolate the remaining higher jumps.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ (n b : ℕ) (G : SimpleGraph (Fin n)), 13 ≤ b → 2 ≤ n →
  (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ S : Finset (Fin n), (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) → S.card ≤ b) →
  (∀ C : Finset (Fin n), 2 * C.card ≤ n →
      (∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
      let out := fun S : Finset (Fin n) => S ⊆ Cᶜ ∧
        ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
          ∃ z ∉ C, ∀ x ∈ t, G.Adj z x
      ∀ R : SimpleGraph (Fin n), R.CliqueFree 3 →
        (∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y) →
        ∃ S A : Finset (Fin n), out S ∧
          A ⊆ C ∧ A.Nonempty ∧ R.IsIndepSet (A : Set (Fin n)) ∧
          (∀ v ∈ A, ∀ x ∈ S, ¬ R.Adj v x) ∧
          n < S.card + A.card + G.cliqueTransversalNumber) →
  (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  4*n + 85 + (if b=13 then 9 else min 13 (b-7)) < 2*b*b + 4*b

def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  let V := Fin n
  let E := G.Adj
  (¬ ∃ F : SimpleGraph V, F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  (∀ R:SimpleGraph V,R.CliqueFree 3→
    ∃t,G.IsBigMaximalClique t∧R.IsIndepSet (t:Set V)∧
    ∀x∈t,∀y∈t,x≠y→∃a b,a≠b∧E x a∧E y a∧E x b∧E y b∧¬E a b)

def H3 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  let V := Fin n
  let E := G.Adj
  let D := Finset V
  (¬ ∃ F : SimpleGraph V, F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  (∃U:D,U.Nonempty∧ ∀v∈U,
  let N := U.filter (E v)
  8≤N.card∧6≤(univ.filter fun t:D=>G.IsBigMaximalClique t∧3≤t.card∧v∈t).card∧
  2≤∑ x∈N,((N.filter (E x)).card - 2))

def H4 : Prop := ∀(m:ℕ) (G:SimpleGraph (Fin (m+1))),
  let V := Fin (m+1)
  let h := Erdos151.H (m+1)
  let τ := G.cliqueTransversalNumber
  let E := G.Adj
  let D := Finset V
  (∀u v,u≠v→ ¬ E u v→ ∃w,E u w∧ E v w)→
  (∀(u v:V) (C:D),
  (∀x y,E u x→ ¬ E v x→ E v y→ ¬ E u y→
    E x y→ x∈C ∨ y∈C)→
  (univ.filter (fun x => (E u x ∨ E v x)∧ x∉C)).card< h)→
  67≤ m+1→ 14≤ h→ 4*(m+1)+87+(if h=14 then 9 else min 13 (h-8))<2*h*h→
  Erdos151.H m< h→
  (∀v,(univ.filter (E v)).card< h)→
  (∀R:SimpleGraph V,R.CliqueFree 3→
    ∃t,G.IsBigMaximalClique t∧R.IsIndepSet (t:Set V)∧
    ∀x∈t,∀y∈t,x≠y→∃a b,a≠b∧E x a∧E y a∧E x b∧E y b∧¬E a b)→
  (∃U:D,U.Nonempty∧ ∀v∈U,
  let N := U.filter (E v)
  8≤N.card∧6≤(univ.filter fun t:D=>G.IsBigMaximalClique t∧3≤t.card∧v∈t).card∧
  2≤∑ x∈N,((N.filter (E x)).card - 2))→
  (∀S:D,
  (∀C,G.IsBigMaximalClique C→ ¬ C⊆S)→
  (∀T,(∀C,G.IsBigMaximalClique C→ ¬ C⊆T)→ T.card≤S.card)→
  6*(m+1 - S.card)+(∑ a∈S,(S.filter (E a)).card) ≤
    2*((h - 1)*S.card)+4*(Sᶜ.filter fun x =>
    ∃C,G.IsBigMaximalClique C∧ C.card=2∧ x∈C∧ C.erase x⊆S).card)→
  (∀C:D,2*C.card≤ m+1→
  (∃v∈C,∃x y,E v x∧ E v y∧ E x y)→
  let out := fun S:D => S⊆Cᶜ∧ ∀t⊆S,G.IsClique (t:Set V)→ 2≤t.card→
    ∃z∉C,∀x∈t,E z x
  (∀R:SimpleGraph V,R.CliqueFree 3→
    (∀v∈C,∀x∉C,∀y∉C,R.Adj v x→ R.Adj v y→ ¬ E x y)→
    ∃S A:D,out S∧
    A⊆C∧ A.Nonempty∧ R.IsIndepSet (A:Set V)∧
    (∀v∈A,∀x∈S,¬ R.Adj v x)∧
    m+1<S.card+A.card+τ)∧
  (∀T:SimpleGraph V,T.CliqueFree 3→
    ∀k:ℕ,(∀A⊆C,T.IsIndepSet (A:Set V)→ A.card≤k)→
    (∀S:D,out S→ S.card+k+τ≤(m+1)+1)→
    ∀I J:D,G.IsIndepSet (I:Set V)→
    G.IsIndepSet (J:Set V)→ Disjoint I J→
    ∃S:D,out S∧ (Disjoint S I ∨ Disjoint S J)∧
      m+1<S.card+k+τ))→
  (∀C:D,
  (∀a∉C,∀b∉C,∀c∉C,E a b→ E a c→ E b c→ False)→
  (∀x∈C,∃a∈C.erase x,∃b∈C.erase x,∃c∈C.erase x,
     E a b∧ E a c∧ E b c)∧
  ∃B⊆C,(∀a∈B,3≤(B.filter (E a)).card)∧
    ∃x∈B,4≤(B.filter (E x)).card∧
    (7≤B.card ∨ ∃a∈B,∃b∈B,∃c∈B,
      E x a∧ E x b∧ E x c∧ E a b∧ E a c∧ E b c))→
  τ≤(m+1) - h


theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro first second six final m G _V _h _tau _E dia pair n67 hi _weak jump deg nohit _core wt exchange cover
  by_contra! bad
  have cap (S : Finset (Fin (m+1))) (free : ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) :
      S.card ≤ Erdos151.H (m+1)-1 := by
    have hit : G.IsCliqueTransversal Sᶜ := by
      intro t ht
      obtain ⟨x,hx,h⟩ := not_subset.mp (free _ ht)
      exact ⟨x,hx,mem_compl.mpr h⟩
    have h : G.cliqueTransversalNumber ≤ Sᶜ.card :=
      Nat.sInf_le (s := {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}) ⟨_,hit,rfl⟩
    rw [card_compl,Fintype.card_fin] at h
    omega
  change 14 ≤ Erdos151.H (m+1) at hi
  have nh : ¬ ∃ F : SimpleGraph (Fin (m+1)), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y := by
    rintro ⟨F,_,tf,h⟩
    exact nohit ⟨F,tf,h⟩
  have bd := first (m+1) (Erdos151.H (m+1)-1) G (by omega) (by omega) dia cap
    (fun C sz touch => (exchange C sz touch).1) nh
  have strict : 4*(m+1)+87+(if Erdos151.H (m+1)=14 then 9 else min 13 (Erdos151.H (m+1)-8)) <
      2*Erdos151.H (m+1)*Erdos151.H (m+1) := by
    obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Erdos151.H (m+1) by omega)
    rw [ea, Nat.add_sub_cancel_left] at bd
    rw [ea,show 1+a-8=a-7 by omega]
    split
    · rw [if_pos (show a=13 by omega)] at bd
      nlinarith only [bd]
    rw [if_neg (show a≠13 by omega)] at bd
    nlinarith only [bd]
  exact bad.not_ge (final m G dia pair n67 hi strict jump deg (second (m+1) G nohit)
    (six (m+1) G nohit) wt exchange cover)

end OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
