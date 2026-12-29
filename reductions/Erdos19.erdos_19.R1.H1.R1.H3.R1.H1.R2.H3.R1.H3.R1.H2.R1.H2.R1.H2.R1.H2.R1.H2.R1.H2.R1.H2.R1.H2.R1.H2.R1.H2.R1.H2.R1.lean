import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` (`D_b = 5` Wave 12):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` on 6-Color Extended Precoloring outside `LU` (`U0 ⊆ L.erase b`, `#((U0 \ LU).image c) ≤ 4`)
+ Exact-`c` Peeling + Pair-or-Singleton Hall SDR + Bidirectional Full Non-Gallai-Tree ERT + Alon-Tarsi. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- H1: `D_b = 5` regime closed by 6-Color Extended `U0` + Hall SDR + Full ERT + Alon-Tarsi. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  20 ≤ n →
  (∃ b ∈ L, let mt x y := (x∩y).Nonempty; let fc {α} (T : Finset α) p := #(T.filter p); let dg (T : Finset _) x := fc (T.erase x) (mt x)
    let U := univ \ b; let LU := (L.erase b).filter fun e => 2≤#(e∩U)
    ∃ (g:Fin n) (c:_→Fin n) (U0 P Q A:Finset _), U0⊆L.erase b ∧ #((U0 \ LU).image c)≤6 ∧ (∀ a∈U0, mt a b → c a≠g) ∧ (∀ a∈U0, ∀ d∈U0, a≠d → mt a d → c a≠c d) ∧ let W:=L.erase b \ U0; P⊆W ∧ Q⊆P ∧ A⊆Q×ˢQ ∧ (∀ x∈Q, ∀ y∈Q, x≠y → mt x y → (x,y)∈A ∨ (y,x)∈A) ∧ (let F:=A.powerset.filter fun H=>∀ v∈Q, fc H (·.1=v)=fc H (·.2=v); fc F (Even #·)≠fc F (Odd #·)) ∧ (let C e:=(U0.filter (mt e)).image c ∪ if mt e b then {g} else ∅; let R:=P \ Q; let cn T:=∀ X⊆T, X≠∅→T \ X≠∅→∃ x∈X, ∃ y∈T \ X, mt x y; let ng K:=(∃ B⊆K, cn B ∧ ∃ u∈B, ∃ v∈B, ∃ w∈B, mt u v ∧ mt v w ∧ ¬mt u w ∧ cn ((B.erase u).erase w) ∧ cn (B.erase v)) ∨ (∃ B⊆K, 4≤#B ∧ Even #B ∧ cn B ∧ ∀ x∈B, dg B x=2); let sl T K:=∃ y∈K, dg K y+fc T (mt y)+#(C y)<n; let aO T:=∀ e∈Q, fc A (·.1=e)+fc T (mt e)+#(C e)<n; let eO T K:=∀ e∈K, dg K e+fc T (mt e)+#(C e)≤n; (∀ S⊆W \ P, S≠∅ → ∃ e∈S, dg (P∪S) e+#(C e)<n) ∧ (let cp K:=K⊆R ∧ K≠∅ ∧ cn K ∧ ∀ x∈K, ∀ y∈R \ K, ¬mt x y; (aO ∅ ∧ ∀ K, cp K → eO Q K ∧ (sl Q K ∨ ng K)) ∨ ((∀ K, cp K → (∃ F:Finset _, K⊆F.biUnion id ∧ (∀ I∈F, #I≤2 ∧ ∀ x∈I, ∀ y∈I, x≠y → ¬mt x y) ∧ ∀ S⊆F, #S≤#(S.biUnion fun I=>univ \ I.biUnion C)) ∨ (eO ∅ K ∧ (sl ∅ K ∨ ng K ∨ ∃ x∈K, ∃ y∈K, mt x y ∧ C y \ C x≠∅ ∧ cn (K.erase x)))) ∧ aO R)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: `D_b = 5` residual failing 6-Color Extended `U0` + Hall SDR + Full ERT + Alon-Tarsi. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
 let mt (x y : Finset (Fin n)) := (x∩y).Nonempty; let fc {α} (T : Finset α) p := #(T.filter p); let dg (T : Finset _) x := fc (T.erase x) (mt x)
 20≤n → (∀ a∈L, 2≤#a) → (∀ a∈L, ∀ b∈L, a≠b → #(a∩b)≤1) → (∀ i j : Fin n, i≠j → ∃ e∈L, i∈e ∧ j∈e) →
 (∃ S⊆L, n+1≤#S ∧ (∀ a∈L, 3≤#a → a∈S) ∧ ∀ a∈S, n≤dg S a) → (¬∃ b∈L, n≤#b+6) →
 (∃ b∈L, let U:=univ \ b; let LU:=(L.erase b).filter fun e => 2≤#(e∩U); let d v:=fc LU (v∈·)
 let D0:=U.filter fun y => fc LU (fun e => y∈e ∧ mt e b)=0
 n≤2*#b ∧ 10≤#U ∧ #D0+10≤#U ∧ (∀ x∈b, d x≤5) ∧ (∃ x∈b, d x=5) ∧ #b+1 < (3*#U+9)/2 ∧
 (∀ a∈LU, #(a∩U)+3≤#U) ∧ #b+1≤#LU ∧ ¬(∃ (g:Fin n) (c:_→Fin n) (U0 P Q A:Finset _), U0⊆L.erase b ∧ #((U0 \ LU).image c)≤6 ∧ (∀ a∈U0, mt a b → c a≠g) ∧ (∀ a∈U0, ∀ d∈U0, a≠d → mt a d → c a≠c d) ∧ let W:=L.erase b \ U0; P⊆W ∧ Q⊆P ∧ A⊆Q×ˢQ ∧ (∀ x∈Q, ∀ y∈Q, x≠y → mt x y → (x,y)∈A ∨ (y,x)∈A) ∧ (let F:=A.powerset.filter fun H=>∀ v∈Q, fc H (·.1=v)=fc H (·.2=v); fc F (Even #·)≠fc F (Odd #·)) ∧ (let C e:=(U0.filter (mt e)).image c ∪ if mt e b then {g} else ∅; let R:=P \ Q; let cn T:=∀ X⊆T, X≠∅→T \ X≠∅→∃ x∈X, ∃ y∈T \ X, mt x y; let ng K:=(∃ B⊆K, cn B ∧ ∃ u∈B, ∃ v∈B, ∃ w∈B, mt u v ∧ mt v w ∧ ¬mt u w ∧ cn ((B.erase u).erase w) ∧ cn (B.erase v)) ∨ (∃ B⊆K, 4≤#B ∧ Even #B ∧ cn B ∧ ∀ x∈B, dg B x=2); let sl T K:=∃ y∈K, dg K y+fc T (mt y)+#(C y)<n; let aO T:=∀ e∈Q, fc A (·.1=e)+fc T (mt e)+#(C e)<n; let eO T K:=∀ e∈K, dg K e+fc T (mt e)+#(C e)≤n; (∀ S⊆W \ P, S≠∅ → ∃ e∈S, dg (P∪S) e+#(C e)<n) ∧ (let cp K:=K⊆R ∧ K≠∅ ∧ cn K ∧ ∀ x∈K, ∀ y∈R \ K, ¬mt x y; (aO ∅ ∧ ∀ K, cp K → eO Q K ∧ (sl Q K ∨ ng K)) ∨ ((∀ K, cp K → (∃ F:Finset _, K⊆F.biUnion id ∧ (∀ I∈F, #I≤2 ∧ ∀ x∈I, ∀ y∈I, x≠y → ¬mt x y) ∧ ∀ S⊆F, #S≤#(S.biUnion fun I=>univ \ I.biUnion C)) ∨ (eO ∅ K ∧ (sl ∅ K ∨ ng K ∨ ∃ x∈K, ∃ y∈K, mt x y ∧ C y \ C x≠∅ ∧ cn (K.erase x)))) ∧ aO R))))) →
 ∃ c : L → Fin n, ∀ A B : L, A≠B → mt A.1 B.1 → c A≠c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L
  dsimp only
  intro hn hsize hlin hcov hcore hnobig hbex
  rcases hbex with ⟨b, hbL, hn2b, hu, hD0, hdle, hdeq, hbbig, hspan, hLUge, _⟩
  let mt (x y : Finset (Fin n)) := (x ∩ y).Nonempty
  let fc {α} (T : Finset α) p := #(T.filter p)
  let dg (T : Finset _) x := fc (T.erase x) (mt x)
  let U := univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ #(e ∩ U)
  by_cases hcond : ∃ (g:Fin n) (c:_→Fin n) (U0 P Q A:Finset _), U0⊆L.erase b ∧ #((U0 \ LU).image c)≤6 ∧ (∀ a∈U0, mt a b → c a≠g) ∧ (∀ a∈U0, ∀ d∈U0, a≠d → mt a d → c a≠c d) ∧ let W:=L.erase b \ U0; P⊆W ∧ Q⊆P ∧ A⊆Q×ˢQ ∧ (∀ x∈Q, ∀ y∈Q, x≠y → mt x y → (x,y)∈A ∨ (y,x)∈A) ∧ (let F:=A.powerset.filter fun H=>∀ v∈Q, fc H (·.1=v)=fc H (·.2=v); fc F (Even #·)≠fc F (Odd #·)) ∧ (let C e:=(U0.filter (mt e)).image c ∪ if mt e b then {g} else ∅; let R:=P \ Q; let cn T:=∀ X⊆T, X≠∅→T \ X≠∅→∃ x∈X, ∃ y∈T \ X, mt x y; let ng K:=(∃ B⊆K, cn B ∧ ∃ u∈B, ∃ v∈B, ∃ w∈B, mt u v ∧ mt v w ∧ ¬mt u w ∧ cn ((B.erase u).erase w) ∧ cn (B.erase v)) ∨ (∃ B⊆K, 4≤#B ∧ Even #B ∧ cn B ∧ ∀ x∈B, dg B x=2); let sl T K:=∃ y∈K, dg K y+fc T (mt y)+#(C y)<n; let aO T:=∀ e∈Q, fc A (·.1=e)+fc T (mt e)+#(C e)<n; let eO T K:=∀ e∈K, dg K e+fc T (mt e)+#(C e)≤n; (∀ S⊆W \ P, S≠∅ → ∃ e∈S, dg (P∪S) e+#(C e)<n) ∧ (let cp K:=K⊆R ∧ K≠∅ ∧ cn K ∧ ∀ x∈K, ∀ y∈R \ K, ¬mt x y; (aO ∅ ∧ ∀ K, cp K → eO Q K ∧ (sl Q K ∨ ng K)) ∨ ((∀ K, cp K → (∃ F:Finset _, K⊆F.biUnion id ∧ (∀ I∈F, #I≤2 ∧ ∀ x∈I, ∀ y∈I, x≠y → ¬mt x y) ∧ ∀ S⊆F, #S≤#(S.biUnion fun I=>univ \ I.biUnion C)) ∨ (eO ∅ K ∧ (sl ∅ K ∨ ng K ∨ ∃ x∈K, ∃ y∈K, mt x y ∧ C y \ C x≠∅ ∧ cn (K.erase x)))) ∧ aO R)))
  · exact h1 n L hn ⟨b, hbL, hcond⟩
  · exact h2 n L hn hsize hlin hcov (by try dsimp only at hcore ⊢; convert hcore) hnobig
      ⟨b, hbL, hn2b, hu, by try dsimp only at hD0 ⊢; convert hD0,
        by try dsimp only at hdle ⊢; convert hdle, by try dsimp only at hdeq ⊢; convert hdeq, hbbig, hspan, hLUge, hcond⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
