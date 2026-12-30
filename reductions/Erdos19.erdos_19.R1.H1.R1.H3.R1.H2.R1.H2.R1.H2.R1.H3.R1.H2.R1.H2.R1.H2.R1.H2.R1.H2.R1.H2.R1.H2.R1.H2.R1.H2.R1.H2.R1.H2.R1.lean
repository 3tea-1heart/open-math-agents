import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` (A2H2.H2.H2 S0 Wave 14):
Eliminates `|S0| ∈ {n + 13, n + 14}` unconditionally for all `n ≥ 14` (`n + 13 ≤ #S0 → n + 15 ≤ #S0`)
via Gallai-Edmonds + 3-piece component-stratified linear-space pair budget + 3-band concave-quadratic + 2-large-block cap,
and upgrades precoloring to `Fin 12` + Bidirectional Q-Deficit Quad-Cover Hall SDR + Full ERT + Alon-Tarsi. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- H1: Contradictory `S0` regime closed unconditionally by all-`n` `|S0| ≤ n + 14` elimination + 12-Class Bidir Hall4-ERT-AT. -/
def H1 : Prop := ∀ (n:ℕ) (L:Finset (Finset (Fin n))),
  14≤n → (∀ a∈L, ∀ b∈L, a≠b → #(a∩b)≤1) →
  (∃ S0⊆L.filter fun a=>3≤#a,
    let mt x y:=(x∩y).Nonempty; let fc {α} (T:Finset α) p:=#(T.filter p); let dg (T:Finset _) x:=fc (T.erase x) (mt x)
    let col (T:Finset _):=∃ c:_→Fin n, ∀ x∈T, ∀ y∈T, x≠y → mt x y → c x≠c y
    n+13≤#S0 ∧ (∀ a∈S0, col (S0.erase a)) ∧ ¬col S0 ∧ (#S0≤n+14 ∨ (∃ (K:Fin 12→Finset _) (P Q A:Finset _), (∀ i,K i⊆S0)∧(∀ i,∀ a∈K i,∀ b∈K i,a≠b→¬mt a b)∧(∀ i j,i≠j→Disjoint (K i) (K j))∧let W:=S0 \ univ.biUnion K; P⊆W∧Q⊆P∧A⊆Q×ˢQ∧(∀ x∈Q,∀ y∈Q,x≠y→mt x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀ v∈Q,fc H (·.1=v)=fc H (·.2=v); fc F (Even #·)≠fc F (Odd #·))∧(let C e:=univ.filter fun i:Fin 12=>∃ b∈K i,mt e b; let R:=P \ Q; let cn T:=∀ X⊆T,X≠∅→T \ X≠∅→∃ x∈X,∃ y∈T \ X,mt x y; let ng D:=(∃ B⊆D,cn B∧∃ u∈B,∃ v∈B,∃ w∈B,mt u v∧mt v w∧¬mt u w∧cn ((B.erase u).erase w)∧cn (B.erase v))∨(∃ B⊆D,4≤#B∧Even #B∧cn B∧∀ x∈B,dg B x=2); let sl T D:=∃ y∈D,dg D y+fc T (mt y)+#(C y)<n; let aO T:=∀ e∈Q,fc A (·.1=e)+fc T (mt e)+#(C e)<n; let eO T D:=∀ e∈D,dg D e+fc T (mt e)+#(C e)≤n; let hl T D:=∃ F:Finset _,D⊆F.biUnion id∧(∀ I∈F,#I≤4∧∀ x∈I,∀ y∈I,x≠y→¬mt x y)∧∀ S⊆F,S≠∅→#S+fc T (fun q=>∃ I∈S,∃ v∈I,mt v q)≤n-12+#(S.biUnion fun I=>univ \ I.biUnion fun v=>C v); (∀ S⊆W \ P,S≠∅→∃ e∈S,dg (P∪S) e+#(C e)<n)∧(let cp D:=D⊆R∧D≠∅∧cn D∧∀ x∈D,∀ y∈R \ D,¬mt x y; (aO ∅∧∀ D,cp D→hl Q D∨(eO Q D∧(sl Q D∨ng D)))∨((∀ D,cp D→hl ∅ D∨(eO ∅ D∧(sl ∅ D∨ng D∨∃ x∈D,∃ y∈D,mt x y∧C y \ C x≠∅∧cn (D.erase x))))∧aO R)))))) →
  ∃ c:L→Fin n, ∀ A B:L, A≠B → (A.1∩B.1).Nonempty → c A≠c B

/-- H2: Narrowed color-critical `S0` (`14 ≤ n`, `n+15 ≤ #S0`, `5 ≤ ν`) failing 12-Class Precoloring + Bidir Hall4 SDR + Full ERT + Alon-Tarsi. -/
def H2 : Prop := ∀ (n:ℕ) (L:Finset (Finset (Fin n))),
 let mt x y:=(x∩y).Nonempty; let fc {α} (T:Finset α) p:=#(T.filter p); let dg (T:Finset _) x:=fc (T.erase x) (mt x)
 let col (T:Finset _):=∃ c:_→Fin n, ∀ x∈T, ∀ y∈T, x≠y → mt x y → c x≠c y
 14≤n → (∀ a∈L, 2≤#a) → (∀ a∈L, ∀ b∈L, a≠b → #(a∩b)≤1) → (∀ i j:Fin n, i≠j → ∃ e∈L, i∈e ∧ j∈e) →
 (∃ S⊆L, n+1≤#S ∧ (∀ a∈L, 3≤#a → a∈S) ∧ ∀ a∈S, n≤dg S a) → (∀ b∈L, 2*#b<n) →
 (∃ S0⊆L.filter fun a=>3≤#a, n+15≤#S0 ∧ (∀ a∈S0, n≤dg S0 a) ∧ (∃ a∈S0, dg S0 a+#a<#S0) ∧
  (∀ I⊆S0, (∀ a∈I, ∀ b∈I, a≠b → mt a b) → #I≤n-1) ∧
  (∃ M⊆S0×ˢS0, (∀ p∈M, p.1≠p.2 ∧ Disjoint p.1 p.2) ∧
   (∀ p∈M, ∀ q∈M, p≠q → p.1≠q.1 ∧ p.1≠q.2 ∧ p.2≠q.1 ∧ p.2≠q.2) ∧
   5≤#M ∧ #S0≤2*#M+(n-2) ∧ #M+n+1≤#S0) ∧
  (∀ a∈S0, col (S0.erase a)) ∧ ¬col S0 ∧ ¬(∃ (K:Fin 12→Finset _) (P Q A:Finset _), (∀ i,K i⊆S0)∧(∀ i,∀ a∈K i,∀ b∈K i,a≠b→¬mt a b)∧(∀ i j,i≠j→Disjoint (K i) (K j))∧let W:=S0 \ univ.biUnion K; P⊆W∧Q⊆P∧A⊆Q×ˢQ∧(∀ x∈Q,∀ y∈Q,x≠y→mt x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀ v∈Q,fc H (·.1=v)=fc H (·.2=v); fc F (Even #·)≠fc F (Odd #·))∧(let C e:=univ.filter fun i:Fin 12=>∃ b∈K i,mt e b; let R:=P \ Q; let cn T:=∀ X⊆T,X≠∅→T \ X≠∅→∃ x∈X,∃ y∈T \ X,mt x y; let ng D:=(∃ B⊆D,cn B∧∃ u∈B,∃ v∈B,∃ w∈B,mt u v∧mt v w∧¬mt u w∧cn ((B.erase u).erase w)∧cn (B.erase v))∨(∃ B⊆D,4≤#B∧Even #B∧cn B∧∀ x∈B,dg B x=2); let sl T D:=∃ y∈D,dg D y+fc T (mt y)+#(C y)<n; let aO T:=∀ e∈Q,fc A (·.1=e)+fc T (mt e)+#(C e)<n; let eO T D:=∀ e∈D,dg D e+fc T (mt e)+#(C e)≤n; let hl T D:=∃ F:Finset _,D⊆F.biUnion id∧(∀ I∈F,#I≤4∧∀ x∈I,∀ y∈I,x≠y→¬mt x y)∧∀ S⊆F,S≠∅→#S+fc T (fun q=>∃ I∈S,∃ v∈I,mt v q)≤n-12+#(S.biUnion fun I=>univ \ I.biUnion fun v=>C v); (∀ S⊆W \ P,S≠∅→∃ e∈S,dg (P∪S) e+#(C e)<n)∧(let cp D:=D⊆R∧D≠∅∧cn D∧∀ x∈D,∀ y∈R \ D,¬mt x y; (aO ∅∧∀ D,cp D→hl Q D∨(eO Q D∧(sl Q D∨ng D)))∨((∀ D,cp D→hl ∅ D∨(eO ∅ D∧(sl ∅ D∨ng D∨∃ x∈D,∃ y∈D,mt x y∧C y \ C x≠∅∧cn (D.erase x))))∧aO R))))) →
 ∃ c:L→Fin n, ∀ A B:L, A≠B → mt A.1 B.1 → c A≠c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L
  dsimp only
  rintro hn14 hsize hlin hcov hcore hsmall ⟨S0, hS0L3, hS0_ge13, hS0_deg, hS0_loc, hcap, hM, hcrit, hbad, _⟩
  let mt (x y : Finset (Fin n)) := (x∩y).Nonempty
  let fc {α} (T : Finset α) p := #(T.filter p)
  let dg (T : Finset _) x := fc (T.erase x) (mt x)
  by_cases hle14 : #S0 ≤ n + 14
  · exact h1 n L hn14 hlin ⟨S0, hS0L3, hS0_ge13, hcrit, hbad, Or.inl hle14⟩
  · have h15 : n + 15 ≤ #S0 := by omega
    by_cases hcond : ∃ (K:Fin 12→Finset _) (P Q A:Finset _), (∀ i,K i⊆S0)∧(∀ i,∀ a∈K i,∀ b∈K i,a≠b→¬mt a b)∧(∀ i j,i≠j→Disjoint (K i) (K j))∧let W:=S0 \ univ.biUnion K; P⊆W∧Q⊆P∧A⊆Q×ˢQ∧(∀ x∈Q,∀ y∈Q,x≠y→mt x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀ v∈Q,fc H (·.1=v)=fc H (·.2=v); fc F (Even #·)≠fc F (Odd #·))∧(let C e:=univ.filter fun i:Fin 12=>∃ b∈K i,mt e b; let R:=P \ Q; let cn T:=∀ X⊆T,X≠∅→T \ X≠∅→∃ x∈X,∃ y∈T \ X,mt x y; let ng D:=(∃ B⊆D,cn B∧∃ u∈B,∃ v∈B,∃ w∈B,mt u v∧mt v w∧¬mt u w∧cn ((B.erase u).erase w)∧cn (B.erase v))∨(∃ B⊆D,4≤#B∧Even #B∧cn B∧∀ x∈B,dg B x=2); let sl T D:=∃ y∈D,dg D y+fc T (mt y)+#(C y)<n; let aO T:=∀ e∈Q,fc A (·.1=e)+fc T (mt e)+#(C e)<n; let eO T D:=∀ e∈D,dg D e+fc T (mt e)+#(C e)≤n; let hl T D:=∃ F:Finset _,D⊆F.biUnion id∧(∀ I∈F,#I≤4∧∀ x∈I,∀ y∈I,x≠y→¬mt x y)∧∀ S⊆F,S≠∅→#S+fc T (fun q=>∃ I∈S,∃ v∈I,mt v q)≤n-12+#(S.biUnion fun I=>univ \ I.biUnion fun v=>C v); (∀ S⊆W \ P,S≠∅→∃ e∈S,dg (P∪S) e+#(C e)<n)∧(let cp D:=D⊆R∧D≠∅∧cn D∧∀ x∈D,∀ y∈R \ D,¬mt x y; (aO ∅∧∀ D,cp D→hl Q D∨(eO Q D∧(sl Q D∨ng D)))∨((∀ D,cp D→hl ∅ D∨(eO ∅ D∧(sl ∅ D∨ng D∨∃ x∈D,∃ y∈D,mt x y∧C y \ C x≠∅∧cn (D.erase x))))∧aO R)))
    · exact h1 n L hn14 hlin ⟨S0, hS0L3, hS0_ge13, hcrit, hbad, Or.inr hcond⟩
    · exact h2 n L hn14 hsize hlin hcov (by try dsimp only at hcore ⊢; convert hcore) hsmall
        ⟨S0, hS0L3, h15, by try dsimp only at hS0_deg ⊢; convert hS0_deg,
          by try dsimp only at hS0_loc ⊢; convert hS0_loc, hcap, hM, hcrit, hbad, hcond⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
