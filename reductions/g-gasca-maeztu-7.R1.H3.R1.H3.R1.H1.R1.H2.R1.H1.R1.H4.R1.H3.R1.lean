import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
# Rigid parallel grids from eleven additive incidences

After row and column translations and common scaling there are
eleven unknown coordinates. Rigidity gives eleven defining equations, listed in lexicographic order.
Reorder rows and columns together so that row labels increase. The
remaining test uses all matchings, without choosing six of them.
Original degree-seven statement adapted by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
open Finset Matrix
open scoped Classical

/-- Generation from a nonsingular subsystem on matching cells. -/
def H1 : Prop :=
 let R:=Fin 7
 let Pm:=Equiv.Perm R
 let J:=Fin 5 ⊕ Fin 6
 let T:=R×R×R
 let u:R→J→ℚ:=Fin.cons 0 (Fin.cons 0 fun i=> Pi.single (.inl i) 1)
 let v:R→J→ℚ:=Fin.cons 0 fun i=> Pi.single (.inr i) 1
 let d:=fun i:R=>if i=1 then (1:ℚ) else 0
 let A:=fun f:J→T=>Matrix.of fun j=>u (f j).1+v (f j).2.1-u (f j).2.2-v (f j).2.2
 let z:=fun f:J→T=>(A f)⁻¹ *ᵥ (fun j=>d (f j).2.2-d (f j).1)
 let L:=fun f:J→T=>fun i=>u i ⬝ᵥ z f + d i
 let K:=fun f:J→T=>fun i=>v i ⬝ᵥ z f
 ∀ (x y:R→ℚ) (P S: Fin 6→Pm),Function.Injective x→Function.Injective y→
 (∀ a b:R→Fin (2*5^6+1),
   let l:=fun i=>((a i).val:ℚ)
   let k:=fun i=>((b i).val:ℚ)
   ((∀ h i,l i+k (P h i)=l (S h i)+k (S h i))∧
    (∀ i j,x i+y i=x j+y j→l i+k i=l j+k j))→
   a 0=a 1→∀ i,a i=a 0∧b i=b 0)→
 (∀ h i,x i+y (P h i)=x (S h i)+y (S h i))→
 ∃ (f:J→T) (q:Pm) (t:ℚ),
 let X:=L f
 let Y:=K f
 t≠0 ∧ (∀ i,X i=(x (q i)-x (q 0))/t ∧ Y i=(y (q i)-y (q 0))/t)∧
 (A f).det≠0 ∧ (StrictMono fun i:Fin 11 =>
 let t:=f (finSumFinEquiv.symm i)
 t.1.val*49+t.2.1.val*7+t.2.2.val) ∧
 let E:=fun p σ:Pm=>∀ i,X i+Y (p i)=X (σ i)+Y (σ i)
 StrictMono X ∧ Function.Injective Y ∧
 (∀ j,∃ p σ:Pm,E p σ ∧ p (f j).1=(f j).2.1 ∧ σ (f j).1=(f j).2.2)

/-- Three repeated levels and a one-pass common-neighbor test. -/
def H2 : Prop :=
 let R:=Fin 7
 let Pm:=Equiv.Perm R
 let H:=Fin 6
 ∀ (x y:R→ℚ) (P S:H→Pm) (a b:R×R) (c:H→ℚ) (q:Pm) (t:ℚ) (X Y:R→ℚ),
 let w:=fun i j=>(y b.2-y a.2)*x i+(x a.1-x b.1)*y j
 a.1≠b.1→a.2≠b.2→x a.1+y a.2≠x b.1+y b.2→
 (∃ h,P h a.1=a.2)→(∃ h,P h b.1=b.2)→
 P 0=Equiv.refl _→6≤ (univ.image fun i=>x i+y i).card→
 (∀ h i,x i+y (P h i)=x (S h i)+y (S h i))→
 (∀ h j,(∃ i,w i (P h i)=c j)↔j≠h)→(∀ i,∃h,P h i≠i)→
 Function.Injective c→
 (3≤ (univ.filter fun j=>∃(u v:H)(i k:R),i≠k∧w i (P u i)=c j∧w k (P v k)=c j).card)→
 t≠0→(∀ i,X i=(x (q i)-x (q 0))/t ∧ Y i=(y (q i)-y (q 0))/t)→
 let F:=univ.filter fun p:Pm=>∃ σ:Pm,∀ i,X i+Y (p i)=X (σ i)+Y (σ i)
 let C:=F.biUnion fun p=>univ.image fun i=>(i,p i)
 6≤ F.card∧14≤ C.card∧6≤ (univ.image fun i=>X i+Y i).card∧
 (∀ i j,∃ p∈F,p i≠j)∧
 ∃ u∈C,∃ v∈C,u.1≠v.1∧u.2≠v.2∧X u.1+Y u.2≠X v.1+Y v.2∧
 let w:=fun p:R×R=>(Y v.2-Y u.2)*X p.1+(X u.1-X v.1)*Y p.2
 let D:=fun p:Pm=>univ.image fun i=>w (i,p i)
 let B:=(F ×ˢ F.biUnion D).filter fun e=>e.2∉D e.1∧5≤ (F.filter fun p=>e.2∈D p).card
 let M:=fun (n:ℕ) (E:Finset (Pm×ℚ))=> n≤ (E.image Prod.fst).card∧n≤ (E.image Prod.snd).card
 let N:=fun (E:Finset (Pm×ℚ)) (e:Pm×ℚ)=>E.filter fun b=>b.2∈D e.1∧e.2∈D b.1
 3≤ (((C ×ˢ C).filter fun a=>a.1.1≠a.2.1∧w a.1=w a.2).image fun a=>w a.1).card ∧
 M 6 (B.filter fun e=>M 5 ((N B e).filter fun b=>M 4 (N (N B e) b)))

/-- Exclude the finitely many generated grids passing both tests. -/
def H3 : Prop :=
 let R:=Fin 7
 let Pm:=Equiv.Perm R
 let J:=Fin 5 ⊕ Fin 6
 let T:=R×R×R
 let u:R→J→ℚ:=Fin.cons 0 (Fin.cons 0 fun i=> Pi.single (.inl i) 1)
 let v:R→J→ℚ:=Fin.cons 0 fun i=> Pi.single (.inr i) 1
 let d:=fun i:R=>if i=1 then (1:ℚ) else 0
 let A:=fun f:J→T=>Matrix.of fun j=>u (f j).1+v (f j).2.1-u (f j).2.2-v (f j).2.2
 let z:=fun f:J→T=>(A f)⁻¹ *ᵥ (fun j=>d (f j).2.2-d (f j).1)
 let L:=fun f:J→T=>fun i=>u i ⬝ᵥ z f + d i
 let K:=fun f:J→T=>fun i=>v i ⬝ᵥ z f
 ¬∃ f:J→T,(A f).det≠0 ∧ (StrictMono fun i:Fin 11 =>
 let t:=f (finSumFinEquiv.symm i)
 t.1.val*49+t.2.1.val*7+t.2.2.val) ∧
 let X:=L f
 let Y:=K f
 let E:=fun p σ:Pm=>∀ i,X i+Y (p i)=X (σ i)+Y (σ i)
 StrictMono X ∧ Function.Injective Y ∧
 (∀ j,∃ p σ:Pm,E p σ ∧ p (f j).1=(f j).2.1 ∧ σ (f j).1=(f j).2.2) ∧
 let F:=univ.filter fun p:Pm=>∃ σ:Pm,∀ i,X i+Y (p i)=X (σ i)+Y (σ i)
 let C:=F.biUnion fun p=>univ.image fun i=>(i,p i)
 6≤ F.card∧14≤ C.card∧6≤ (univ.image fun i=>X i+Y i).card∧
 (∀ i j,∃ p∈F,p i≠j)∧
 ∃ u∈C,∃ v∈C,u.1≠v.1∧u.2≠v.2∧X u.1+Y u.2≠X v.1+Y v.2∧
 let w:=fun p:R×R=>(Y v.2-Y u.2)*X p.1+(X u.1-X v.1)*Y p.2
 let D:=fun p:Pm=>univ.image fun i=>w (i,p i)
 let B:=(F ×ˢ F.biUnion D).filter fun e=>e.2∉D e.1∧5≤ (F.filter fun p=>e.2∈D p).card
 let M:=fun (n:ℕ) (E:Finset (Pm×ℚ))=> n≤ (E.image Prod.fst).card∧n≤ (E.image Prod.snd).card
 let N:=fun (E:Finset (Pm×ℚ)) (e:Pm×ℚ)=>E.filter fun b=>b.2∈D e.1∧e.2∈D b.1
 3≤ (((C ×ˢ C).filter fun a=>a.1.1≠a.2.1∧w a.1=w a.2).image fun a=>w a.1).card ∧
 M 6 (B.filter fun e=>M 5 ((N B e).filter fun b=>M 4 (N (N B e) b)))

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  rintro generate keep exclude ⟨a,b,pc,P,S,g,d,i,k,rigid,xi,yi,ci,ik,col,sym,p0,_,syms,add,targets,changed,rep⟩
  let x := fun i => ((a i).val : ℚ)
  let y := fun i => ((b i).val : ℚ)
  let c := fun j => (y (P d k)-y (P g i))*x (pc j).1+(x i-x k)*y (pc j).2
  obtain ⟨f,q,t,unit,lab,det,inc,mono,inj,poss⟩ := generate x y P S xi yi rigid add
  unfold H3 at exclude
  apply exclude
  refine ⟨f,det,inc,mono,inj,poss,?_⟩
  exact keep x y P S (i,P g i) (k,P d k) c q t _ _ ik col sym ⟨g,rfl⟩ ⟨d,rfl⟩
    p0 syms add targets changed ci rep unit lab

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
