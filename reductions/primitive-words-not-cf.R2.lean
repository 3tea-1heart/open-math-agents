import OMAStatements.S_primitive_words_not_cf

/-!
The primitive word conjecture of Dömösi, Horváth and Ito (1991).
See Publ. Math. Debrecen 42 (1993), 318, doi:10.5486/PMD.1993.1360.
Petersen excluded unambiguous grammars in 1994 (journal version, 1996).
Related work on finite ambiguity and finite-state reductions is recorded
at https://github.com/ajax711/Primitive-words-problem- . The proof
of the insertion property draws on the minimal-ideal construction
for fixed reading rates in context-free/reports/density.md (989e2a8).
The proof here uses a simultaneous avoidance argument for unrestricted
grammars. Developed with Codex in parallel sessions.
This is part of a Lean 4.33.1 adaptation of the proof in
Ryuya Hora, The primitive word conjecture, https://hexagonmath.org/2612.10507v1
(28 December 2026, with a Lean 4.24.0 formalization).
This work was supported by JSPS KAKENHI Grant Number JP26K24500.
-/

namespace OMA.R_primitive_words_not_cf_R2
/-!
The finite data are a graph reading two symbols and a normal grammar over
its edge names. I lists the canonical representatives of chosen recursive
components. The output is either a bound on both arms along one periodic
orbit or a common period with finite tests on all these components.
-/

def H1 : Prop :=
∀Y:Language Bool,Y.IsContextFree→
(∀w∈Y,∀u k,2≤k→w≠(List.replicate k u).flatten)→
(∀u v:List Bool,u.length=v.length→u≠v→u++u++v∈Y)→
let W:=List ℕ
let f (w:W)n:=(List.replicate n w).flatten
∃(V E I:W)(s t a b:ℕ→ℕ)(h:ℕ→Bool)(P:ℕ→W→ℕ→Prop)(R:List (ℕ×List (ℕ⊕ℕ))),
let D:=Relation.ReflTransGen (fun x y=>∃ l r A w,(A,w)∈R∧x=l++[.inl A]++r∧y=l++w++r)
let m (x:W):=x.map (@Sum.inr ℕ ℕ)
let K A x:=D [.inl A] (m x)
let C A x B y:=D [.inl A] (m x++[.inl B]++m y)
let L A B:=∃x y,C A x B y
let T A B:=L A B∧L B A
let F A B H:=(A,[.inl B,.inl H])∈R
((∀e∈E,s e∈V∧t e∈V)∧
(∀p q,P p [] q↔p=q∧p∈V)∧
(∀p e w q,P p (e::w) q↔e∈E∧p=s e∧P (t e) w q)∧
(∀p∈V,∀q∈V,∃w,P p w q)∧
(∃p u v,P p u p∧P p v p∧u.length=v.length∧u.map h≠v.map h)∧
(∀A w,(A,w)∈R→(∃x,K A x)∧((∃e,w=[.inr e])∨∃B H,w=[.inl B,.inl H]))∧
(∀A x y,C A x A y→0<x.length+y.length→0<x.length∧0<y.length)∧
(∀A x,K A x→P (a A) x (b A))∧
(∀A x B y,C A x B y→(∃w,K B w)→P (a A) x (a B)∧P (b B) y (b A))∧
∀i∈I,(∃x y,C i x i y∧0<x.length+y.length)∧(∀j,T i j→i≤j)∧
(∀j,L i j→(∃x y,C j x j y∧0<x.length+y.length)→L j i)∧
(∃A B H,T i A∧T i B∧T i H∧F A B H)∧
(∃A x y,T i A∧C A x A y∧¬∃u v w,C A u A v∧K A w∧K A (x++u++w)))∧¬(∃o z,P o z o∧z≠[]∧
let g:=f z
let O x:=∃n,x<:+:g n
(∃i∈I,∃N,∀A B x y,T i A→T i B→C A x B y→O x→O y→x.length+y.length≤N)∨
∀i∈I,
let U x:=∃N,∀A w j k,L i A→K A w→w<:+:g j++x++g k→w.length≤N
U []∧∃(S:W→Prop)(d:Bool)(r h:ℕ),
(∀w:W,∃c:ℕ→Fin h,
(∀l q,w=l++z++q→c l.length=c (l.length+z.length))∧
∀l x q,w=l++x++q→
let u:=r*(1+x.length)+1
g (if d then u else 1)<:+l→ g (if d then 1 else u)<+:q→
(c l.length=c (l.length+x.length)↔S x))∧
(∀x,P o x o→S x→U x)∧
((∀l q n k,S (l++g (n+1)++q)↔S (l++g (k+1)++q))∨∀x,P o x o→U x→S x))

def H2 : Prop :=
let W:=List ℕ
let f (w:W)n:=(List.replicate n w).flatten
∀(V E I:W)(s t a b:ℕ→ℕ)(h:ℕ→Bool)(P:ℕ→W→ℕ→Prop)(R:List (ℕ×List (ℕ⊕ℕ))),
let D:=Relation.ReflTransGen (fun x y=>∃ l r A w,(A,w)∈R∧x=l++[.inl A]++r∧y=l++w++r)
let m (x:W):=x.map (@Sum.inr ℕ ℕ)
let K A x:=D [.inl A] (m x)
let C A x B y:=D [.inl A] (m x++[.inl B]++m y)
let L A B:=∃x y,C A x B y
let T A B:=L A B∧L B A
let F A B H:=(A,[.inl B,.inl H])∈R
((∀e∈E,s e∈V∧t e∈V)∧
(∀p q,P p [] q↔p=q∧p∈V)∧
(∀p e w q,P p (e::w) q↔e∈E∧p=s e∧P (t e) w q)∧
(∀p∈V,∀q∈V,∃w,P p w q)∧
(∃p u v,P p u p∧P p v p∧u.length=v.length∧u.map h≠v.map h)∧
(∀A w,(A,w)∈R→(∃x,K A x)∧((∃e,w=[.inr e])∨∃B H,w=[.inl B,.inl H]))∧
(∀A x y,C A x A y→0<x.length+y.length→0<x.length∧0<y.length)∧
(∀A x,K A x→P (a A) x (b A))∧
(∀A x B y,C A x B y→(∃w,K B w)→P (a A) x (a B)∧P (b B) y (b A))∧
∀i∈I,(∃x y,C i x i y∧0<x.length+y.length)∧(∀j,T i j→i≤j)∧
(∀j,L i j→(∃x y,C j x j y∧0<x.length+y.length)→L j i)∧
(∃A B H,T i A∧T i B∧T i H∧F A B H)∧
(∃A x y,T i A∧C A x A y∧¬∃u v w,C A u A v∧K A w∧K A (x++u++w)))→(∃o z,P o z o∧z≠[]∧
let g:=f z
let O x:=∃n,x<:+:g n
(∃i∈I,∃N,∀A B x y,T i A→T i B→C A x B y→O x→O y→x.length+y.length≤N)∨
∀i∈I,
let U x:=∃N,∀A w j k,L i A→K A w→w<:+:g j++x++g k→w.length≤N
U []∧∃(S:W→Prop)(d:Bool)(r h:ℕ),
(∀w:W,∃c:ℕ→Fin h,
(∀l q,w=l++z++q→c l.length=c (l.length+z.length))∧
∀l x q,w=l++x++q→
let u:=r*(1+x.length)+1
g (if d then u else 1)<:+l→ g (if d then 1 else u)<+:q→
(c l.length=c (l.length+x.length)↔S x))∧
(∀x,P o x o→S x→U x)∧
((∀l q n k,S (l++g (n+1)++q)↔S (l++g (k+1)++q))∨∀x,P o x o→U x→S x))

def H3 : Prop :=
∀u v:List Bool,u.length=v.length→u≠v→
let w:=u++u++v
w≠[]∧¬∃(x:List Bool)(k:ℕ),2≤k∧w=(List.replicate k x).flatten
theorem main : H1 → H2 → H3 → type_of% @OMA.S_primitive_words_not_cf.main := by
  intro a b c f
  obtain ⟨V,E,I,s,t,p,q,h,P,R,ok,miss⟩ :=
    a _ f (fun _ w u k e l => w.2 ⟨u,k,e,l⟩) c
  exact miss (b V E I s t p q h P R ok)
end OMA.R_primitive_words_not_cf_R2
