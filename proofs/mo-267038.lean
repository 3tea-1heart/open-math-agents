import OMAStatements.S_mo_267038
/- 改编自 @koganei 的 PR #262302 (a6417cec725631e5c57d6eef62a2ba8b3bb85690)，遵循 Apache-2.0。
https://github.com/lefttosolve2/open-math-agents/pull/262302
基于 Fiala、@grp06 的构造，@leyanpan 的声明，以及 @theopavlove 的拆分。
Cook–Levin 部分源自 @jonradoff 和 Google DeepMind 的 PaperLib (e40841e338)，Apache-2.0。
此版本共用字处理机器，改写计算闭包证明，直接组合具类型的归约，缩短内部名称。 -/

/- 为满足单文件长度限制，内部名称采用缩写。Z2 表示 Mathlib 的多项式时间 TM2，Z3 表示限时求值。下文只在输入和输出为位串时使用有限字母表正规化。 -/
noncomputable section
abbrev Z1 := Fintype
abbrev Z2 {A B C D : Type} := @Turing.TM2ComputableInPolyTime A B C D
abbrev Z3 {A : Type*} := @StateTransition.EvalsToInTime A
abbrev Z4 := Bool
abbrev Z5 := Option
abbrev Z6 (R : Type*) [Semiring R] := Polynomial R
abbrev Z7 := DecidableEq
abbrev Z8 := Turing.TM2OutputsInTime
abbrev Z9 := List
abbrev Z0 := Finset

/- 编码与证书。每个部分选取一条有序边。覆盖的唯一性使此选择为单射，因此至多需要 n² 条路径。 -/
namespace di
open OMA.S_mo_267038
noncomputable section
def ft {n} (G:SimpleGraph (Fin n)):Z9 Z4:=by
 classical exact (List.finRange n).flatMap fun u=>(List.finRange n).map fun v=>decide (G.Adj u v)
def h8 {n} (v:Fin n):=(List.finRange n).map fun w=>decide (w=v)
def gn {n} (a:Fin 4→ Fin n):=(List.finRange 4).flatMap fun i=>h8 (a i)
lemma gE {n} (G:SimpleGraph (Fin n)) (ep:Z9 (Fin 4→ Fin n)):
  encode G ep=List.replicate n true++false::(ft G++ep.flatMap gn):=by
 classical
 simp only [encode,List.append_assoc,List.cons_append,List.nil_append]
 rfl
lemma so (n m:ℕ) (a b:Z9 Z4)
  (eq:List.replicate n true++false::a=List.replicate m true++false::b):n=m∧a=b:=by
 induction n generalizing m with
 | zero=>cases m<;>simp_all [List.replicate_succ]
 | succ n ih=>
  cases m with
  | zero=>simp [List.replicate_succ] at eq
  | succ m=>
   obtain ⟨rfl,rfl⟩:=ih m (by simpa [List.replicate_succ] using eq)
   exact ⟨rfl,rfl⟩
lemma md {α β:Type} (xs:Z9 α) (f:α→ Z9 β) (k:ℕ) (size:∀ x,(f x).length=k):
  (xs.flatMap f).length=xs.length*k:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>simp [ih,size,Nat.succ_mul,Nat.add_comm]
lemma qW {α β:Type} (xs:Z9 α) (f g:α→ Z9 β) (size:∀ x,(f x).length=(g x).length)
  (eq:xs.flatMap f=xs.flatMap g):∀ x∈xs,f x=g x:=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>
  obtain ⟨first,tail⟩:=List.append_inj eq (size a)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  ·exact first
  ·exact ih tail x hx
lemma kf {n} (G:SimpleGraph (Fin n)):(ft G).length=n*n:=by
 classical unfold ft
 rw [md _ _ n (by simp),List.length_finRange]
lemma yi {n}:Function.Injective (ft (n:=n)):=by
 classical
 intro G H eq
 ext i j
 have bA:=qW (List.finRange n) _ _ (by simp) eq i (by simp)
 have aP:=(List.map_inj_left.mp bA) j (by simp)
 change decide (G.Adj i j)=decide (H.Adj i j) at aP
 simpa using aP
lemma xK {n}:Function.Injective (h8 (n:=n)):=by
 intro x y eq
 have h:=(List.map_inj_left.mp eq) x (by simp)
 simpa using h
lemma mO {n} (a:Fin 4→ Fin n):(gn a).length=4*n:=by
 unfold gn
 rw [md _ _ n (by simp [h8]),List.length_finRange]
lemma ug {n}:Function.Injective (gn (n:=n)):=by
 intro a b eq
 funext i
 exact xK (qW (List.finRange 4) _ _ (by simp [h8]) eq i (by simp))
lemma wO {α β:Type} (f:α→ Z9 β) (hf:Function.Injective f) (k:ℕ)
  (pos:0< k) (sz:∀ a,(f a).length=k):Function.Injective (fun xs:Z9 α=>xs.flatMap f):=by
 intro xs
 induction xs with
 | nil=>
  intro ys eq
  have lens:=congrArg List.length eq
  simp only [List.flatMap_nil,List.length_nil,md ys f k sz] at lens
  have yl:ys.length=0:=by rcases Nat.mul_eq_zero.mp lens.symm with h | h<;>omega
  simpa using (List.length_eq_zero_iff.mp yl).symm
 | cons x xs ih=>
  rintro (_ | ⟨y,ys⟩) eq
  ·have lens:=congrArg List.length eq
   simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,sz] at lens
   omega
  ·obtain ⟨first,tail⟩:=List.append_inj eq ((sz x).trans (sz y).symm)
   rw [hf first,ih tail]
lemma As {n} (G H:SimpleGraph (Fin n)) (xs ys:Z9 (Fin 4→ Fin n))
  (eq:encode G xs=encode H ys):G=H∧xs=ys:=by
 rw [gE,gE] at eq
 have payload:=(so n n _ _ eq).2
 obtain ⟨gm,pm⟩:=List.append_inj payload ((kf G).trans (kf H).symm)
 refine ⟨yi gm,?_⟩
 cases n with
 | zero=>
  have empty (zs:Z9 (Fin 4→ Fin 0)):zs=[]:=by
   cases zs with
   | nil=>rfl
   | cons z _=>exact Fin.elim0 (z 0)
  rw [empty xs,empty ys]
 | succ n=>exact wO _ ug (4*(n+1)) (by omega) mO pm
lemma zV {n} (G:SimpleGraph (Fin n)) (xs:Z9 (Fin 4→ Fin n)):
  Recognition (encode G xs)↔
   (∀ v,(G.neighborSet v).ncard=3)∧(∀ e∈G.edgeSet,¬G.IsBridge e)∧Extends G xs:=by
 constructor
 ·rintro ⟨m,H,ys,eq,rest⟩
  have pref:=eq
  rw [gE,gE] at pref
  obtain ⟨rfl,_⟩:=so m n _ _ pref
  obtain ⟨rfl,rfl⟩:=As H G ys xs eq
  exact rest
 ·exact fun h=>⟨n,G,xs,rfl,h⟩
lemma lS {n} (G:SimpleGraph (Fin n)) (xs:Z9 (Fin 4→ Fin n)):
  (encode G xs).length=n+1+n*n+xs.length*(4*n):=by
 rw [gE,List.length_append,List.length_cons,List.length_replicate,List.length_append,kf,md _ _ _ mO]
 omega
end
end di
namespace di
open Finset OMA.S_mo_267038
noncomputable section
def iO {n} (G:SimpleGraph (Fin n)) (xs ys:Z9 (Fin 4→ Fin n)):=
 (∀ a∈xs,IsPath G a∧pathEdges a∈ys.toFinset.image pathEdges)∧
 (∀ b∈ys,IsPath G b)∧
 (∀ e∈G.edgeSet,∃! P,P∈ys.toFinset.image pathEdges∧e∈P)
lemma BC {n} {G:SimpleGraph (Fin n)} {xs ys:Z9 (Fin 4→ Fin n)}
  (h:iO G xs ys):Extends G xs:=by
 refine ⟨ys.toFinset.image pathEdges,h.1,?_,h.2.2⟩
 intro P mem
 obtain ⟨a,hm,rfl⟩:=mem_image.mp mem
 exact ⟨a,h.2.1 _ (List.mem_toFinset.mp hm),rfl⟩
lemma uF {n} {G:SimpleGraph (Fin n)} {xs:Z9 (Fin 4→ Fin n)}
  (parts:Z0 (Z0 (Sym2 (Fin n)))) (req:∀ a∈xs,IsPath G a∧pathEdges a∈parts)
  (dI:∀ P∈parts,∃ a,IsPath G a∧P=pathEdges a)
  (cover:∀ e∈G.edgeSet,∃! P,P∈parts∧e∈P):
  ∃ ys,ys.length=parts.card∧iO G xs ys:=by
 classical
 let rep (P:parts):=(dI P.val P.prop).choose
 have spec (P:parts):IsPath G (rep P)∧P.val=pathEdges (rep P):=(dI P.val P.prop).choose_spec
 let ys:=(univ:Z0 parts).toList.map rep
 have images:ys.toFinset.image pathEdges=parts:=by
  ext P
  constructor
  ·intro hm
   obtain ⟨a,am,rfl⟩:=mem_image.mp hm
   obtain ⟨T,_,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp am)
   exact (spec T).2 ▸ T.prop
  ·intro Pm
   let t:parts:=⟨P,Pm⟩
   exact mem_image.mpr ⟨rep t,List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,by simp,rfl⟩),(spec t).2.symm⟩
 refine ⟨ys,by simp [ys],?_⟩
 unfold iO
 rw [images]
 refine ⟨req,?_,cover⟩
 intro a hm
 obtain ⟨T,_,rfl⟩:=List.mem_map.mp hm
 exact (spec T).1
lemma BB {n} {G:SimpleGraph (Fin n)} {xs:Z9 (Fin 4→ Fin n)}
  (h:Extends G xs):∃ ys,ys.length≤ n*n∧iO G xs ys:=by
 classical
 obtain ⟨parts,req,dI,cover⟩:=h
 obtain ⟨ys,len,b8⟩:=uF parts req dI cover
 let rep (P:parts):=(dI P.val P.prop).choose
 have spec (P:parts):IsPath G (rep P)∧P.val=pathEdges (rep P):=(dI P.val P.prop).choose_spec
 let key (P:parts):=(rep P 0,rep P 1)
 have keyed:Function.Injective key:=by
  intro P Q eq
  have eP:s(rep P 0,rep P 1)∈G.edgeSet:=(spec P).1.2.1
  have contain (T:parts):s(rep T 0,rep T 1)∈T.val:=by rw [(spec T).2];simp [pathEdges]
  have aS:s(rep P 0,rep P 1)=s(rep Q 0,rep Q 1):=congrArg (fun x:Fin n×Fin n=>s(x.1,x.2)) eq
  exact Subtype.ext ((cover _ eP).unique ⟨P.prop,contain P⟩ ⟨Q.prop,aS ▸ contain Q⟩)
 have bound:=Fintype.card_le_of_injective _ keyed
 exact ⟨ys,len.trans_le (by simpa using bound),b8⟩
def nn (x w:Z9 Z4):=∃ (n:ℕ) (G:SimpleGraph (Fin n)) (xs ys:Z9 (Fin 4→ Fin n)),
 encode G xs=x∧encode G ys=w∧(∀ v,(G.neighborSet v).ncard=3)∧(∀ e∈G.edgeSet,¬G.IsBridge e)∧iO G xs ys
lemma AR (x:Z9 Z4):
  Recognition x↔∃ w,w.length≤(x.length+1)*(4*x.length+1)∧nn x w:=by
 constructor
 ·rintro ⟨n,G,xs,rfl,aE,bridge,h⟩
  obtain ⟨ys,len,b8⟩:=BB h
  refine ⟨encode G ys,?_,n,G,xs,ys,rfl,rfl,aE,bridge,b8⟩
  let L:=(encode G xs).length
  have eq:L=n+1+n*n+xs.length*(4*n):=lS G xs
  have a:n≤ L:=by omega
  have b:ys.length≤ L:=by omega
  have prod:=Nat.mul_le_mul b (Nat.mul_le_mul_left 4 a)
  rw [lS G ys]
  change _≤(L+1)*(4*L+1)
  nlinarith only [prod,(show n+1+n*n≤ L by omega)]
 ·rintro ⟨w,_,n,G,xs,ys,rfl,_,aE,bridge,b8⟩
  exact ⟨n,G,xs,rfl,aE,bridge,BC b8⟩
end
end di
namespace di
open Finset SimpleGraph
def gW {n} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (t:Fin n):ℕ→ Z0 (Fin n)
 | 0=>{t}
 | k+1=>
  let old:=gW G t k
  univ.filter fun v=>v∈old∨∃ u:Fin n,u∈old∧G.Adj v u
lemma t4 {n} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (t:Fin n) (k:ℕ):
  ∀ v,v∈gW G t k↔∃ p:G.Walk v t,p.length≤ k:=by
 induction k with
 | zero=>
  intro v
  simp only [gW,mem_singleton]
  constructor
  ·rintro rfl;exact ⟨.nil,by simp⟩
  ·rintro ⟨p,hp⟩
   cases p with
   | nil=>rfl
   | cons _ _=>simp at hp
 | succ k ih=>
  intro v
  simp only [gW,mem_filter,mem_univ,true_and]
  constructor
  ·rintro (hm | ⟨u,hu,e⟩)
   ·obtain ⟨p,h⟩:=(ih v).mp hm
    exact ⟨p,by omega⟩
   ·obtain ⟨p,h⟩:=(ih u).mp hu
    exact ⟨.cons e p,by simpa using h⟩
  ·rintro ⟨p,hp⟩
   cases p with
   | nil=>exact Or.inl ((ih _).mpr ⟨.nil,by simp⟩)
   | cons e p=>exact Or.inr ⟨_,(ih _).mpr ⟨p,by simpa using hp⟩,e⟩
lemma lM {n} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (t v:Fin n):
  v∈gW G t n↔G.Reachable v t:=by
 rw [t4]
 constructor
 ·rintro ⟨p,_⟩;exact ⟨p⟩
 ·intro h
  obtain ⟨p,hp⟩:=h.exists_isPath
  exact ⟨p,by have bound:=hp.length_lt;simpa using bound.le⟩
abbrev l1 {n} (G:SimpleGraph (Fin n)) (u v:Fin n):=G.deleteEdges {s(u,v)}
def nC {n} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]:Z4:=
 decide (∀ u v:Fin n,G.Adj u v→ u∈gW (l1 G u v) v n)
lemma ul {n} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]:
  nC G=true↔∀ e∈G.edgeSet,¬G.IsBridge e:=by
 rw [nC,decide_eq_true_eq]
 constructor
 ·intro h e
  induction e using Sym2.inductionOn with
  | _ u v=>
   intro edge
   rw [SimpleGraph.isBridge_iff,not_not]
   exact (lM _ _ _).mp (h u v edge)
 ·intro h u v uv
  apply (lM _ _ _).mpr
  exact Classical.byContradiction (h s(u,v) uv)
end di

/- 共用的 TM2 操作。按记录处理位串、迭代、组合和复制输入时，都要证明时钟界以及停机时各栈的内容。 -/
namespace ae.ar
open StateTransition
def bM {α:Type} {f:α→ Z5 α} {a b:α} (h:f a=some b):
  Z3 f a (some b) 1:=⟨⟨1,h⟩,Nat.le_refl _⟩
def a5 {α:Type} {f:α→ Z5 α} {a b z:α} {m:ℕ} (h:f a=some b)
  (run:Z3 f b (some z) m):Z3 f a (some z) (m+1):=
 EvalsToInTime.trans _ 1 m _ _ _ (bM h) run
lemma z2 (n:ℕ) (cs:Z9 Z4):
  List.replicate n true++true::cs=true::(List.replicate n true++cs):=by
 induction n with
 | zero=>rfl
 | succ n ih=>exact congrArg (true::·) ih
end ae.ar
namespace ae.Frame
open Turing TM2 StateTransition OMA.S_mo_267038
def iI (p:Z9 Z4×Z9 Z4):Z9 (Z5 Z4):=
 p.2.map some++[none]++p.1.map some
inductive dN | input | fF | buffer | output deriving DecidableEq
instance:Z1 dN:=
 ⟨{.input,.fF,.buffer,.output},by intro k;cases k<;>decide⟩
lemma cfg_ext {K Λ σ:Type} {Γ:K→ Type} {a b:TM2.Cfg Γ Λ σ}
  (l:a.l=b.l) (v:a.var=b.var) (s:∀ k,a.stk k=b.stk k):a=b:=by
 cases a;cases b;congr
 exact funext s
namespace pP
open dN
abbrev cF:dN→ Type
 | output=>Z5 Z4
 | _=>Z4
abbrev cb:=TM2.Stmt cF (Fin 5) (Z5 Z4)
def aJ (i:Fin 5):cb:=.load (fun _=>none) (.goto (fun _=>i))
def ao (i:Fin 5):cb:=![
 .pop input (fun _ x=>x) (.branch (fun x=>x.getD false) (.push fF (fun _=>true) (aJ 0)) (aJ 1)),
 .pop fF (fun _ x=>x) (.branch Option.isSome
  (.pop input (fun _ x=>x) (.push buffer (fun x=>x.getD false) (aJ 1))) (aJ 2)),
 .pop buffer (fun _ x=>x) (.branch Option.isSome (.push output id (aJ 2)) (.push output (fun _=>none) (aJ 3))),
 .pop input (fun _ x=>x) (.branch Option.isSome (.push buffer (fun x=>x.getD false) (aJ 3)) (aJ 4)),
 .pop buffer (fun _ x=>x) (.branch Option.isSome (.push output id (aJ 4)) (.load (fun _=>none) .halt))] i
abbrev ai:FinTM2 where
 K:=dN
 k₀:=input
 k₁:=output
 Γ:=cF
 Γk₀Fin:=inferInstanceAs (Z1 Z4)
 Λ:=Fin 5
 main:=0
 σ:=Z5 Z4
 initialState:=none
 m:=ao
def cf (i:Z5 (Fin 5)) (xs cs rs:Z9 Z4) (out:Z9 (Z5 Z4)):ai.Cfg:=
 ⟨i,none,fun  |  input=>xs | fF=>cs | buffer=>rs | output=>out⟩
lemma xf (xs cs:Z9 Z4):ai.step (cf (some 0) (true::xs) cs [] [])=
  some (cf (some 0) xs (true::cs) [] []):=by
 apply congrArg some
 apply cfg_ext
 ·rfl
 ·rfl
 ·intro k;cases k<;>rfl
lemma xg (xs cs:Z9 Z4):ai.step (cf (some 0) (false::xs) cs [] [])=
  some (cf (some 1) xs cs [] []):=by
 apply congrArg some
 apply cfg_ext
 ·rfl
 ·rfl
 ·intro k;cases k<;>rfl
lemma vM (b:Z4) (xs cs rs:Z9 Z4):ai.step (cf (some 1) (b::xs) (true::cs) rs [])=
  some (cf (some 1) xs cs (b::rs) []):=by
 apply congrArg some
 apply cfg_ext
 ·rfl
 ·rfl
 ·intro k;cases k<;>rfl
lemma vG (xs rs:Z9 Z4):ai.step (cf (some 1) xs [] rs [])=
  some (cf (some 2) xs [] rs []):=by
 apply congrArg some
 apply cfg_ext
 ·rfl
 ·rfl
 ·intro k;cases k<;>rfl
lemma z7 (b:Z4) (w rs:Z9 Z4) (out:Z9 (Z5 Z4)):ai.step (cf (some 2) w [] (b::rs) out)=
  some (cf (some 2) w [] rs (some b::out)):=by
 apply congrArg some
 apply cfg_ext
 ·rfl
 ·rfl
 ·intro k;cases k<;>rfl
lemma pk (w:Z9 Z4) (out:Z9 (Z5 Z4)):ai.step (cf (some 2) w [] [] out)=
  some (cf (some 3) w [] [] (none::out)):=by
 apply congrArg some
 apply cfg_ext
 ·rfl
 ·rfl
 ·intro k;cases k<;>rfl
lemma vK (b:Z4) (w rs:Z9 Z4) (out:Z9 (Z5 Z4)):ai.step (cf (some 3) (b::w) [] rs out)=
  some (cf (some 3) w [] (b::rs) out):=by
 apply congrArg some
 apply cfg_ext
 ·rfl
 ·rfl
 ·intro k;cases k<;>rfl
lemma Bc (rs:Z9 Z4) (out:Z9 (Z5 Z4)):ai.step (cf (some 3) [] [] rs out)=
  some (cf (some 4) [] [] rs out):=by
 apply congrArg some
 apply cfg_ext
 ·rfl
 ·rfl
 ·intro k;cases k<;>rfl
lemma z6 (b:Z4) (rs:Z9 Z4) (out:Z9 (Z5 Z4)):ai.step (cf (some 4) [] [] (b::rs) out)=
  some (cf (some 4) [] [] rs (some b::out)):=by
 apply congrArg some
 apply cfg_ext
 ·rfl
 ·rfl
 ·intro k;cases k<;>rfl
lemma dw (out:Z9 (Z5 Z4)):ai.step (cf (some 4) [] [] [] out)=
  some (cf none [] [] [] out):=by
 apply congrArg some
 apply cfg_ext
 ·rfl
 ·rfl
 ·intro k;cases k<;>rfl
def g5 (n:ℕ) (xs cs:Z9 Z4):Z3 ai.step
  (cf (some 0) (List.replicate n true++false::xs) cs [] [])
  (some (cf (some 1) xs (List.replicate n true++cs) [] [])) (n+1):=by
 induction n generalizing cs with
 | zero=>exact ar.bM (xg _ _)
 | succ n ih=>
  simpa [List.replicate_succ,ar.z2] using
   ar.a5 (xf _ cs) (ih (true::cs))
def A1 (x w rs:Z9 Z4):Z3 ai.step
  (cf (some 1) (x++w) (List.replicate x.length true) rs [])
  (some (cf (some 2) w [] (x.reverse++rs) [])) (x.length+1):=by
 induction x generalizing rs with
 | nil=>exact ar.bM (vG _ _)
 | cons b xs ih=>
  simpa [List.replicate_succ,List.append_assoc] using
   ar.a5 (vM b (xs++w) _ rs) (ih (b::rs))
def wm (w rs:Z9 Z4) (out:Z9 (Z5 Z4)):Z3 ai.step
  (cf (some 2) w [] rs out) (some (cf (some 3) w [] [] (none::(rs.reverse.map some++out)))) (rs.length+1):=by
 induction rs generalizing out with
 | nil=>exact ar.bM (pk _ _)
 | cons b rs ih=>
  simpa [List.append_assoc] using ar.a5 (z7 b w rs out) (ih (some b::out))
def A0 (w rs:Z9 Z4) (out:Z9 (Z5 Z4)):Z3 ai.step
  (cf (some 3) w [] rs out) (some (cf (some 4) [] [] (w.reverse++rs) out)) (w.length+1):=by
 induction w generalizing rs with
 | nil=>exact ar.bM (Bc _ _)
 | cons b w ih=>
  simpa [List.append_assoc] using ar.a5 (vK b w rs out) (ih (b::rs))
def wl (rs:Z9 Z4) (out:Z9 (Z5 Z4)):Z3 ai.step
  (cf (some 4) [] [] rs out) (some (cf none [] [] [] (rs.reverse.map some++out))) (rs.length+1):=by
 induction rs generalizing out with
 | nil=>exact ar.bM (dw _)
 | cons b rs ih=>
  simpa [List.append_assoc] using ar.a5 (z6 b rs out) (ih (some b::out))
def run (x w:Z9 Z4):Z8 ai (encodePair (x,w)) (some (iI (x,w)))
  (3*x.length+2*w.length+5):=by
 have a:=g5 x.length (x++w) []
 have b:=A1 x w []
 have c:=wm w x.reverse []
 have d:=A0 w [] (none::x.map some)
 have e:=wl w.reverse (none::x.map some)
 simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b c d e
 have ab:=EvalsToInTime.trans _ _ _ _ _ _ a b
 have abc:=EvalsToInTime.trans _ _ _ _ _ _ ab c
 have de:=EvalsToInTime.trans _ _ _ _ _ _ d e
 have all:=EvalsToInTime.trans _ _ _ _ _ _ abc de
 have i:initList ai (encodePair (x,w))=
   cf (some 0) (List.replicate x.length true++false::(x++w)) [] [] []:=by
  apply cfg_ext
  ·rfl
  ·rfl
  ·intro k
   cases k<;>try rfl
   change encodePair (x,w)=_
   simp [encodePair,cf,List.append_assoc]
 have o:haltList ai (iI (x,w))=cf none [] [] [] (w.map some++none::x.map some):=by
  apply cfg_ext
  ·rfl
  ·rfl
  ·intro k
   cases k<;>try rfl
   change iI (x,w)=_
   simp [iI,cf,List.append_assoc]
 change Z3 _ (initList ai _) (some (haltList ai _)) _
 rw [i,o]
 convert all using 1;omega
def c2:Z2 encodePair iI id where
 tm:=ai
 inputAlphabet:=Equiv.refl Z4
 outputAlphabet:=Equiv.refl (Z5 Z4)
 time:=2*Polynomial.X+5
 outputsFun:=by
  rintro ⟨x,w⟩
  have r:=run x w
  change Z8 ai ((encodePair (x,w)).map id) (some ((iI (x,w)).map id)) _
  rw [List.map_id,List.map_id]
  exact {r with steps_le_m:=r.steps_le_m.trans (by simp [encodePair];omega)}
end pP
end ae.Frame

/- 每个栈只需保留输入、输出及有限程序可以写入的符号。擦去子类型标记后逐步模拟原机。 -/
namespace ae.FiniteAlphabet
open Turing TM2 StateTransition
noncomputable section
open scoped Classical
section Instructions
variable {K Λ σ:Type} {Γ:K→ Type} [Z1 σ]
def iQ:Stmt Γ Λ σ→ Z0 (Sigma Γ)
 | .push k f q=>Finset.univ.image (fun v=>⟨k,f v⟩) ∪ iQ q
 | .peek _ _ q | .pop _ _ q | .load _ q=>iQ q
 | .branch _ q r=>iQ q ∪ iQ r
 | .goto _ | .halt=>∅
variable (P:Z0 (Sigma Γ))
abbrev gT (k:K):={x:Γ k//(⟨k,x⟩:Sigma Γ)∈P}
instance letterFinite (k:K):Finite (gT P k):=
 Finite.of_injective (fun x:gT P k=>(⟨⟨k,x.1⟩,x.2⟩:P)) (by
  intro a b h
  exact Subtype.ext (by simpa using congrArg Subtype.val h))
def restrict:(q:Stmt Γ Λ σ)→ iQ q ⊆ P→ Stmt (gT P) Λ σ
 | .push k f q,h=>.push k
   (fun v=>⟨f v,h (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩))⟩)
   (restrict q (Finset.Subset.trans Finset.subset_union_right h))
 | .peek k f q,h=>.peek k (fun v x=>f v (x.map Subtype.val)) (restrict q h)
 | .pop k f q,h=>.pop k (fun v x=>f v (x.map Subtype.val)) (restrict q h)
 | .load f q,h=>.load f (restrict q h)
 | .branch f q r,h=>.branch f (restrict q (Finset.Subset.trans Finset.subset_union_left h))
   (restrict r (Finset.Subset.trans Finset.subset_union_right h))
 | .goto f,_=>.goto f
 | .halt,_=>.halt
def gG (s:∀ k,Z9 (gT P k)) (k:K):Z9 (Γ k):=(s k).map Subtype.val
def erase (c:TM2.Cfg (gT P) Λ σ):TM2.Cfg Γ Λ σ:=⟨c.l,c.var,gG P c.stk⟩
omit [Z1 σ] in
lemma ww:Function.Injective (erase (Λ:=Λ) (σ:=σ) P):=by
 intro a b e
 cases a with  |  mk al av a=>
  cases b with  |  mk bl bv b=>
   obtain ⟨rfl,rfl,h⟩:=TM2.Cfg.mk.inj e
   congr
   funext k
   exact (List.map_injective_iff.mpr Subtype.val_injective) (congrFun h k)
variable [Z7 K]
lemma qO (s:∀ k,Z9 (gT P k)) (j:K) (t:Z9 (gT P j)):
  gG P (Function.update s j t)=Function.update (gG P s) j (t.map Subtype.val):=by
 funext k
 by_cases h:k=j
 ·subst k;simp [gG]
 ·simp [gG,Function.update_of_ne h]
lemma z9 (q:Stmt Γ Λ σ) (h:iQ q ⊆ P) (v:σ) (s:∀ k,Z9 (gT P k)):
  erase P (TM2.stepAux (restrict P q h) v s)=TM2.stepAux q v (gG P s):=by
 induction q generalizing v s with
 | push k f q ih=>
  simp only [restrict,TM2.stepAux,ih,qO,List.map_cons]
  rfl
 | peek k f q ih=>
  simp only [restrict,TM2.stepAux]
  rw [ih h]
  cases e:s k<;>simp [gG,e]
 | pop k f q ih=>
  simp only [restrict,TM2.stepAux]
  rw [ih h,qO]
  cases e:s k<;>simp [gG,e]
 | load f q ih=>exact ih _ _ _
 | branch f q r iq ir=>
  cases hfv:f v<;>simp [restrict,TM2.stepAux,hfv,iq,ir]
 | goto f=>rfl
 | halt=>rfl
end Instructions
section Bundle
variable (tm:FinTM2) [outFin:Z1 (tm.Γ tm.k₁)]
local instance stateFintype (t:FinTM2):Z1 t.σ:=t.σFin
local instance labelFintype (t:FinTM2):Z1 t.Λ:=t.ΛFin
local instance inputFintype (t:FinTM2):Z1 (t.Γ t.k₀):=t.Γk₀Fin
def iC:Z0 (Sigma tm.Γ):=
 (Finset.univ.biUnion fun l=>iQ (tm.m l)) ∪
  Finset.univ.image (fun x:tm.Γ tm.k₀=>⟨tm.k₀,x⟩) ∪
  Finset.univ.image (fun y:tm.Γ tm.k₁=>⟨tm.k₁,y⟩)
lemma B4 (l:tm.Λ):iQ (tm.m l) ⊆ iC tm:=by
 intro x hx
 exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hx⟩))
lemma xz (x:tm.Γ tm.k₀):(⟨tm.k₀,x⟩:Sigma tm.Γ)∈iC tm:=
 Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩))
lemma yX (x:tm.Γ tm.k₁):(⟨tm.k₁,x⟩:Sigma tm.Γ)∈iC tm:=
 Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
def c8:FinTM2 where
 K:=tm.K
 kDecidableEq:=tm.kDecidableEq
 kFin:=tm.kFin
 k₀:=tm.k₀
 k₁:=tm.k₁
 Γ:=gT (iC tm)
 Γk₀Fin:=Fintype.ofFinite _
 Λ:=tm.Λ
 main:=tm.main
 ΛFin:=tm.ΛFin
 σ:=tm.σ
 initialState:=tm.initialState
 σFin:=tm.σFin
 m l:=restrict (iC tm) (tm.m l) (B4 tm l)
def ml:(c8 tm).Γ (c8 tm).k₀≃ tm.Γ tm.k₀ where
 toFun:=Subtype.val
 invFun x:=⟨x,xz tm x⟩
 left_inv _:=rfl
 right_inv _:=rfl
def mL:(c8 tm).Γ (c8 tm).k₁≃ tm.Γ tm.k₁ where
 toFun:=Subtype.val
 invFun x:=⟨x,yX tm x⟩
 left_inv _:=rfl
 right_inv _:=rfl
def gH (c:(c8 tm).Cfg):tm.Cfg:=erase (iC tm) c
lemma wY (c:(c8 tm).Cfg):
  ((c8 tm).step c).map (gH tm)=tm.step (gH tm c):=by
 obtain ⟨_ | l,v,s⟩:=c
 ·rfl
 ·exact congrArg some (z9 (iC tm) _ _ v s)
lemma rm (t:FinTM2) (xs:Z9 (t.Γ t.k₀)):(initList t xs).stk t.k₀=xs:=by
 unfold initList
 dsimp only
 rw [dif_pos (rfl:t.k₀=t.k₀)]
 rfl
lemma rd (t:FinTM2) (xs:Z9 (t.Γ t.k₁)):(haltList t xs).stk t.k₁=xs:=by
 unfold haltList
 dsimp only
 rw [dif_pos (rfl:t.k₁=t.k₁)]
 rfl
lemma wW (w:Z9 (tm.Γ tm.k₀)):
  gH tm (initList (c8 tm) (w.map (ml tm).symm))=initList tm w:=by
 apply congrArg (TM2.Cfg.mk _ _)
 funext k
 by_cases h:k=tm.k₀
 ·subst k
  change (((initList (c8 tm) _).stk (c8 tm).k₀).map Subtype.val)=(initList tm w).stk tm.k₀
  rw [rm,rm]
  exact (Equiv.listEquivOfEquiv (ml tm)).apply_symm_apply w
 ·simp [gG,initList,c8,h]
lemma wV (w:Z9 (tm.Γ tm.k₁)):
  gH tm (haltList (c8 tm) (w.map (mL tm).symm))=haltList tm w:=by
 apply congrArg (TM2.Cfg.mk _ _)
 funext k
 by_cases h:k=tm.k₁
 ·subst k
  change (((haltList (c8 tm) _).stk (c8 tm).k₁).map Subtype.val)=(haltList tm w).stk tm.k₁
  rw [rd,rd]
  exact (Equiv.listEquivOfEquiv (mL tm)).apply_symm_apply w
 ·simp [gG,haltList,c8,h]
lemma wX (c:Z5 (c8 tm).Cfg) (n:ℕ):
  ((flip bind (c8 tm).step)^[n] c).map (gH tm)=(flip bind tm.step)^[n] (c.map (gH tm)):=by
 induction n generalizing c with
 | zero=>rfl
 | succ n ih=>
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
  cases c with
  | none=>rfl
  | some c=>rw [show (flip bind (c8 tm).step) (some c)=(c8 tm).step c from rfl,wY];rfl
def u5 {x:Z9 (tm.Γ tm.k₀)} {y:Z9 (tm.Γ tm.k₁)} {m:ℕ}
  (r:Z8 tm x (some y) m):
  Z8 (c8 tm) (x.map (ml tm).symm) (some (y.map (mL tm).symm)) m:=by
 refine ⟨⟨r.steps,?_⟩,r.steps_le_m⟩
 let steps:=r.steps
 change (flip bind (c8 tm).step)^[steps] _=_
 apply Option.map_injective (ww (iC tm))
 change ((flip bind (c8 tm).step)^[steps] _).map (gH tm)=some (gH tm (haltList _ _))
 simp only [wX,Option.map_some,wW,wV]
 exact r.evals_in_steps
end Bundle
def oO {α β A B:Type} [Z1 B] {ea:α→ Z9 A} {eb:β→ Z9 B} {f:α→β}
  (m:Z2 ea eb f):Z2 ea eb f:=by
 letI:Z1 (m.tm.Γ m.tm.k₁):=Fintype.ofEquiv B m.outputAlphabet.symm
 exact {
  tm:=c8 m.tm
  inputAlphabet:=(ml m.tm).trans m.inputAlphabet
  outputAlphabet:=(mL m.tm).trans m.outputAlphabet
  time:=m.time
  outputsFun:=fun a=>by
   have r:=u5 m.tm (m.outputsFun a)
   simp only [List.map_map] at r
   exact r}
lemma yE {α β A B:Type} [Z1 B] {ea:α→ Z9 A} {eb:β→ Z9 B} {f:α→β}
  (m:Z2 ea eb f) (s:(oO m).tm.K):Finite ((oO m).tm.Γ s):=
 letterFinite _ _
lemma sh {α β:Type} {ea:α→ Z9 Z4} {eb:β→ Z9 Z4} {f:α→β}:
  OMA.S_mo_267038.PolyTime ea eb f↔Nonempty (Z2 ea eb f):=
 ⟨fun ⟨m,_⟩=>⟨m⟩,fun ⟨m⟩=>⟨oO m,yE m⟩⟩
end
end ae.FiniteAlphabet
namespace ae.aD
open Turing TM2 StateTransition
def bR {A:Type} (xs:Z9 (Z9 A)):Z9 (Z5 A):=
 xs.flatMap (fun x=>x.map some++[none])
lemma yY {A:Type} (xs:Z9 (Z9 A)):(bR xs).length=(xs.map List.length).sum+xs.length:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
  change ((x.map some++[none])++bR xs).length=_
  simp [ih];omega
inductive dN | input | buffer | archive | output deriving DecidableEq
instance:Z1 dN:=⟨{.input,.buffer,.archive,.output},fun x=>by cases x<;>decide⟩
inductive gU | bd | loadRecord | co | reverseOutput deriving DecidableEq
instance:Z1 gU:=⟨{.bd,.loadRecord,.co,.reverseOutput},fun x=>by cases x<;>decide⟩
section
variable (m:FinTM2)
abbrev A:=m.Γ m.k₀
abbrev B:=m.Γ m.k₁
abbrev K:=m.K⊕ dN
abbrev a8:=m.Λ⊕ gU
abbrev cF:K m→ Type
 | .inl k=>m.Γ k
 | .inr .input=>Z5 (A m)
 | .inr .buffer=>A m
 | .inr .archive | .inr .output=>Z5 (B m)
structure bX where
 aH:m.σ
 readInput:Z5 (Z5 (A m)):=none
 readA:Z5 (A m):=none
 readB:Z5 (B m):=none
 readOutput:Z5 (Z5 (B m)):=none
local instance innerState:Z1 m.σ:=m.σFin
local instance inputFintype:Z1 (A m):=m.Γk₀Fin
local instance iu:Z1 m.Λ:=m.ΛFin
local instance stackKeys:Z1 m.K:=m.kFin
instance [Z1 (B m)]:Z1 (bX m):=
 Fintype.ofEquiv (m.σ×Z5 (Z5 (A m))×Z5 (A m)×Z5 (B m)×Z5 (Z5 (B m)))
  ⟨fun x=>⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩,
   fun x=>(x.aH,x.readInput,x.readA,x.readB,x.readOutput),fun _=>rfl,fun _=>rfl⟩
abbrev cb:=TM2.Stmt (cF m) (a8 m) (bX m)
def f5 (s:m.σ):bX m:={aH:=s}
def aJ (dest:a8 m):cb m:=.load (fun _=>f5 m m.initialState) (.goto (fun _=>dest))
def fi:m.Stmt→ cb m
 | .push k f q=>.push (.inl k) (fun s=>f s.aH) (fi q)
 | .peek k f q=>.peek (.inl k) (fun s a=>{s with aH:=f s.aH a}) (fi q)
 | .pop k f q=>.pop (.inl k) (fun s a=>{s with aH:=f s.aH a}) (fi q)
 | .load f q=>.load (fun s=>{s with aH:=f s.aH}) (fi q)
 | .branch f p q=>.branch (fun s=>f s.aH) (fi p) (fi q)
 | .goto f=>.goto (fun s=>.inl (f s.aH))
 | .halt=>.goto (fun _=>.inr .co)
def bN [Inhabited (A m)]:a8 m→ cb m
 | .inl l=>fi m (m.m l)
 | .inr .bd=>
  .pop (.inr .input) (fun s t=>{s with readInput:=t})
   (.branch (fun s=>s.readInput.isSome)
    (.branch (fun s=>s.readInput.join.isSome)
     (.push (.inr .buffer) (fun s=>s.readInput.join.getD default) (aJ m (.inr .bd)))
     (aJ m (.inr .loadRecord)))
    (aJ m (.inr .reverseOutput)))
 | .inr .loadRecord=>
  .pop (.inr .buffer) (fun s a=>{s with readA:=a})
   (.branch (fun s=>s.readA.isSome)
    (.push (.inl m.k₀) (fun s=>s.readA.getD default) (aJ m (.inr .loadRecord)))
    (aJ m (.inl m.main)))
 | .inr .co=>
  .pop (.inl m.k₁) (fun s b=>{s with readB:=b})
   (.branch (fun s=>s.readB.isSome)
    (.push (.inr .archive) bX.readB (aJ m (.inr .co)))
    (.push (.inr .archive) (fun _=>none) (aJ m (.inr .bd))))
 | .inr .reverseOutput=>
  .pop (.inr .archive) (fun s t=>{s with readOutput:=t})
   (.branch (fun s=>s.readOutput.isSome)
    (.push (.inr .output) (fun s=>s.readOutput.join) (aJ m (.inr .reverseOutput)))
    (.load (fun _=>f5 m m.initialState) .halt))
abbrev ai [Inhabited (A m)] [Z1 (B m)]:FinTM2 where
 K:=K m
 k₀:=.inr .input
 k₁:=.inr .output
 Γ:=cF m
 Γk₀Fin:=inferInstanceAs (Z1 (Z5 (A m)))
 Λ:=a8 m
 main:=.inr .bd
 σ:=bX m
 initialState:=f5 m m.initialState
 m:=bN m
def ch (aH:∀ k,Z9 (m.Γ k)) (input:Z9 (Z5 (A m))) (buffer:Z9 (A m))
  (archive output:Z9 (Z5 (B m))):∀ k,Z9 (cF m k)
 | .inl k=>aH k
 | .inr .input=>input
 | .inr .buffer=>buffer
 | .inr .archive=>archive
 | .inr .output=>output
def cfg [Inhabited (A m)] [Z1 (B m)] (cJ:Z5 (a8 m)) (v:m.σ) (aH:∀ k,Z9 (m.Γ k))
  (input:Z9 (Z5 (A m))) (buffer:Z9 (A m)) (archive output:Z9 (Z5 (B m))):
  (ai m).Cfg:=⟨cJ,f5 m v,ch m aH input buffer archive output⟩
lemma iK (s:∀ k,Z9 (m.Γ k)) (x b a y) (k:m.K) (w:Z9 (m.Γ k)):
  Function.update (ch m s x b a y) (.inl k) w=ch m (Function.update s k w) x b a y:=by
 funext i
 cases i with
 | inl j=>
  by_cases h:j=k
  ·subst j;simp [ch,Function.update]
  ·simp [Function.update,ch,h]
 | inr j=>cases j<;>simp [ch,Function.update]
end
end ae.aD
namespace ae.aD
open Turing TM2 StateTransition
variable (m:FinTM2) [Inhabited (A m)] [Z1 (B m)]
def ek (input:Z9 (Z5 (A m))) (archive:Z9 (Z5 (B m))) (c:m.Cfg):(ai m).Cfg:=
 cfg m (some (c.l.elim (.inr .co) Sum.inl)) c.var c.stk input [] archive []
lemma p6 (x:Z9 (Z5 (A m))) (a:Z9 (Z5 (B m))) (cmd:m.Stmt)
  (v:m.σ) (s:∀ k,Z9 (m.Γ k)):
  TM2.stepAux (fi m cmd) (f5 m v) (ch m s x [] a [])=ek m x a (TM2.stepAux cmd v s):=by
 induction cmd generalizing v s with
 | push k f q ih=>
  exact (congrArg (TM2.stepAux (fi m q) (f5 m v)) (iK m s x [] a [] k (f v::s k))).trans (ih _ _)
 | pop k f q ih=>
  exact (congrArg (TM2.stepAux (fi m q) (f5 m (f v (s k).head?))) (iK m s x [] a [] k (s k).tail)).trans (ih _ _)
 | peek k f q ih=>
  exact ih _ _
 | load f q ih=>exact ih _ _
 | branch f p q ip iq=>
  cases e:f v<;>simp [fi,TM2.stepAux,f5,e]
  ·exact iq _ _
  ·exact ip _ _
 | goto | halt=>rfl
lemma uw (x:Z9 (Z5 (A m))) (a:Z9 (Z5 (B m))) (c d:m.Cfg) (h:m.step c=some d):
  (ai m).step (ek m x a c)=some (ek m x a d):=by
 obtain ⟨l,v,s⟩:=c
 cases l with
 | none=>cases h
 | some l=>
  change some (TM2.stepAux (m.m l) v s)=some d at h
  cases h
  exact congrArg some (p6 m x a _ v s)
def oz {X Y:Type} {f:X→ Z5 X} {g:Y→ Z5 Y} (tr:X→ Y)
  (one:∀ x y,f x=some y→ g (tr x)=some (tr y)) {x y:X} {n:ℕ}
  (h:Z3 f x (some y) n):Z3 g (tr x) (some (tr y)) n:=by
 have aux (k:ℕ) (u v:X) (e:(flip Option.bind f)^[k] (some u)=some v):
   (flip Option.bind g)^[k] (some (tr u))=some (tr v):=by
  induction k generalizing u v with
  | zero=>exact congrArg (Option.map tr) e
  | succ k ih=>
   rw [Function.iterate_succ_apply] at e ⊢
   change (flip Option.bind f)^[k] (f u)=some v at e
   change (flip Option.bind g)^[k] (g (tr u))=some (tr v)
   cases z:f u with
   | none=>
    rw [z] at e
    have nil:(flip Option.bind f)^[k] none=none:=by
     clear ih e
     induction k with
     | zero=>rfl
     | succ k hi=>rw [Function.iterate_succ_apply];exact hi
    rw [nil] at e
    cases e
   | some u'=>
    rw [one u u' z]
    exact ih u' v (by rwa [z] at e)
 exact ⟨⟨h.steps,aux _ _ _ h.evals_in_steps⟩,h.steps_le_m⟩
def it (x:Z9 (Z5 (A m))) (a:Z9 (Z5 (B m))) (aO:Z9 (A m)) (out:Z9 (B m)) (n:ℕ)
  (h:Z8 m aO (some out) n):
  Z3 (ai m).step (ek m x a (initList m aO)) (some (ek m x a (haltList m out))) n:=
 oz (ek m x a) (uw m x a) h
end ae.aD
namespace ae.aD
open Turing TM2 StateTransition
variable (m:FinTM2) [Inhabited (A m)] [Z1 (B m)]
def da:∀ k,Z9 (m.Γ k):=fun _=>[]
def aK (k:m.K) (w:Z9 (m.Γ k)):=Function.update (da m) k w
omit [Inhabited (A m)] [Z1 (B m)] in
lemma dS (k:m.K) (w:Z9 (m.Γ k)):aK m k w k=w:=Function.update_self ..
omit [Inhabited (A m)] [Z1 (B m)] in
lemma gv (k:m.K):aK m k []=da m:=by
 funext j;by_cases e:j=k
 ·subst j;simp [aK,Function.update,da]
 ·simp [aK,Function.update,e,da]
omit [Inhabited (A m)] [Z1 (B m)] in
lemma nD (r:∀ k,Z9 (m.Γ k)) (x b a y) (buf:Z9 (A m)):
  Function.update (ch m r x b a y) (.inr .buffer) buf=ch m r x buf a y:=by
 funext i;rcases i with k | t
 ·rfl
 ·cases t<;>rfl
omit [Inhabited (A m)] [Z1 (B m)] in
lemma lK (r:∀ k,Z9 (m.Γ k)) (x b a y) (acc:Z9 (Z5 (B m))):
  Function.update (ch m r x b a y) (.inr .archive) acc=ch m r x b acc y:=by
 funext i;rcases i with k | t
 ·rfl
 ·cases t<;>rfl
def dT (x:Z9 (Z5 (A m))) (b:Z9 (A m)) (a:Z9 (Z5 (B m))):=
 cfg m (some (.inr .bd)) m.initialState (da m) x b a []
def eo (x:Z9 (Z5 (A m))) (b w:Z9 (A m)) (a:Z9 (Z5 (B m))):=
 cfg m (some (.inr .loadRecord)) m.initialState (aK m m.k₀ w) x b a []
def i6 (x:Z9 (Z5 (A m))) (w:Z9 (B m)) (a:Z9 (Z5 (B m))):=
 cfg m (some (.inr .co)) m.initialState (aK m m.k₁ w) x [] a []
def jY (a y:Z9 (Z5 (B m))):=
 cfg m (some (.inr .reverseOutput)) m.initialState (da m) [] [] a y
lemma cfg_ext {c d:(ai m).Cfg} (bY:c.l=d.l) (memory:c.var=d.var)
  (tapes:∀ k,c.stk k=d.stk k):c=d:=by
 cases c;cases d;congr;exact funext tapes
lemma m8 (s:A m) (x:Z9 (Z5 (A m))) (b:Z9 (A m)) (a:Z9 (Z5 (B m))):
  (ai m).step (dT m (some s::x) b a)=some (dT m x (s::b) a):=by
 apply congrArg some;refine cfg_ext m ?_ ?_ ?_<;>try rfl
 rintro (k | t)
 ·rfl
 ·cases t<;>rfl
lemma s7 (x:Z9 (Z5 (A m))) (b:Z9 (A m)) (a:Z9 (Z5 (B m))):
  (ai m).step (dT m (none::x) b a)=some (eo m x b [] a):=by
 unfold eo
 rw [gv]
 apply congrArg some;refine cfg_ext m ?_ ?_ ?_<;>try rfl
 rintro (k | t)
 ·rfl
 ·cases t<;>rfl
lemma Az (a:Z9 (Z5 (B m))):
  (ai m).step (dT m [] [] a)=some (jY m a []):=by
 apply congrArg some;refine cfg_ext m ?_ ?_ ?_<;>try rfl
 rintro (k | t)
 ·rfl
 ·cases t<;>rfl
lemma mr (s:A m) (x:Z9 (Z5 (A m))) (b w:Z9 (A m)) (a:Z9 (Z5 (B m))):
  (ai m).step (eo m x (s::b) w a)=some (eo m x b (s::w) a):=by
 apply congrArg some;refine cfg_ext m ?_ ?_ ?_<;>try rfl
 intro k
 let r:=aK m m.k₀ w
 change (Function.update (Function.update (ch m r x (s::b) a []) (.inr .buffer) b)
  (.inl m.k₀) (s::r m.k₀)) k=ch m (aK m m.k₀ (s::w)) x b a [] k
 rw [nD,iK,show r m.k₀=w from dS ..]
 unfold r aK
 rw [Function.update_idem]
omit [Inhabited (A m)] [Z1 (B m)] in
lemma mj (w:Z9 (A m)):(initList m w).stk=aK m m.k₀ w:=by
 funext j;by_cases h:j=m.k₀
 ·subst j;simp [initList,aK,Function.update]
 ·simp [initList,aK,da,Function.update,h]
omit [Inhabited (A m)] [Z1 (B m)] in
lemma mg (w:Z9 (B m)):(haltList m w).stk=aK m m.k₁ w:=by
 funext j;by_cases h:j=m.k₁
 ·subst j;simp [haltList,aK,Function.update]
 ·simp [haltList,aK,da,Function.update,h]
lemma mq (x:Z9 (Z5 (A m))) (w:Z9 (A m)) (a:Z9 (Z5 (B m))):
  (ai m).step (eo m x [] w a)=some (ek m x a (initList m w)):=by
 unfold ek
 rw [mj]
 apply congrArg some;refine cfg_ext m ?_ ?_ ?_<;>try rfl
 rintro (j | t)
 ·rfl
 ·cases t<;>rfl
lemma sW (x:Z9 (Z5 (A m))) (w:Z9 (B m)) (a:Z9 (Z5 (B m))):
  ek m x a (haltList m w)=i6 m x w a:=by unfold ek i6;rw [mg];rfl
lemma uZ (s:B m) (x:Z9 (Z5 (A m))) (w:Z9 (B m)) (a:Z9 (Z5 (B m))):
  (ai m).step (i6 m x (s::w) a)=some (i6 m x w (some s::a)):=by
 let r:=aK m m.k₁ (s::w)
 have top:ch m r x [] a [] (.inl m.k₁)=s::w:=dS ..
 change some (TM2.stepAux (bN m (.inr .co)) (f5 m m.initialState) (ch m r x [] a []))=_
 simp only [bN,TM2.stepAux,top,aJ]
 apply congrArg some
 refine cfg_ext m ?_ ?_ ?_<;>try rfl
 intro k
 change (Function.update (Function.update (ch m r x [] a []) (.inl m.k₁) w)
  (.inr .archive) (some s::a)) k=ch m (aK m m.k₁ w) x [] (some s::a) [] k
 rw [iK,lK]
 unfold r aK
 rw [Function.update_idem]
lemma uY (x:Z9 (Z5 (A m))) (a:Z9 (Z5 (B m))):
  (ai m).step (i6 m x [] a)=some (dT m x [] (none::a)):=by
 unfold i6
 rw [gv]
 apply congrArg some;refine cfg_ext m ?_ ?_ ?_<;>try rfl
 intro k
 change (Function.update (Function.update (ch m (da m) x [] a []) (.inl m.k₁) [])
  (.inr .archive) (none::a)) k=ch m (da m) x [] (none::a) [] k
 rw [iK,lK,show Function.update (da m) m.k₁ []=da m from gv ..]
lemma nX (s:Z5 (B m)) (a y:Z9 (Z5 (B m))):
  (ai m).step (jY m (s::a) y)=some (jY m a (s::y)):=by
 apply congrArg some;refine cfg_ext m ?_ ?_ ?_<;>try rfl
 rintro (j | t)
 ·rfl
 ·cases t<;>rfl
lemma nW (y:Z9 (Z5 (B m))):
  (ai m).step (jY m [] y)=some (haltList (ai m) y):=by
 apply congrArg some;refine cfg_ext m ?_ ?_ ?_<;>try rfl
 rintro (j | t)
 ·rfl
 ·cases t<;>rfl
lemma start (x:Z9 (Z5 (A m))):initList (ai m) x=dT m x [] []:=by
 refine cfg_ext m ?_ ?_ ?_<;>try rfl
 rintro (j | t)
 ·rfl
 ·cases t<;>rfl
end ae.aD
namespace ae.aD
open Turing TM2 StateTransition
variable (m:FinTM2) [Inhabited (A m)] [Z1 (B m)]
def hJ (w:Z9 (A m)) (x:Z9 (Z5 (A m))) (b:Z9 (A m)) (a:Z9 (Z5 (B m))):
  Z3 (ai m).step (dT m (w.map some++none::x) b a)
   (some (eo m x (w.reverse++b) [] a)) (w.length+1):=by
 induction w generalizing b with
 | nil=>exact ar.bM (s7 m x b a)
 | cons s w ih=>
  simpa only [List.map_cons,List.cons_append,List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
   using ar.a5 (m8 m s (w.map some++none::x) b a) (ih (s::b))
def kY (b:Z9 (A m)) (x:Z9 (Z5 (A m))) (w:Z9 (A m)) (a:Z9 (Z5 (B m))):
  Z3 (ai m).step (eo m x b w a)
   (some (ek m x a (initList m (b.reverse++w)))) (b.length+1):=by
 induction b generalizing w with
 | nil=>exact ar.bM (mq m x w a)
 | cons s b ih=>
  simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
   using ar.a5 (mr m s x b w a) (ih (s::w))
def uW (w:Z9 (B m)) (x:Z9 (Z5 (A m))) (a:Z9 (Z5 (B m))):
  Z3 (ai m).step (i6 m x w a)
   (some (dT m x [] (none::(w.map some).reverse++a))) (w.length+1):=by
 induction w generalizing a with
 | nil=>exact ar.bM (uY m x a)
 | cons s w ih=>
  simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,List.length_cons]
   using ar.a5 (uZ m s x w a) (ih (some s::a))
def nV (a y:Z9 (Z5 (B m))):
  Z3 (ai m).step (jY m a y)
   (some (haltList (ai m) (a.reverse++y))) (a.length+1):=by
 induction a generalizing y with
 | nil=>exact ar.bM (nW m y)
 | cons s a ih=>
  simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
   using ar.a5 (nX m s a y) (ih (s::y))
def kn (inLen outLen bound:ℕ):=2*inLen+outLen+bound+3
def zW (w:Z9 (A m)) (v:Z9 (B m)) (k:ℕ) (runs:Z8 m w (some v) k)
  (x:Z9 (Z5 (A m))) (a:Z9 (Z5 (B m))):
  Z3 (ai m).step (dT m ((w.map some++[none])++x) [] a)
   (some (dT m x [] (((v.map some++[none]).reverse)++a))) (kn w.length v.length k):=by
 have s:=hJ m w x [] a
 simp only [List.append_nil] at s
 have l:=kY m w.reverse x [] a
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at l
 have t:=it m x a w v k runs
 rw [sW] at t
 have startCall:=EvalsToInTime.trans _ _ _ _ _ _ s l
 have called:=EvalsToInTime.trans _ _ _ _ _ _ startCall t
 have all:=EvalsToInTime.trans _ _ _ _ _ _ called (uW m v x a)
 have eq:kn w.length v.length k=v.length+1+(k+(w.length+1+(w.length+1))):=by unfold kn;omega
 rw [eq]
 simpa [List.append_assoc] using all
section
variable {D:Type} (input:D→ Z9 (A m)) (output:D→ Z9 (B m)) (bound:D→ℕ)
  (run:∀ z,Z8 m (input z) (some (output z)) (bound z))
def jx (ds:Z9 D):=(ds.map (fun z=>kn (input z).length (output z).length (bound z))).sum
include run in
def Ba (ds:Z9 D) (acc:Z9 (Z5 (B m))):
  Z3 (ai m).step (dT m (bR (ds.map input)) [] acc)
   (some (jY m ((bR (ds.map output)).reverse++acc) [])) (jx m input output bound ds+1):=by
 induction ds generalizing acc with
 | nil=>exact ar.bM (Az m acc)
 | cons d ds ih=>
  let fP:=zW m (input d) (output d) _ (run d) (bR (ds.map input)) acc
  have tail:=ih (((output d).map some++[none]).reverse++acc)
  have combine:=EvalsToInTime.trans _ _ _ _ _ _ fP tail
  simpa [bR,jx,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using combine
include run in
def gt (ds:Z9 D):
  Z8 (ai m) (bR (ds.map input)) (some (bR (ds.map output)))
   (jx m input output bound ds+(bR (ds.map output)).length+2):=by
 have s:=Ba m input output bound run ds []
 simp only [List.append_nil] at s
 have d:=nV m (bR (ds.map output)).reverse []
 simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at d
 have combine:=EvalsToInTime.trans _ _ _ _ _ _ s d
 rw [←start] at combine
 change Z3 _ _ (some _) _
 convert combine using 1;omega
end
end ae.aD
namespace ae.aD
open Turing StateTransition
def a9 {D A:Type} (bY:D→ Z9 A) (ds:Z9 D):=bR (ds.map bY)
lemma j1 {D A:Type} (bY:D→ Z9 A) (d:D) (ds:Z9 D):
  a9 bY (d::ds)=(bY d).map some++none::a9 bY ds:=by
 change (((bY d).map some++[none])++bR (ds.map bY))=_
 rw [List.append_assoc];rfl
lemma qZ {D A:Type} (bY:D→ Z9 A) (d:D) (ds:Z9 D):
  (a9 bY (d::ds)).length=(bY d).length+(a9 bY ds).length+1:=by
 simp [j1,Nat.add_assoc]
lemma vU {D A:Type} (bY:D→ Z9 A) (ds:Z9 D):ds.length≤(a9 bY ds).length:=by
 change _≤(bR _).length
 simp [yY]
lemma wk {D A:Type} (bY:D→ Z9 A) (ds:Z9 D) (d:D) (mem:d∈ds):
  (bY d).length≤(a9 bY ds).length:=by
 induction ds with
 | nil=>cases mem
 | cons a ds ih=>
  rw [qZ]
  rcases List.mem_cons.mp mem with rfl | inside
  ·omega
  ·have h:=ih inside;omega
lemma oF {D A B:Type} (bY:D→ Z9 A) (f:A→ B) (ds:Z9 D):
  (a9 bY ds).map (Option.map f)=a9 (fun d=>(bY d).map f) ds:=by
 induction ds with
 | nil=>rfl
 | cons d ds ih=>simp only [j1,List.map_append,List.map_cons,Option.map_none,List.map_map,ih];rfl
lemma mG (p:Z6 ℕ) {x y:ℕ} (h:x≤ y):p.eval x≤ p.eval y:=by
 rw [Polynomial.eval_eq_sum,Polynomial.eval_eq_sum]
 exact Finset.sum_le_sum (fun n _=>Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n))
def oE (p q:Z6 ℕ):Z6 ℕ:=Polynomial.X*(2*Polynomial.X+2*q+p+4)+2
section
variable {D:Type} (m:FinTM2) (input:D→ Z9 (A m)) (output:D→ Z9 (B m)) (time:D→ℕ)
lemma aq (ds:Z9 D) (n t b:ℕ)
  (inside:∀ d∈ds,(input d).length≤ n∧time d≤ t∧(output d).length≤ b):
  jx m input output time ds+(a9 output ds).length≤ ds.length*(2*n+2*b+t+4):=by
 induction ds with
 | nil=>simp [jx,a9,bR]
 | cons a ds ih=>
  have ha:=inside a (by simp)
  have rest:=ih (fun z hz=>inside z (List.mem_cons_of_mem _ hz))
  change kn _ _ _+jx m input output time ds+(a9 output (a::ds)).length≤_
  rw [qZ,List.length_cons,Nat.succ_mul]
  unfold kn
  omega
lemma yZ (ds:Z9 D) (p q:Z6 ℕ) (ht:∀ d,time d≤ p.eval (input d).length)
  (hy:∀ d,(output d).length≤ q.eval (input d).length):
  jx m input output time ds+(a9 output ds).length+2≤(oE p q).eval (a9 input ds).length:=by
 let n:=(a9 input ds).length
 have h (d:D) (hd:d∈ds):=wk input ds d hd
 have r:=aq m input output time ds n (p.eval n) (q.eval n)
  (fun d hd=>⟨h d hd,(ht d).trans (mG p (h d hd)),(hy d).trans (mG q (h d hd))⟩)
 have bound:=r.trans (Nat.mul_le_mul_right _ (vU input ds))
 simpa [oE,n] using Nat.add_le_add_right bound 2
end
def x7 {D E A' B':Type} [Inhabited A'] [Z1 B']
  {ea:D→ Z9 A'} {eb:E→ Z9 B'} {f:D→ E} (M:Z2 ea eb f)
  (q:Z6 ℕ) (outBound:∀ d,(eb (f d)).length≤ q.eval (ea d).length):
  Z2 (a9 ea) (a9 eb) (List.map f):=by
 letI:Inhabited (A M.tm):=⟨M.inputAlphabet.symm default⟩
 letI:Z1 (B M.tm):=Fintype.ofEquiv B' M.outputAlphabet.symm
 let inp (d:D):=(ea d).map M.inputAlphabet.invFun
 let out (d:D):=(eb (f d)).map M.outputAlphabet.invFun
 let time (d:D):=M.time.eval (ea d).length
 refine {tm:=ai M.tm,inputAlphabet:=M.inputAlphabet.optionCongr,outputAlphabet:=M.outputAlphabet.optionCongr,time:=oE M.time q,outputsFun:=?_}
 intro ds
 have r:=gt M.tm inp out time M.outputsFun ds
 have limit:=yZ M.tm inp out time ds M.time q (by intro d;simp [time,inp])
  (by intro d;simpa [out,inp] using outBound d)
 change Z8 (ai M.tm) ((a9 ea ds).map (Option.map M.inputAlphabet.invFun))
  (some ((a9 eb (ds.map f)).map (Option.map M.outputAlphabet.invFun))) _
 rw [oF,oF]
 have o:a9 (fun d=>(eb d).map M.outputAlphabet.invFun) (ds.map f)=a9 out ds:=by
  simp [a9,List.map_map,out,Function.comp_def]
 rw [o]
 have size:(a9 inp ds).length=(a9 ea ds).length:=by
  rw [←oF ea M.inputAlphabet.invFun ds,List.length_map]
 rw [size] at limit
 exact {r with steps_le_m:=r.steps_le_m.trans limit}
end ae.aD
namespace ae.bi
open Turing TM2 StateTransition
abbrev bn (A:Type):=A×Z4
def clear {A:Type} (a:A):bn A:=(a,false)
def du {A:Type} (a:A):bn A:=(a,true)
def fJ {A:Type} (pre:Z9 A):Z9 A→ Z9 (Z9 (bn A))
 | []=>[]
 | x::xs=>(pre.map clear++du x::xs.map clear)::fJ (pre++[x]) xs
def bA {A:Type} (xs:Z9 A):=fJ [] xs
lemma Aq {A:Type} (pre xs:Z9 A):
  (aD.bR (fJ pre xs)).length=xs.length*(pre.length+xs.length+1):=by
 induction xs generalizing pre with
 | nil=>simp [fJ,aD.bR]
 | cons x xs ih=>
  change (((pre.map clear++du x::xs.map clear).map some++[none])++aD.bR (fJ (pre++[x]) xs)).length=_
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,ih]
  ring
inductive dN | input | back | front | archive | output deriving DecidableEq
instance:Z1 dN:=⟨{.input,.back,.front,.archive,.output},fun k=>by cases k<;>decide⟩
inductive gU | start | load | e8 | bd | wipe | dR deriving DecidableEq
instance:Z1 gU:=⟨{.start,.load,.e8,.bd,.wipe,.dR},fun k=>by cases k<;>decide⟩
abbrev cF (A:Type):dN→ Type
 | .input=>A
 | .back | .front=>bn A
 | .archive | .output=>Z5 (bn A)
structure bX (A:Type) where
 dZ:Z4:=false
 aO:Z5 A:=none
 fr:Z5 (bn A):=none
 token:Z5 (Z5 (bn A)):=none
instance {A:Type} [Z1 A]:Z1 (bX A):=
 Fintype.ofEquiv (Z4×Z5 A×Z5 (bn A)×Z5 (Z5 (bn A)))
  ⟨fun p=>⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩,fun s=>(s.dZ,s.aO,s.fr,s.token),fun _=>rfl,fun _=>rfl⟩
abbrev cb (A:Type):=TM2.Stmt (cF A) gU (bX A)
def lR (A:Type) (b:Z4):bX A:={dZ:=b}
def aJ {A:Type} (l:gU) (f:bX A→ Z4:=fun _=>false):cb A:=
 .load (fun s=>lR A (f s)) (.goto (fun _=>l))
def jw {A:Type}:cb A:=.load (fun _=>lR A false) .halt
def bN (A:Type) [Inhabited A]:gU→ cb A
 | .start=>.pop .input (fun s x=>{s with aO:=x})
  (.branch (fun s=>s.aO.isSome) (.push .back (fun s=>du (s.aO.getD default)) (aJ .load)) jw)
 | .load=>.pop .input (fun s x=>{s with aO:=x})
  (.branch (fun s=>s.aO.isSome) (.push .back (fun s=>clear (s.aO.getD default)) (aJ .load)) (aJ .e8))
 | .e8=>.pop .back (fun s t=>{s with fr:=t})
  (.branch (fun s=>s.fr.isSome) (.push .front (fun s=>s.fr.getD default) (aJ .e8)) (aJ .bd))
 | .bd=>.pop .front (fun s t=>{s with fr:=t})
  (.branch (fun s=>s.fr.isSome)
   (.push .archive (fun s=>s.fr)
    (.push .back (fun s=>((s.fr.getD default).1,s.dZ))
     (aJ .bd (fun s=>(s.fr.getD default).2))))
   (.push .archive (fun _=>none) (.branch bX.dZ (aJ .wipe) (aJ .e8))))
 | .wipe=>.pop .back (fun s t=>{s with fr:=t})
  (.branch (fun s=>s.fr.isSome) (aJ .wipe) (aJ .dR))
 | .dR=>.pop .archive (fun s t=>{s with token:=t})
  (.branch (fun s=>s.token.isSome) (.push .output (fun s=>s.token.join) (aJ .dR)) jw)
abbrev ai (A:Type) [Z1 A] [Inhabited A]:FinTM2 where
 K:=dN
 k₀:=.input
 k₁:=.output
 Γ:=cF A
 Γk₀Fin:=inferInstanceAs (Z1 A)
 Λ:=gU
 main:=.start
 σ:=bX A
 initialState:=lR A false
 m:=bN A
section
variable {A:Type} [Z1 A] [Inhabited A]
def cfg (l:Z5 gU) (flag:Z4) (input:Z9 A) (back front:Z9 (bn A))
  (archive output:Z9 (Z5 (bn A))):(ai A).Cfg:=
 ⟨l,lR A flag,fun k=>match k with
  | .input=>input | .back=>back | .front=>front | .archive=>archive | .output=>output⟩
lemma cfg_ext {u v:(ai A).Cfg} (l:u.l=v.l) (s:u.var=v.var) (h:∀ k,u.stk k=v.stk k):u=v:=by
 cases u;cases v;congr;exact funext h
lemma A2:(ai A).step (cfg (some .start) false [] [] [] [] [])=
  some (cfg none false [] [] [] [] []):=by
 apply congrArg some;refine cfg_ext rfl rfl ?_;intro k;cases k<;>rfl
lemma A3 (a:A) (xs:Z9 A):(ai A).step (cfg (some .start) false (a::xs) [] [] [] [])=
  some (cfg (some .load) false xs [du a] [] [] []):=by
 apply congrArg some;refine cfg_ext rfl rfl ?_;intro k;cases k<;>rfl
lemma mr (a:A) (xs:Z9 A) (b):(ai A).step (cfg (some .load) false (a::xs) b [] [] [])=
  some (cfg (some .load) false xs (clear a::b) [] [] []):=by
 apply congrArg some;refine cfg_ext rfl rfl ?_;intro k;cases k<;>rfl
lemma mq (b:Z9 (bn A)):(ai A).step (cfg (some .load) false [] b [] [] [])=
  some (cfg (some .e8) false [] b [] [] []):=by
 apply congrArg some;refine cfg_ext rfl rfl ?_;intro k;cases k<;>rfl
lemma z5 (m:bn A) (b f t):(ai A).step (cfg (some .e8) false [] (m::b) f t [])=
  some (cfg (some .e8) false [] b (m::f) t []):=by
 apply congrArg some;refine cfg_ext rfl rfl ?_;intro k;cases k<;>rfl
lemma z4 (f:Z9 (bn A)) (t):(ai A).step (cfg (some .e8) false [] [] f t [])=
  some (cfg (some .bd) false [] [] f t []):=by
 apply congrArg some;refine cfg_ext rfl rfl ?_;intro k;cases k<;>rfl
lemma m8 (flag:Z4) (m:bn A) (b f t):(ai A).step (cfg (some .bd) flag [] b (m::f) t [])=
  some (cfg (some .bd) m.2 [] ((m.1,flag)::b) f (some m::t) []):=by
 apply congrArg some;refine cfg_ext rfl rfl ?_;intro k;cases k<;>rfl
lemma Ak (b:Z9 (bn A)) (t):(ai A).step (cfg (some .bd) false [] b [] t [])=
  some (cfg (some .e8) false [] b [] (none::t) []):=by
 apply congrArg some;refine cfg_ext rfl rfl ?_;intro k;cases k<;>rfl
lemma xO (b:Z9 (bn A)) (t):(ai A).step (cfg (some .bd) true [] b [] t [])=
  some (cfg (some .wipe) false [] b [] (none::t) []):=by
 apply congrArg some;refine cfg_ext rfl rfl ?_;intro k;cases k<;>rfl
lemma BX (m:bn A) (b t):(ai A).step (cfg (some .wipe) false [] (m::b) [] t [])=
  some (cfg (some .wipe) false [] b [] t []):=by
 apply congrArg some;refine cfg_ext rfl rfl ?_;intro k;cases k<;>rfl
lemma BW (t:Z9 (Z5 (bn A))):(ai A).step (cfg (some .wipe) false [] [] [] t [])=
  some (cfg (some .dR) false [] [] [] t []):=by
 apply congrArg some;refine cfg_ext rfl rfl ?_;intro k;cases k<;>rfl
lemma nX (m:Z5 (bn A)) (t o):(ai A).step (cfg (some .dR) false [] [] [] (m::t) o)=
  some (cfg (some .dR) false [] [] [] t (m::o)):=by
 apply congrArg some;refine cfg_ext rfl rfl ?_;intro k;cases k<;>rfl
lemma nW (o:Z9 (Z5 (bn A))):(ai A).step (cfg (some .dR) false [] [] [] [] o)=
  some (cfg none false [] [] [] [] o):=by
 apply congrArg some;refine cfg_ext rfl rfl ?_;intro k;cases k<;>rfl
end
end ae.bi
namespace ae.bi
open StateTransition Turing
variable {A:Type} [Z1 A] [Inhabited A]
def kY (xs:Z9 A) (b:Z9 (bn A)):
  Z3 (ai A).step (cfg (some .load) false xs b [] [] [])
   (some (cfg (some .e8) false [] ((xs.map clear).reverse++b) [] [] [])) (xs.length+1):=by
 induction xs generalizing b with
 | nil=>exact ar.bM (mq b)
 | cons a xs ih=>
  simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
   using ar.a5 (mr a xs b) (ih (clear a::b))
def sV (b f:Z9 (bn A)) (t:Z9 (Z5 (bn A))):
  Z3 (ai A).step (cfg (some .e8) false [] b f t [])
   (some (cfg (some .bd) false [] [] (b.reverse++f) t [])) (b.length+1):=by
 induction b generalizing f with
 | nil=>exact ar.bM (z4 f t)
 | cons a b ih=>
  simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
   using ar.a5 (z5 a b f t) (ih (a::f))
def f6 (dZ:Z4):Z9 (bn A)→ Z9 (bn A)
 | []=>[]
 | a::xs=>(a.1,dZ)::f6 a.2 xs
def jd (dZ:Z4):Z9 (bn A)→ Z4
 | []=>dZ
 | a::xs=>jd a.2 xs
def hJ (flag:Z4) (f b:Z9 (bn A)) (t:Z9 (Z5 (bn A))):
  Z3 (ai A).step (cfg (some .bd) flag [] b f t [])
   (some (cfg (some (if jd flag f then .wipe else .e8)) false []
    ((f6 flag f).reverse++b) [] (none::(f.map some).reverse++t) [])) (f.length+1):=by
 induction f generalizing flag b t with
 | nil=>cases flag with
  | false=>exact ar.bM (Ak b t)
  | true=>exact ar.bM (xO b t)
 | cons a f ih=>
  have shifted:(f6 flag (a::f)).reverse++b=
    (f6 a.2 f).reverse++((a.1,flag)::b):=by simp [f6,List.append_assoc]
  have archived:(none::((a::f).map some).reverse)++t=
    (none::(f.map some).reverse)++some a::t:=by simp [List.append_assoc]
  rw [shifted,archived]
  exact ar.a5 (m8 flag a b f t) (ih a.2 ((a.1,flag)::b) (some a::t))
def BV (b:Z9 (bn A)) (t:Z9 (Z5 (bn A))):
  Z3 (ai A).step (cfg (some .wipe) false [] b [] t [])
   (some (cfg (some .dR) false [] [] [] t [])) (b.length+1):=by
 induction b with
 | nil=>exact ar.bM (BW t)
 | cons a b ih=>exact ar.a5 (BX a b t) ih
def nV (t o:Z9 (Z5 (bn A))):
  Z3 (ai A).step (cfg (some .dR) false [] [] [] t o)
   (some (cfg none false [] [] [] [] (t.reverse++o))) (t.length+1):=by
 induction t generalizing o with
 | nil=>exact ar.bM (nW o)
 | cons a t ih=>
  simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
   using ar.a5 (nX a t o) (ih (a::o))
end ae.bi
namespace ae.bi
open StateTransition Turing
def ce {A:Type} (pre:Z9 A) (x:A) (xs:Z9 A):=
 pre.map clear++du x::xs.map clear
lemma yd {A:Type} (pre:Z9 A) (x:A) (xs:Z9 A):
  (ce pre x xs).length=pre.length+xs.length+1:=by simp [ce];omega
lemma AN {A:Type} (xs:Z9 A):f6 false (xs.map clear)=xs.map clear:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>exact congrArg (clear x::·) ih
lemma Bl {A:Type} (xs:Z9 A):jd false (xs.map clear)=false:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>exact ih
lemma AP {A:Type} (pre:Z9 A) (x:A):
  f6 false (ce pre x [])=(pre++[x]).map clear:=by
 induction pre with
 | nil=>rfl
 | cons p pre ih=>exact congrArg (clear p::·) ih
lemma wK {A:Type} (pre:Z9 A) (x:A):jd false (ce pre x [])=true:=by
 induction pre with
 | nil=>rfl
 | cons p pre ih=>exact ih
lemma AQ {A:Type} (pre:Z9 A) (x y:A) (xs:Z9 A):
  f6 false (ce pre x (y::xs))=ce (pre++[x]) y xs:=by
 induction pre with
 | nil=>exact congrArg (fun ys=>clear x::du y::ys) (AN xs)
 | cons p pre ih=>exact congrArg (clear p::·) ih
lemma wL {A:Type} (pre:Z9 A) (x y:A) (xs:Z9 A):jd false (ce pre x (y::xs))=false:=by
 induction pre with
 | nil=>exact Bl xs
 | cons p pre ih=>exact ih
def fP {A:Type} (m:Z9 (bn A)):=m.map some++[none]
lemma tf {A:Type} (m:Z9 (bn A)) (t:Z9 (Z5 (bn A))):
  none::(m.map some).reverse++t=(fP m).reverse++t:=by simp [fP]
def jV (size pe:ℕ):=2*(size+1)*pe
variable {A:Type} [Z1 A] [Inhabited A]
def An (pre:Z9 A) (x:A) (xs:Z9 A) (t:Z9 (Z5 (bn A))):
  Z3 (ai A).step (cfg (some .bd) false [] [] (ce pre x xs) t [])
   (some (cfg (some .dR) false [] [] [] ((aD.bR (fJ pre (x::xs))).reverse++t) []))
   (jV (pre.length+xs.length+1) (xs.length+1)):=by
 induction xs generalizing pre x t with
 | nil=>
  let m:=ce pre x []
  have s:=hJ false m [] t
  rw [show jd false m=true from wK _ _,if_pos rfl,List.append_nil,tf] at s
  have w:=BV (f6 false m).reverse ((fP m).reverse++t)
  have bD:=EvalsToInTime.trans _ _ _ _ _ _ s w
  have l:(f6 false m).length=pre.length+1:=by rw [show f6 false m=_ from AP pre x];simp
  have n:m.length=pre.length+1:=by simp [m,ce]
  rw [List.length_reverse,l,n] at bD
  simpa [jV,fJ,aD.bR,fP,m,ce,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,two_mul] using bD
 | cons y xs ih=>
  let m:=ce pre x (y::xs)
  let newRow:=ce (pre++[x]) y xs
  have s:=hJ false m [] t
  rw [show jd false m=false from wL _ _ _ _,if_neg (by decide:false≠true),List.append_nil,tf,
   show f6 false m=newRow from AQ _ _ _ _] at s
  have r:=sV newRow.reverse [] ((fP m).reverse++t)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at r
  have sr:=EvalsToInTime.trans _ _ _ _ _ _ s r
  have tail:=ih (pre++[x]) y ((fP m).reverse++t)
  have result:=EvalsToInTime.trans _ _ _ _ _ _ sr tail
  have eq:(aD.bR (fJ pre (x::y::xs))).reverse++t=
    (aD.bR (fJ (pre++[x]) (y::xs))).reverse++((fP m).reverse++t):=by
   change (fP m++aD.bR (fJ (pre++[x]) (y::xs))).reverse++t=_
   rw [List.reverse_append,List.append_assoc]
  rw [eq]
  have gC:jV (pre.length+(y::xs).length+1) ((y::xs).length+1)=
    jV ((pre++[x]).length+xs.length+1) (xs.length+1)+(newRow.length+1+(m.length+1)):=by
   simp only [jV,m,newRow,yd,List.length_append,List.length_cons,List.length_nil]
   ring
  rw [gC]
  exact result
end ae.bi
namespace ae.bi
open Turing StateTransition
lemma xv {A:Type} [Z1 A] [Inhabited A] (xs:Z9 A):
  initList (ai A) xs=cfg (some .start) false xs [] [] [] []:=by
 refine cfg_ext rfl rfl ?_
 intro k;cases k<;>rfl
lemma xc {A:Type} [Z1 A] [Inhabited A] (o:Z9 (Z5 (bn A))):
  haltList (ai A) o=cfg none false [] [] [] [] o:=by
 refine cfg_ext rfl rfl ?_
 intro k;cases k<;>rfl
def lN (n:ℕ):=(3*n+2)*(n+1)+1
def gt {A:Type} [Z1 A] [Inhabited A] (xs:Z9 A):
  Z8 (ai A) xs (some (aD.bR (bA xs))) (lN xs.length):=by
 change Z3 (ai A).step (initList (ai A) xs) (some (haltList (ai A) (aD.bR (bA xs)))) _
 rw [xv,xc]
 cases xs with
 | nil=>
  have h:=ar.bM (A2 (A:=A))
  exact {h with steps_le_m:=h.steps_le_m.trans (by decide:1≤ lN 0)}
 | cons x xs=>
  let firstRow:=ce [] x xs
  have l:=ar.a5 (A3 x xs) (kY xs [du x])
  have back:(xs.map clear).reverse++[du x]=firstRow.reverse:=by simp [firstRow,ce]
  rw [back] at l
  have r:=sV firstRow.reverse [] []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at r
  have prefixRun:=EvalsToInTime.trans _ _ _ _ _ _ l r
  let cG:=aD.bR (fJ [] (x::xs))
  have main:=An [] x xs []
  simp only [List.append_nil,List.length_nil,Nat.zero_add] at main
  have toArchive:=EvalsToInTime.trans _ _ _ _ _ _ prefixRun main
  have last:=nV cG.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at last
  have complete:=EvalsToInTime.trans _ _ _ _ _ _ toArchive last
  have n:firstRow.length=xs.length+1:=by simp [firstRow,ce]
  have b:cG.length=(xs.length+1)*(xs.length+1+1):=by
   simp [cG,Aq]
  change Z3 _ _ (some (cfg none false [] [] [] [] cG)) _
  convert complete using 1
  simp only [lN,jV,n,b,List.length_cons]
  ring
def c2 (A:Type) [Z1 A] [Inhabited A]:
  Z2 id aD.bR (@bA A) where
 tm:=ai A
 inputAlphabet:=Equiv.refl _
 outputAlphabet:=Equiv.refl _
 time:=(3*Polynomial.X+2)*(Polynomial.X+1)+1
 outputsFun:=by
  intro xs
  simpa [lN] using gt xs
end ae.bi
namespace ae.bi
def point {A:Type}:Z9 A→ℕ→ Z9 (bn A)
 | [],_=>[]
 | x::xs,0=>du x::xs.map clear
 | x::xs,n+1=>clear x::point xs n
lemma Ao {A:Type} (pre xs:Z9 A):
  fJ pre xs=(List.range xs.length).map (fun i=>pre.map clear++point xs i):=by
 induction xs generalizing pre with
 | nil=>rfl
 | cons x xs ih=>
  rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
  change (pre.map clear++du x::xs.map clear)::fJ (pre++[x]) xs=_
  rw [ih]
  congr 1
  apply List.map_congr_left
  intro n _
  simp [point,List.append_assoc]
lemma Ap {A:Type} (xs:Z9 A):bA xs=(List.finRange xs.length).map (fun i=>point xs i.val):=by
 rw [bA,Ao]
 simp only [List.map_nil,List.nil_append]
 apply List.ext_getElem
 ·simp
 ·intro i hi hj;simp
end ae.bi
namespace ae.eu
open Turing TM2 StateTransition aD
def hh {X:Type} (w:Z9 X) (n:ℕ):=w.map some++List.replicate n none
section
variable (m:FinTM2) [Inhabited (A m)] [Z1 (B m)] (again:B m≃ A m)
def bN:a8 m→ cb m
 | .inl l=>fi m (m.m l)
 | .inr .bd=>aD.bN m (.inr .bd)
 | .inr .loadRecord=>aD.bN m (.inr .loadRecord)
 | .inr .co=>
  .peek (.inr .input) (fun s x=>{s with readInput:=x})
   (.branch (fun s=>s.readInput.isSome)
    (.pop (.inl m.k₁) (fun s b=>{s with readB:=b})
     (.branch (fun s=>s.readB.isSome)
      (.push (.inr .buffer) (fun s=>again (s.readB.getD (again.symm default))) (aJ m (.inr .co)))
      (.pop (.inr .input) (fun s _=>s) (aJ m (.inr .loadRecord)))))
    (.load (fun _=>f5 m m.initialState) .halt))
 | .inr .reverseOutput=>
  .pop (.inr .buffer) (fun s b=>{s with readA:=b})
   (.branch (fun s=>s.readA.isSome)
    (.push (.inl m.k₁) (fun s=>again.symm (s.readA.getD default)) (aJ m (.inr .reverseOutput)))
    (.load (fun _=>f5 m m.initialState) .halt))
abbrev ai:FinTM2:={aD.ai m with k₁:=.inl m.k₁,m:=bN m again}
def hI (x:Z9 (Z5 (A m))) (w:Z9 (B m)) (acc:Z9 (A m)):=
 cfg m (some (.inr .co)) m.initialState (aK m m.k₁ w) x acc [] []
def jS (b:Z9 (A m)) (w:Z9 (B m)):=
 cfg m (some (.inr .reverseOutput)) m.initialState (aK m m.k₁ w) [] b [] []
lemma start (x:Z9 (Z5 (A m))):initList (ai m again) x=dT m x [] []:=by
 apply cfg_ext m<;>try rfl
 rintro (k | t)
 ·rfl
 ·cases t<;>rfl
lemma dw (w:Z9 (B m)):cfg m none m.initialState (aK m m.k₁ w) [] [] [] []=
  haltList (ai m again) w:=by
 apply cfg_ext m<;>try rfl
 rintro (k | t)
 ·by_cases h:k=m.k₁
  ·subst k;simp [cfg,ch,aK,haltList,Function.update]
  ·simp [cfg,ch,aK,haltList,Function.update,h,da]
 ·cases t<;>rfl
lemma AD (a:A m) (x:Z9 (Z5 (A m))) (b:Z9 (A m)):
  (ai m again).step (dT m (some a::x) b [])=some (dT m x (a::b) []):=aD.m8 m a x b []
lemma AE (x:Z9 (Z5 (A m))) (b:Z9 (A m)):
  (ai m again).step (dT m (none::x) b [])=some (eo m x b [] []):=aD.s7 m x b []
lemma AA (b:Z9 (A m)):(ai m again).step (dT m [] b [])=some (jS m b []):=by
 unfold jS
 rw [gv]
 apply congrArg some;apply cfg_ext m<;>try rfl
 rintro (k | t)
 ·rfl
 ·cases t<;>rfl
lemma x2 (a:A m) (x:Z9 (Z5 (A m))) (b w:Z9 (A m)):
  (ai m again).step (eo m x (a::b) w [])=some (eo m x b (a::w) []):=aD.mr m a x b w []
lemma ua (x:Z9 (Z5 (A m))) (w:Z9 (A m)):
  (ai m again).step (eo m x [] w [])=some (ek m x [] (initList m w)):=aD.mq m x w []
lemma xx (x:Z9 (Z5 (A m))) (u v:m.Cfg) (h:m.step u=some v):
  (ai m again).step (ek m x [] u)=some (ek m x [] v):=by
 obtain ⟨l,s,stk⟩:=u
 cases l with
 | none=>cases h
 | some l=>
  change some (TM2.stepAux (m.m l) s stk)=some v at h
  cases h
  exact congrArg some (aD.p6 m x [] _ s stk)
def it (x:Z9 (Z5 (A m))) (w:Z9 (A m)) (v:Z9 (B m)) (t:ℕ)
  (ok:Z8 m w (some v) t):
  Z3 (ai m again).step (ek m x [] (initList m w)) (some (hI m x v [])) t:=by
 have h:=aD.oz (ek m x []) (xx m again x) ok
 rw [aD.sW] at h
 exact h
end
end ae.eu
namespace ae.eu
open Turing TM2 StateTransition aD
variable (m:FinTM2) [Inhabited (A m)] [Z1 (B m)] (again:B m≃ A m)
lemma yw (a:B m) (x:Z9 (Z5 (A m))) (out:Z9 (B m)) (acc:Z9 (A m)):
  (ai m again).step (hI m (none::x) (a::out) acc)=some (hI m (none::x) out (again a::acc)):=by
 let r:=aK m m.k₁ (a::out)
 have top:ch m r (none::x) acc [] [] (.inl m.k₁)=a::out:=dS ..
 change some (TM2.stepAux (bN m again (.inr .co)) (f5 m m.initialState) (ch m r (none::x) acc [] []))=_
 have inp:ch m r (none::x) acc [] [] (.inr .input)=none::x:=rfl
 simp only [bN,TM2.stepAux,inp,top,aJ]
 apply congrArg some
 refine cfg_ext m ?_ ?_ ?_<;>try rfl
 intro k
 change (Function.update (Function.update (ch m r (none::x) acc [] []) (.inl m.k₁) out)
  (.inr .buffer) (again a::acc)) k=ch m (aK m m.k₁ out) (none::x) (again a::acc) [] [] k
 rw [iK,nD]
 unfold r aK
 rw [Function.update_idem]
lemma yB (x:Z9 (Z5 (A m))) (acc:Z9 (A m)):
  (ai m again).step (hI m (none::x) [] acc)=some (eo m x acc [] []):=by
 unfold hI eo
 rw [gv,gv]
 apply congrArg some;apply cfg_ext m<;>try rfl
 intro k
 change (Function.update (Function.update (ch m (da m) (none::x) acc [] []) (.inl m.k₁) [])
  (.inr .input) x) k=ch m (da m) x acc [] [] k
 rw [iK]
 have empty:Function.update (da m) m.k₁ []=da m:=gv m m.k₁
 rw [empty]
 rcases k with k | t
 ·rfl
 ·cases t<;>rfl
lemma wH (out:Z9 (B m)):
  (ai m again).step (hI m [] out [])=some (haltList (ai m again) out):=by
 rw [←dw m again]
 rfl
lemma vJ (a:A m) (b:Z9 (A m)) (out:Z9 (B m)):
  (ai m again).step (jS m (a::b) out)=some (jS m b (again.symm a::out)):=by
 apply congrArg some;refine cfg_ext m ?_ ?_ ?_<;>try rfl
 intro k
 let r:=aK m m.k₁ out
 change (Function.update (Function.update (ch m r [] (a::b) [] []) (.inr .buffer) b)
  (.inl m.k₁) (again.symm a::r m.k₁)) k=ch m (aK m m.k₁ (again.symm a::out)) [] b [] [] k
 rw [nD,iK,show r m.k₁=out from dS ..]
 unfold r aK
 rw [Function.update_idem]
lemma vH (out:Z9 (B m)):
  (ai m again).step (jS m [] out)=some (haltList (ai m again) out):=by
 rw [←dw m again]
 apply congrArg some;apply cfg_ext m<;>try rfl
 rintro (k | t)
 ·rfl
 ·cases t<;>rfl
def hJ (w:Z9 (A m)) (suffix:Z9 (Z5 (A m))) (acc:Z9 (A m)):
  Z3 (ai m again).step (dT m (w.map some++suffix) acc [])
   (some (dT m suffix (w.reverse++acc) [])) w.length:=by
 induction w generalizing acc with
 | nil=>exact EvalsToInTime.refl _ _
 | cons a w ih=>
  simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.nil_append,List.length_cons]
   using @ar.a5 (ai m again).Cfg _ _ _ _ _ (AD m again a (w.map some++suffix) acc) (ih (a::acc))
def kY (b:Z9 (A m)) (suffix:Z9 (Z5 (A m))) (w:Z9 (A m)):
  Z3 (ai m again).step (eo m suffix b w [])
   (some (ek m suffix [] (initList m (b.reverse++w)))) (b.length+1):=by
 induction b generalizing w with
 | nil=>exact ar.bM (ua m again suffix w)
 | cons a b ih=>
  simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
   using @ar.a5 (ai m again).Cfg _ _ _ _ _ (x2 m again a suffix b w) (ih (a::w))
def vF (b:Z9 (A m)) (out:Z9 (B m)):
  Z3 (ai m again).step (jS m b out)
   (some (haltList (ai m again) ((b.map again.symm).reverse++out))) (b.length+1):=by
 induction b generalizing out with
 | nil=>exact ar.bM (vH m again out)
 | cons a b ih=>
  simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
   using @ar.a5 (ai m again).Cfg _ _ _ _ _ (vJ m again a b out) (ih (again.symm a::out))
def yv (out:Z9 (B m)) (x:Z9 (Z5 (A m))) (acc:Z9 (A m)):
  Z3 (ai m again).step (hI m (none::x) out acc)
   (some (eo m x ((out.map again).reverse++acc) [] [])) (out.length+1):=by
 induction out generalizing acc with
 | nil=>exact ar.bM (yB m again x acc)
 | cons a out ih=>
  simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
   using @ar.a5 (ai m again).Cfg _ _ _ _ _ (yw m again a x out acc) (ih (again a::acc))
end ae.eu
namespace ae.eu
open Turing TM2 StateTransition aD
variable (m:FinTM2) [Inhabited (A m)] [Z1 (B m)] (again:B m≃ A m)
def i1 {X:Type} {f:X→ Z5 X} {x y z:X} {a b:ℕ}
  (u:Z3 f x (some y) a) (v:Z3 f y (some z) b):
  Z3 f x (some z) (b+a):=EvalsToInTime.trans _ _ _ _ _ _ u v
def Ax (w:Z9 (A m)) (suffix:Z9 (Z5 (A m))):
  Z3 (ai m again).step (dT m (w.map some++none::suffix) [] [])
   (some (eo m suffix w.reverse [] [])) (w.length+1):=by
 let a:=eu.hJ m again w (none::suffix) []
 simp only [List.append_nil] at a
 let result:=i1 a (ar.bM (AE m again suffix w.reverse))
 simpa only [Nat.add_comm] using result
def rt (w:Z9 (A m)) (out:Z9 (B m)) (t:ℕ) (ok:Z8 m w (some out) t)
  (suffix:Z9 (Z5 (A m))):
  Z3 (ai m again).step (eo m suffix w.reverse [] [])
   (some (hI m suffix out [])) (t+(w.length+1)):=by
 have load:=eu.kY m again w.reverse suffix []
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at load
 exact i1 load (eu.it m again suffix w out t ok)
def B5 (w:Z9 (A m)):
  Z8 (ai m again) (hh w 0) (some (w.map again.symm)) (2*w.length+2):=by
 have a:=eu.hJ m again w [] []
 simp only [List.append_nil] at a
 have c:=vF m again w.reverse []
 simp only [List.map_reverse,List.reverse_reverse,List.append_nil,List.length_reverse] at c
 have whole:=i1 a (ar.a5 (AA m again w.reverse) c)
 change Z3 _ (initList _ _) _ _
 rw [start]
 simp only [hh,List.replicate_zero,List.append_nil]
 exact {whole with steps_le_m:=whole.steps_le_m.trans (by omega)}
def gC {D:Type} (size time:D→ℕ) (f:D→ D):ℕ→ D→ℕ
 | 0,_=>1
 | k+1,d=>2*size d+2+time d+gC size time f k (f d)
section
variable {D:Type} (input:D→ Z9 (A m)) (out:D→ Z9 (B m)) (f:D→ D) (t:D→ℕ)
 (aP:∀ d,(out d).map again=input d)
 (run:∀ d,Z8 m (input d) (some (out (f d))) (t d))
include aP run in
def pe (k:ℕ) (d:D):
  Z3 (ai m again).step (hI m (List.replicate k none) (out d) [])
   (some (haltList (ai m again) (out (f^[k] d)))) (gC (fun d=>(input d).length) t f k d):=by
 induction k generalizing d with
 | zero=>exact ar.bM (wH m again (out d))
 | succ k ih=>
  let suffix:Z9 (Z5 (A m)):=List.replicate k none
  have step:=yv m again (out d) suffix []
  rw [aP,List.append_nil] at step
  have l:=rt m again _ _ _ (run d) suffix
  have result:=i1 (i1 step l) (ih (f d))
  have len:(out d).length=(input d).length:=by simpa using congrArg List.length (aP d)
  rw [Function.iterate_succ_apply,List.replicate_succ]
  exact {result with steps_le_m:=result.steps_le_m.trans (by dsimp [gC];omega)}
include aP run in
def zv (k:ℕ) (d:D):
  Z8 (ai m again) (hh (input d) (k+1)) (some (out (f^[k+1] d)))
   (gC (fun d=>(input d).length) t f (k+1) d):=by
 let suffix:Z9 (Z5 (A m)):=List.replicate k none
 let b6:=Ax m again (input d) suffix
 let called:=rt m again _ _ _ (run d) suffix
 let more:=pe m again input out f t aP run k (f d)
 let result:=i1 (i1 b6 called) more
 change Z3 _ (initList _ _) _ _
 rw [start,hh,List.replicate_succ,Function.iterate_succ_apply]
 exact {result with steps_le_m:=result.steps_le_m.trans (by dsimp [gC];omega)}
end
end ae.eu
namespace ae.eu
open Turing TM2 StateTransition aD
lemma uk {D:Type} (size t:D→ℕ) (f:D→ D) (p:Z6 ℕ)
  (small:∀ d,size (f d)≤ size d) (timed:∀ d,t d≤ p.eval (size d)) (k:ℕ) (d:D) (n:ℕ) (hd:size d≤ n):
  gC size t f k d≤1+k*(2*n+2+p.eval n):=by
 induction k generalizing d with
 | zero=>simp [gC]
 | succ k ih=>
  have more:=ih (f d) ((small d).trans hd)
  have time:=(timed d).trans (mG p hd)
  rw [gC,Nat.succ_mul k (2*n+2+p.eval n)]
  omega
def mo (p:Z6 ℕ):=
 2*Polynomial.X+3+Polynomial.X*(2*Polynomial.X+2+p)
def g0 {D X:Type} (e:D→ Z9 X) (d:D×ℕ):=hh (e d.1) d.2
def c2 {D X:Type} [Z1 X] [Inhabited X] {e:D→ Z9 X} {f:D→ D}
  (M:Z2 e e f) (small:∀ d,(e (f d)).length≤(e d).length):
  Z2 (g0 e) e (fun p=>f^[p.2] p.1):=by
 letI:Inhabited (A M.tm):=⟨M.inputAlphabet.symm default⟩
 letI:Z1 (B M.tm):=Fintype.ofEquiv X M.outputAlphabet.symm
 let again:=M.outputAlphabet.trans M.inputAlphabet.symm
 let input (d:D):=(e d).map M.inputAlphabet.invFun
 let out (d:D):=(e d).map M.outputAlphabet.invFun
 let t (d:D):=M.time.eval (e d).length
 have aP (d:D):(out d).map again=input d:=by
  simp [out,input,again,List.map_map,Equiv.invFun_as_coe,Function.comp_def]
 have back (d:D):(input d).map again.symm=out d:=by
  simp [out,input,again,List.map_map,Equiv.invFun_as_coe,Function.comp_def]
 refine {tm:=ai M.tm again,inputAlphabet:=M.inputAlphabet.optionCongr,outputAlphabet:=M.outputAlphabet,time:=mo M.time,outputsFun:=?_}
 rintro ⟨d,k⟩
 have framing:(g0 e (d,k)).map (Option.map M.inputAlphabet.invFun)=hh (input d) k:=by
  simp [g0,hh,List.map_map,input,Function.comp_def]
 change Z8 (ai M.tm again) ((g0 e (d,k)).map (Option.map M.inputAlphabet.invFun))
  (some (out (f^[k] d))) _
 rw [framing]
 have length:(g0 e (d,k)).length=(e d).length+k:=by simp [g0,hh]
 rw [length]
 have b6:(input d).length=(e d).length:=List.length_map ..
 cases k with
 | zero=>
  have z:=B5 M.tm again (input d)
  rw [back] at z
  refine {z with steps_le_m:=z.steps_le_m.trans ?_}
  simp only [mo,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,Nat.add_zero,b6]
  omega
 | succ k=>
  have result:=zv M.tm again input out f t aP M.outputsFun k d
  let n:=(e d).length+(k+1)
  have within:(input d).length≤ n:=by dsimp [n];omega
  have lt:k+1≤ n:=Nat.le_add_left _ _
  have limit:=uk (fun d=>(input d).length) t f M.time
   (fun d=>by simpa [input] using small d) (fun d=>by simp [input,t]) (k+1) d n within
  have prod:=Nat.mul_le_mul_right (2*n+2+M.time.eval n) lt
  refine {result with steps_le_m:=result.steps_le_m.trans (limit.trans ?_)}
  change 1+(k+1)*(2*n+2+M.time.eval n)≤(mo M.time).eval n
  simp only [mo,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
  omega
end ae.eu
namespace ae.iY
open Turing TM2 StateTransition
def fH {K L S:Type} {Γ:K→ Type}:TM2.Stmt Γ L S→ℕ
 | .push _ _ q=>fH q+1
 | .pop _ _ q | .peek _ _ q | .load _ q=>fH q
 | .branch _ p q=>max (fH p) (fH q)
 | .goto _ | .halt=>0
lemma pZ {K:Type} [Z7 K] {Γ:K→ Type} {n:ℕ}
  {s:∀ k,Z9 (Γ k)} (hs:∀ k,(s k).length≤ n) (j:K) (w:Z9 (Γ j))
  (hw:w.length≤ n) (k:K):((Function.update s j w) k).length≤ n:=by
 by_cases h:k=j
 ·subst k;simpa using hw
 ·simpa [Function.update_of_ne h] using hs k
lemma t3 {K L S:Type} [Z7 K] {Γ:K→ Type}
  (q:TM2.Stmt Γ L S) (v:S) (s:∀ k,Z9 (Γ k)) (n:ℕ)
  (hs:∀ k,(s k).length≤ n) (j:K):((TM2.stepAux q v s).stk j).length≤ n+fH q:=by
 induction q generalizing v s n with
 | push k f q ih=>
  have h:=ih v (Function.update s k (f v::s k)) (n+1)
   (pZ (fun i=>(hs i).trans (Nat.le_succ _)) k _ (by simpa using hs k))
  simpa [fH,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
 | pop k f q ih=>
  exact ih _ _ n (pZ hs k _ (by have hk:=hs k;simp [List.length_tail];omega))
 | peek k f q ih=>exact ih _ _ _ hs
 | load f q ih=>exact ih _ _ _ hs
 | branch f p q ip iq=>
  cases h:f v with
  | true=>simpa [TM2.stepAux,h,fH] using (ip v s n hs).trans (Nat.add_le_add_left (Nat.le_max_left _ (fH q)) n)
  | false=>simpa [TM2.stepAux,h,fH] using (iq v s n hs).trans (Nat.add_le_add_left (Nat.le_max_right (fH p) _) n)
 | halt | goto=>simpa [TM2.stepAux,fH] using hs j
def ld (m:FinTM2):ℕ:=
 letI:=m.ΛFin
 Finset.univ.sup (fun l=>fH (m.m l))
lemma A8 (m:FinTM2) {a b:m.Cfg} (h:m.step a=some b) (n:ℕ)
  (hs:∀ k,(a.stk k).length≤ n) (k:m.K):(b.stk k).length≤ n+ld m:=by
 obtain ⟨l,v,s⟩:=a
 cases l with
 | none=>cases h
 | some l=>
  change some (TM2.stepAux (m.m l) v s)=some b at h
  cases h
  let:=m.ΛFin
  exact (t3 _ _ _ _ hs k).trans (Nat.add_le_add_left (Finset.le_sup (f:=fun i=>fH (m.m i)) (Finset.mem_univ l)) n)
lemma Ar (m:FinTM2) (steps:ℕ) {a b:m.Cfg}
  (h:(flip Option.bind m.step)^[steps] (some a)=some b) (n:ℕ)
  (hs:∀ k,(a.stk k).length≤ n) (k:m.K):(b.stk k).length≤ n+ld m*steps:=by
 induction steps generalizing b k with
 | zero=>cases h;simpa using hs k
 | succ s ih=>
  rw [Function.iterate_succ_apply'] at h
  cases he:(flip Option.bind m.step)^[s] (some a) with
  | none=>rw [he] at h;cases h
  | some c=>
   rw [he] at h
   have dd:=A8 m (a:=c) (b:=b) h _ (fun j=>ih he j) k
   simpa [Nat.mul_succ,Nat.add_assoc] using dd
lemma yW (m:FinTM2) (x:Z9 (aD.A m)) (y:Z9 (aD.B m)) (t:ℕ)
  (h:Z8 m x (some y) t):y.length≤ x.length+ld m*t:=by
 have b6 (i:m.K):((initList m x).stk i).length≤ x.length:=by
  by_cases eq:i=m.k₀
  ·subst i;simp [initList]
  ·simp [initList,eq]
 have bound:=Ar m h.steps (a:=initList m x) (b:=haltList m y) h.evals_in_steps x.length b6 m.k₁
 simpa [haltList] using bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (ld m) h.steps_le_m) _)
def lp {D E X Y:Type} {ea:D→ Z9 X} {eb:E→ Z9 Y} {f:D→ E}
  (M:Z2 ea eb f):Z6 ℕ:=Polynomial.X+Polynomial.C (ld M.tm)*M.time
lemma pn {D E X Y:Type} {ea:D→ Z9 X} {eb:E→ Z9 Y} {f:D→ E}
  (M:Z2 ea eb f) (d:D):(eb (f d)).length≤(lp M).eval (ea d).length:=by
 simpa [lp] using yW M.tm _ _ _ (M.outputsFun d)
end ae.iY
namespace ae.aC
structure dY (S X Y:Type) where
 b6:S
 action:S→ X→ Z9 Y×S
 dw:S→ Z9 Y
def runFrom {S X Y:Type} (s:dY S X Y):S→ Z9 X→ Z9 Y
 | v,[]=>s.dw v
 | v,x::xs=>(s.action v x).1++runFrom s (s.action v x).2 xs
def run {S X Y:Type} (s:dY S X Y):=runFrom s s.b6
open Turing TM2 StateTransition
inductive dN | input | archive | output deriving DecidableEq
instance:Z1 dN:=⟨{.input,.archive,.output},fun k=>by cases k<;>decide⟩
variable {S X Y:Type}
abbrev a8 (S X Y:Type):=S⊕ ((S×Z5 X)⊕ (Unit⊕ Z5 Y))
abbrev bX (X Y:Type):=Z5 X×Z5 Y
abbrev cF (X Y:Type):dN→ Type
 | .input=>X
 | .archive | .output=>Y
def bd (s:S):a8 S X Y:=.inl s
def bz (s:S) (x:Z5 X):a8 S X Y:=.inr (.inl (s,x))
def dR:a8 S X Y:=.inr (.inr (.inl ()))
def ni (y:Z5 Y):a8 S X Y:=.inr (.inr (.inr y))
abbrev cb (S X Y:Type):=TM2.Stmt (cF X Y) (a8 S X Y) (bX X Y)
def aJ (l:a8 S X Y):cb S X Y:=.load (fun _=>(none,none)) (.goto (fun _=>l))
def write:Z9 Y→ cb S X Y→ cb S X Y
 | [],q=>q
 | y::ys,q=>.push .archive (fun _=>y) (write ys q)
def bN (f:dY S X Y):a8 S X Y→ cb S X Y
 | .inl s=>.pop .input (fun _ x=>(x,none)) (.goto (fun v=>bz s v.1))
 | .inr (.inl (s,none))=>write (f.dw s) (aJ dR)
 | .inr (.inl (s,some x))=>write (f.action s x).1 (aJ (bd (f.action s x).2))
 | .inr (.inr (.inl ()))=>.pop .archive (fun _ y=>(none,y)) (.goto (fun v=>ni v.2))
 | .inr (.inr (.inr (some y)))=>.push .output (fun _=>y) (aJ dR)
 | .inr (.inr (.inr none))=>.load (fun _=>(none,none)) .halt
abbrev ai [Z1 S] [Z1 X] [Z1 Y] (f:dY S X Y):FinTM2 where
 K:=dN
 k₀:=.input
 k₁:=.output
 Γ:=cF X Y
 Γk₀Fin:=inferInstanceAs (Z1 X)
 Λ:=a8 S X Y
 main:=bd f.b6
 σ:=bX X Y
 initialState:=(none,none)
 m:=bN f
def bO (x:Z9 X) (a y:Z9 Y):∀ k,Z9 (cF X Y k)
 | .input=>x
 | .archive=>a
 | .output=>y
def cfg (l:Z5 (a8 S X Y)) (v:bX X Y) (x:Z9 X) (a y:Z9 Y):
  TM2.Cfg (cF X Y) (a8 S X Y) (bX X Y):=⟨l,v,bO x a y⟩
lemma lK (x:Z9 X) (a b y:Z9 Y):
  Function.update (bO x a y) .archive b=bO x b y:=by
 funext k;cases k<;>rfl
lemma tJ (ys:Z9 Y) (l:a8 S X Y) (v:bX X Y) (x:Z9 X) (a y:Z9 Y):
  TM2.stepAux (write ys (aJ l)) v (bO x a y)=cfg (some l) (none,none) x (ys.reverse++a) y:=by
 induction ys generalizing a with
 | nil=>rfl
 | cons z zs ih=>
  change TM2.stepAux (write zs (aJ l)) v (Function.update (bO x a y) .archive (z::a))=_
  rw [lK,ih]
  simp
variable [Z1 S] [Z1 X] [Z1 Y] (f:dY S X Y)
lemma start (xs:Z9 X):initList (ai f) xs=cfg (some (bd f.b6)) (none,none) xs [] []:=by
 apply Frame.cfg_ext<;>try rfl
 intro k;cases k<;>rfl
lemma n7 (ys:Z9 Y):cfg (S:=S) (X:=X) none (none,none) [] [] ys=haltList (ai f) ys:=by
 apply Frame.cfg_ext<;>try rfl
 intro k;cases k<;>rfl
lemma sO (s:S) (xs:Z9 X) (a:Z9 Y):
  (ai f).step (cfg (some (bd s)) (none,none) xs a [])=
   some (cfg (some (bz s xs.head?)) (xs.head?,none) xs.tail a []):=by
 apply congrArg some;apply Frame.cfg_ext<;>try rfl
 intro k;cases k<;>rfl
lemma wo (s:S) (x:X) (xs:Z9 X) (a:Z9 Y):
  (ai f).step (cfg (some (bz s (some x))) (some x,none) xs a [])=
   some (cfg (some (bd (f.action s x).2)) (none,none) xs ((f.action s x).1.reverse++a) []):=
 congrArg some (tJ ..)
lemma ws (s:S) (a:Z9 Y):
  (ai f).step (cfg (some (bz s none)) (none,none) [] a [])=
   some (cfg (some dR) (none,none) [] ((f.dw s).reverse++a) []):=
 congrArg some (tJ ..)
lemma qI (a y:Z9 Y):
  (ai f).step (cfg (some dR) (none,none) [] a y)=
   some (cfg (some (ni a.head?)) (none,a.head?) [] a.tail y):=by
 apply congrArg some;apply Frame.cfg_ext<;>try rfl
 intro k;cases k<;>rfl
lemma zF (z:Y) (a y:Z9 Y):
  (ai f).step (cfg (some (ni (some z))) (none,some z) [] a y)=
   some (cfg (some dR) (none,none) [] a (z::y)):=by
 apply congrArg some;apply Frame.cfg_ext<;>try rfl
 intro k;cases k<;>rfl
lemma wg (y:Z9 Y):
  (ai f).step (cfg (some (ni none)) (none,none) [] [] y)=
   some (cfg none (none,none) [] [] y):=rfl
end ae.aC
namespace ae.aC
open Turing TM2 StateTransition
variable {S X Y:Type} [Z1 S] [Z1 X] [Z1 Y] (f:dY S X Y)
def AG (s:S) (xs:Z9 X) (a:Z9 Y):
  Z3 (ai f).step (cfg (some (bd s)) (none,none) xs a [])
   (some (cfg (some dR) (none,none) [] ((runFrom f s xs).reverse++a) [])) (2*xs.length+2):=by
 induction xs generalizing s a with
 | nil=>
  exact ar.a5 (sO f s [] a) (ar.bM (ws f s a))
 | cons x xs ih=>
  have tail:=ih (f.action s x).2 ((f.action s x).1.reverse++a)
  have steps:=ar.a5 (sO f s (x::xs) a) (ar.a5 (wo f s x xs a) tail)
  simpa [FinTM2.Cfg,runFrom,List.reverse_append,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using steps
def wh (a y:Z9 Y):
  Z3 (ai f).step (cfg (some dR) (none,none) [] a y)
   (some (haltList (ai f) (a.reverse++y))) (2*a.length+2):=by
 induction a generalizing y with
 | nil=>
  rw [←n7]
  exact ar.a5 (qI f [] y) (ar.bM (wg f y))
 | cons z a ih=>
  have steps:=ar.a5 (qI f (z::a) y) (ar.a5 (zF f z a y) (ih (z::y)))
  simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using steps
def gt (xs:Z9 X):Z8 (ai f) xs (some (run f xs))
  (2*xs.length+2*(run f xs).length+4):=by
 have head:=AG f f.b6 xs []
 have tail:=wh f (run f xs).reverse []
 simp only [List.append_nil] at head
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at tail
 change Z3 _ (initList _ _) (some (haltList _ _)) _
 rw [start]
 have h:=EvalsToInTime.trans _ _ _ _ _ _ head tail
 convert h using 1
 omega
def k3 (s:S):Z5 X→ Z9 Y
 | none=>f.dw s
 | some x=>(f.action s x).1
def cW:ℕ:=Finset.univ.sup (fun (p:S×Z5 X)=>(k3 f p.1 p.2).length)
omit [Z1 Y] in
lemma r0 (s:S) (x:Z5 X):(k3 f s x).length≤ cW f:=
 Finset.le_sup (f:=fun (p:S×Z5 X)=>(k3 f p.1 p.2).length) (Finset.mem_univ (s,x))
omit [Z1 Y] in
lemma xV (s:S) (xs:Z9 X):(runFrom f s xs).length≤ cW f*(xs.length+1):=by
 induction xs generalizing s with
 | nil=>simpa [runFrom,k3] using r0 f s none
 | cons x xs ih=>
  have A:=r0 f s (some x)
  have B:=ih (f.action s x).2
  simpa [runFrom,k3,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.add_le_add A B
def c2:Z2 id id (run f) where
 tm:=ai f
 inputAlphabet:=Equiv.refl X
 outputAlphabet:=Equiv.refl Y
 time:=2*Polynomial.X+2*(Polynomial.C (cW f)*(Polynomial.X+1))+4
 outputsFun xs:=by
  change Z8 (ai f) (xs.map id) (some ((run f xs).map id)) _
  rw [List.map_id,List.map_id]
  let r:=gt f xs
  refine {r with steps_le_m:=r.steps_le_m.trans ?_}
  have h:=xV f f.b6 xs
  change (run f xs).length≤_ at h
  simp
  omega
end ae.aC
namespace ae.gV
open Turing TM2 StateTransition
variable {K L V:Type} {Γ:K→ Type} [Z7 K]
structure lF (m:FinTM2) (Γ:K→ Type) (L V:Type) where
 key:m.K→ K
 symbol:(j:m.K)→ m.Γ j≃Γ (key j)
 entry:m.Λ→ L
 resume:L
 read:V→ m.σ
 set:V→ m.σ→ V
variable {m:FinTM2} (a:lF m Γ L V)
def compile:TM2.Stmt m.Γ m.Λ m.σ→ TM2.Stmt Γ L V
 | .push j f q=>.push (a.key j) (fun s=>a.symbol j (f (a.read s))) (compile q)
 | .peek j f q=>.peek (a.key j) (fun s v=>a.set s (f (a.read s) (v.map (a.symbol j).symm))) (compile q)
 | .pop j f q=>.pop (a.key j) (fun s v=>a.set s (f (a.read s) (v.map (a.symbol j).symm))) (compile q)
 | .load f q=>.load (fun s=>a.set s (f (a.read s))) (compile q)
 | .branch f p q=>.branch (fun s=>f (a.read s)) (compile p) (compile q)
 | .goto f=>.goto (fun s=>a.entry (f (a.read s)))
 | .halt=>.goto (fun _=>a.resume)
structure Frame (a:lF m Γ L V) where
 mem:m.σ→ V
 stack:(∀ j,Z9 (m.Γ j))→∀ k,Z9 (Γ k)
 read_mem:∀ v,a.read (mem v)=v
 set_mem:∀ v w,a.set (mem v) w=mem w
 at_key:∀ s j,stack s (a.key j)=(s j).map (a.symbol j)
 update:∀ s j w,Function.update (stack s) (a.key j) (w.map (a.symbol j))=stack (Function.update s j w)
namespace Frame
variable {a} (F:Frame a)
def aw (c:m.Cfg):TM2.Cfg Γ L V:=
 ⟨some (c.l.elim a.resume a.entry),F.mem c.var,F.stack c.stk⟩
lemma head (s:∀ j,Z9 (m.Γ j)) (j:m.K):
  ((F.stack s (a.key j)).head?).map (a.symbol j).symm=(s j).head?:=by
 rw [F.at_key]
 cases s j<;>simp
lemma stepAux (q:TM2.Stmt m.Γ m.Λ m.σ) (v:m.σ) (s:∀ j,Z9 (m.Γ j)):
  TM2.stepAux (compile a q) (F.mem v) (F.stack s)=F.aw (TM2.stepAux q v s):=by
 induction q generalizing v s with
 | push k f q ih=>
  change TM2.stepAux _ _ (Function.update (F.stack s) (a.key k) (_::F.stack s (a.key k)))=_
  simp only [F.read_mem,F.at_key]
  rw [←List.map_cons,F.update]
  exact ih _ _
 | pop k f q ih=>
  change TM2.stepAux _ (a.set _ (f _ _)) (Function.update (F.stack s) (a.key k) (F.stack s (a.key k)).tail)=_
  have t:((s k).map (a.symbol k)).tail=(s k).tail.map (a.symbol k):=by cases s k<;>rfl
  rw [F.read_mem,F.head,F.set_mem,F.at_key,t,F.update]
  exact ih _ _
 | peek k f q ih=>
  change TM2.stepAux _ (a.set _ (f _ _)) _=_
  rw [F.read_mem,F.head,F.set_mem]
  exact ih _ _
 | load f q ih=>
  change TM2.stepAux _ (a.set _ (f _)) _=_
  rw [F.read_mem,F.set_mem]
  exact ih _ _
 | branch f p q ip iq=>
  cases b:f v<;>simp only [compile,TM2.stepAux,F.read_mem,b,cond_false,cond_true]
  ·exact iq _ _
  ·exact ip _ _
 | goto f=>simp [compile,TM2.stepAux,aw,F.read_mem]
 | halt=>rfl
lemma step (ao:L→ TM2.Stmt Γ L V) (hprog:∀ l,ao (a.entry l)=compile a (m.m l))
  (c d:m.Cfg) (h:m.step c=some d):TM2.step ao (F.aw c)=some (F.aw d):=by
 obtain ⟨l,v,s⟩:=c
 cases l with
 | none=>cases h
 | some l=>
  change some (TM2.stepAux (m.m l) v s)=some d at h
  cases h
  change some (TM2.stepAux (ao (a.entry l)) (F.mem v) (F.stack s))=_
  rw [hprog]
  exact congrArg some (F.stepAux (m.m l) v s)
def it (ao:L→ TM2.Stmt Γ L V) (hprog:∀ l,ao (a.entry l)=compile a (m.m l))
  {c d:m.Cfg} {t:ℕ} (h:Z3 m.step c (some d) t):
  Z3 (TM2.step ao) (F.aw c) (some (F.aw d)) t:=
 aD.oz F.aw (F.step ao hprog) h
end Frame
end ae.gV
namespace ae.aW
open Turing TM2 StateTransition
variable (m n:FinTM2) (T L V:Type) (C:T→ Type)
abbrev kz:=m.K⊕ (n.K⊕ T)
abbrev a8:=m.Λ⊕ (n.Λ⊕ L)
abbrev bX:=m.σ×n.σ×V
abbrev cF:kz m n T→ Type
 | .inl k=>m.Γ k
 | .inr (.inl k)=>n.Γ k
 | .inr (.inr k)=>C k
abbrev cb:=TM2.Stmt (cF m n T C) (a8 m n L) (bX m n V)
def left (ret:L):gV.lF m (cF m n T C) (a8 m n L) (bX m n V) where
 key:=Sum.inl
 symbol k:=Equiv.refl (m.Γ k)
 entry:=Sum.inl
 resume:=.inr (.inr ret)
 read:=Prod.fst
 set s w:=(w,s.2)
def right (ret:L):gV.lF n (cF m n T C) (a8 m n L) (bX m n V) where
 key k:=.inr (.inl k)
 symbol k:=Equiv.refl (n.Γ k)
 entry k:=.inr (.inl k)
 resume:=.inr (.inr ret)
 read s:=s.2.1
 set s w:=(s.1,w,s.2.2)
def bO (x:∀ k,Z9 (m.Γ k)) (y:∀ k,Z9 (n.Γ k)) (z:∀ t,Z9 (C t)):
  ∀ k,Z9 (cF m n T C k)
 | .inl k=>x k
 | .inr (.inl k)=>y k
 | .inr (.inr t)=>z t
variable [Z7 T]
lemma ly (x y z) (k:m.K) (w:Z9 (m.Γ k)):
  Function.update (bO m n T C x y z) (.inl k) w=bO m n T C (Function.update x k w) y z:=by
 funext i;rcases i with j | j
 ·by_cases h:j=k
  ·subst j;simp [bO]
  ·simp [Function.update_of_ne h,Function.update_of_ne (fun e=>h (Sum.inl.inj e)),bO]
 ·cases j<;>rfl
lemma nk (x y z) (k:n.K) (w:Z9 (n.Γ k)):
  Function.update (bO m n T C x y z) (.inr (.inl k)) w=bO m n T C x (Function.update y k w) z:=by
 funext i;rcases i with j | (j | t)
 ·rfl
 ·by_cases h:j=k
  ·subst j;simp [bO]
  ·simp [Function.update_of_ne h,Function.update_of_ne (fun e=>h (Sum.inl.inj (Sum.inr.inj e))),bO]
 ·rfl
def en (ret:L) (nv:n.σ) (v:V) (y:∀ k,Z9 (n.Γ k)) (z:∀ t,Z9 (C t)):
  gV.Frame (left m n T L V C ret) where
 mem s:=(s,nv,v)
 stack x:=bO m n T C x y z
 read_mem _:=rfl
 set_mem _ _:=rfl
 at_key s j:=by change s j=(s j).map id;rw [List.map_id]
 update s j w:=by
  change Function.update (bO m n T C s y z) (.inl j) (w.map id)=_
  rw [List.map_id];exact ly m n T C s y z j w
def eM (ret:L) (mv:m.σ) (v:V) (x:∀ k,Z9 (m.Γ k)) (z:∀ t,Z9 (C t)):
  gV.Frame (right m n T L V C ret) where
 mem s:=(mv,s,v)
 stack y:=bO m n T C x y z
 read_mem _:=rfl
 set_mem _ _:=rfl
 at_key s j:=by change s j=(s j).map id;rw [List.map_id]
 update s j w:=by
  change Function.update (bO m n T C x s z) (.inr (.inl j)) (w.map id)=_
  rw [List.map_id];exact nk m n T C x s z j w
def bN (retL retR:L) (cP:L→ cb m n T L V C):a8 m n L→ cb m n T L V C
 | .inl l=>gV.compile (left m n T L V C retL) (m.m l)
 | .inr (.inl r)=>gV.compile (right m n T L V C retR) (n.m r)
 | .inr (.inr t)=>cP t
end ae.aW
namespace ae.hY
open Turing TM2 StateTransition aD
variable (m n:FinTM2)
abbrev cS:=(Z4⊕ (Z4×Z5 (B m)))⊕ Unit
abbrev eS:=Z5 (B m)
abbrev c6 (_:Unit):=B m
abbrev kz:=aW.kz m n Unit
abbrev a8:=aW.a8 m n (cS m)
abbrev bX:=aW.bX m n (eS m)
abbrev cb:=aW.cb m n Unit (cS m) (eS m) (c6 m)
def take (second:Z4):cS m:=.inl (.inl second)
def dZ (second:Z4) (b:Z5 (B m)):cS m:=.inl (.inr (second,b))
def jw:cS m:=.inr ()
def jm (p:cS m):a8 m n:=.inr (.inr p)
def aJ (l:a8 m n):cb m n:=
 .load (fun _=>(m.initialState,n.initialState,none)) (.goto (fun _=>l))
def cP (aU:B m≃ A n):cS m→ cb m n
 | .inl (.inl false)=>.pop (.inl m.k₁) (fun s b=>(s.1,s.2.1,b))
   (.goto (fun s=>jm m n (dZ m false s.2.2)))
 | .inl (.inl true)=>.pop (.inr (.inr ())) (fun s b=>(s.1,s.2.1,b))
   (.goto (fun s=>jm m n (dZ m true s.2.2)))
 | .inl (.inr (false,some b))=>.push (.inr (.inr ())) (fun _=>b) (aJ m n (jm m n (take m false)))
 | .inl (.inr (true,some b))=>.push (.inr (.inl n.k₀)) (fun _=>aU b) (aJ m n (jm m n (take m true)))
 | .inl (.inr (false,none))=>aJ m n (jm m n (take m true))
 | .inl (.inr (true,none))=>aJ m n (.inr (.inl n.main))
 | .inr ()=>.halt
def bN (aU:B m≃ A n):=
 aW.bN m n Unit (cS m) (eS m) (c6 m) (take m false) (jw m) (cP m n aU)
local instance:Z1 m.K:=m.kFin
local instance:Z1 n.K:=n.kFin
local instance:Z1 m.Λ:=m.ΛFin
local instance:Z1 n.Λ:=n.ΛFin
local instance:Z1 m.σ:=m.σFin
local instance:Z1 n.σ:=n.σFin
variable [Z1 (B m)]
abbrev ai (aU:B m≃ A n):FinTM2 where
 K:=kz m n
 k₀:=.inl m.k₀
 k₁:=.inr (.inl n.k₁)
 Γ:=aW.cF m n Unit (c6 m)
 Γk₀Fin:=m.Γk₀Fin
 Λ:=a8 m n
 main:=.inl m.main
 σ:=bX m n
 initialState:=(m.initialState,n.initialState,none)
 m:=bN m n aU
def en:=aW.en m n Unit (cS m) (eS m) (c6 m) (take m false)
 n.initialState none (da n) (fun _=>[])
def eM:=aW.eM m n Unit (cS m) (eS m) (c6 m) (jw m)
 m.initialState none (da m) (fun _=>[])
def state (l:Z5 (a8 m n)) (v:eS m) (x:∀ k,Z9 (m.Γ k)) (y:∀ k,Z9 (n.Γ k)) (b:Z9 (B m)):
  TM2.Cfg (aW.cF m n Unit (c6 m)) (a8 m n) (bX m n):=
 ⟨l,(m.initialState,n.initialState,v),aW.bO m n Unit (c6 m) x y (fun _=>b)⟩
def dH (p:cS m) (v:eS m) (x b:Z9 (B m)) (y:Z9 (A n)):=
 state m n (some (jm m n p)) v (aK m m.k₁ x) (aK n n.k₀ y) b
variable (aU:B m≃ A n)
lemma start (xs:Z9 (A m)):initList (ai m n aU) xs=(en m n).aw (initList m xs):=by
 apply ae.Frame.cfg_ext<;>try rfl
 rintro (k | (j | t))
 ·by_cases h:k=m.k₀
  ·subst k;simp [initList,en,gV.Frame.aw,aW.en,aW.bO]
  ·simp [initList,en,gV.Frame.aw,aW.en,aW.bO,h]
 ·rfl
 ·rfl
omit [Z1 (B m)] in
lemma tO (w:Z9 (B m)):(en m n).aw (haltList m w)=dH m n (take m false) none w [] []:=by
 unfold dH
 rw [gv,←mg]
 rfl
omit [Z1 (B m)] in
lemma t8 (w:Z9 (A n)):state m n (some (.inr (.inl n.main))) none (da m)
  (aK n n.k₀ w) []=(eM m n).aw (initList n w):=by
 rw [←mj]
 rfl
lemma tQ (w:Z9 (B n)):
  (ai m n aU).step ((eM m n).aw (haltList n w))=some (haltList (ai m n aU) w):=by
 apply congrArg some;apply ae.Frame.cfg_ext<;>try rfl
 rintro (k | (j | t))
 ·rfl
 ·by_cases h:j=n.k₁
  ·subst j;simp [haltList,eM,aW.eM,aW.bO,
    bN,aW.bN,jw,cP,TM2.stepAux,aW.right]
  ·simp [haltList,eM,aW.eM,aW.bO,
    bN,aW.bN,jw,cP,TM2.stepAux,aW.right,h]
 ·rfl
end ae.hY
namespace ae.hY
open Turing TM2 StateTransition aD
variable (m n:FinTM2) [Z1 (B m)] (aU:B m≃ A n)
lemma sK (x b:Z9 (B m)) (y:Z9 (A n)):
  (ai m n aU).step (dH m n (take m false) none x b y)=
  some (dH m n (dZ m false x.head?) x.head? x.tail b y):=by
 apply congrArg some
 change (⟨_,_,_⟩:(ai m n aU).Cfg)=_
 apply ae.Frame.cfg_ext
 ·change some (jm m n (dZ m false ((aK m m.k₁ x) m.k₁).head?))=_
  rw [dS];rfl
 ·change (m.initialState,n.initialState,((aK m m.k₁ x) m.k₁).head?)=_
  rw [dS];rfl
 ·intro k
  change Function.update (aW.bO m n Unit (c6 m) _ _ _) (.inl m.k₁) (((aK m m.k₁ x) m.k₁).tail) k=_
  rw [dS,aW.ly]
  unfold aK
  rw [Function.update_idem]
  rfl
lemma A5 (z:B m) (x b:Z9 (B m)) (y:Z9 (A n)):
  (ai m n aU).step (dH m n (dZ m false (some z)) (some z) x b y)=
  some (dH m n (take m false) none x (z::b) y):=by
 apply congrArg some;apply ae.Frame.cfg_ext<;>try rfl
 rintro (k | (j | t))
 ·rfl
 ·rfl
 ·cases t;rfl
lemma wI (b:Z9 (B m)) (y:Z9 (A n)):
  (ai m n aU).step (dH m n (dZ m false none) none [] b y)=
  some (dH m n (take m true) none [] b y):=rfl
lemma sG (b:Z9 (B m)) (y:Z9 (A n)):
  (ai m n aU).step (dH m n (take m true) none [] b y)=
  some (dH m n (dZ m true b.head?) b.head? [] b.tail y):=by
 apply congrArg some;apply ae.Frame.cfg_ext<;>try rfl
 rintro (k | (j | t))
 ·rfl
 ·rfl
 ·cases t;rfl
lemma zE (z:B m) (b:Z9 (B m)) (y:Z9 (A n)):
  (ai m n aU).step (dH m n (dZ m true (some z)) (some z) [] b y)=
  some (dH m n (take m true) none [] b (aU z::y)):=by
 apply congrArg some;apply ae.Frame.cfg_ext<;>try rfl
 intro k
 change Function.update (aW.bO m n Unit (c6 m) _ _ _) (.inr (.inl n.k₀)) (aU z::(aK n n.k₀ y) n.k₀) k=_
 rw [dS,aW.nk]
 unfold aK
 rw [Function.update_idem]
 rfl
lemma uc (y:Z9 (A n)):
  (ai m n aU).step (dH m n (dZ m true none) none [] [] y)=
  some ((eM m n).aw (initList n y)):=by
 rw [←t8]
 unfold dH
 rw [gv]
 rfl
def Ac (x b:Z9 (B m)):
  Z3 (ai m n aU).step (dH m n (take m false) none x b [])
   (some (dH m n (take m true) none [] (x.reverse++b) [])) (2*x.length+2):=by
 induction x generalizing b with
 | nil=>exact ar.a5 (sK m n aU [] b []) (ar.bM (wI m n aU b []))
 | cons z x ih=>
  have t:=ar.a5 (sK m n aU (z::x) b [])
   (ar.a5 (A5 m n aU z x b []) (ih (z::b)))
  simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,Nat.add_assoc] using t
def z0 (b:Z9 (B m)) (y:Z9 (A n)):
  Z3 (ai m n aU).step (dH m n (take m true) none [] b y)
   (some ((eM m n).aw (initList n (b.reverse.map aU++y)))) (2*b.length+2):=by
 induction b generalizing y with
 | nil=>exact ar.a5 (sG m n aU [] y) (ar.bM (uc m n aU y))
 | cons z b ih=>
  have t:=ar.a5 (sG m n aU (z::b) y)
   (ar.a5 (zE m n aU z b y) (ih (aU z::y)))
  simpa [FinTM2.Cfg,List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append,
   List.length_cons,Nat.mul_succ,Nat.add_assoc] using t
end ae.hY
namespace ae.hY
open Turing TM2 StateTransition aD
variable (m n:FinTM2) [Z1 (B m)] (aU:B m≃ A n)
def gt (x:Z9 (A m)) (y:Z9 (B m)) (z:Z9 (B n)) (t u:ℕ)
  (first:Z8 m x (some y) t) (second:Z8 n (y.map aU) (some z) u):
  Z8 (ai m n aU) x (some z) (t+4*y.length+u+5):=by
 let M:=ai m n aU
 have one:=(en m n).it (bN m n aU) (fun _=>rfl) first
 change Z3 M.step ((en m n).aw (initList m x)) (some ((en m n).aw (haltList m y))) t at one
 rw [←start m n aU,tO] at one
 have two:=Ac m n aU y []
 have three:=z0 m n aU y.reverse []
 simp only [List.append_nil] at two
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at three
 have four:=(eM m n).it (bN m n aU) (fun _=>rfl) second
 change Z3 M.step _ _ u at four
 have five:=ar.bM (tQ m n aU z)
 have a:=EvalsToInTime.trans M.step _ _ _ _ _ one two
 have b:=EvalsToInTime.trans M.step _ _ _ _ _ a three
 have c:=EvalsToInTime.trans M.step _ _ _ _ _ b four
 have d:=EvalsToInTime.trans M.step _ _ _ _ _ c five
 change Z3 M.step _ (some (haltList M z)) _
 have clock:t+4*y.length+u+5=1+(u+(2*y.length+2+(2*y.length+2+t))):=by omega
 rw [clock]
 exact d
def bQ {D E F X Y Z:Type} {ea:D→ Z9 X} {eb:E→ Z9 Y} {ec:F→ Z9 Z}
  {f:D→ E} {g:E→ F} (P:Z2 ea eb f) (Q:Z2 eb ec g):
  Z2 ea ec (g ∘ f):=by
 let aU:=P.outputAlphabet.trans Q.inputAlphabet.symm
 let:=Q.tm.Γk₀Fin
 letI:Z1 (B P.tm):=Fintype.ofEquiv (A Q.tm) aU.symm
 let size:=iY.lp P
 refine {tm:=ai P.tm Q.tm aU,inputAlphabet:=P.inputAlphabet,outputAlphabet:=Q.outputAlphabet,time:=P.time+4*size+Q.time.comp size+5,outputsFun:=?_}
 intro d
 let mid:=(eb (f d)).map P.outputAlphabet.invFun
 have relay:mid.map aU=(eb (f d)).map Q.inputAlphabet.invFun:=by
  simp [mid,aU,List.map_map,Function.comp_def,Equiv.invFun_as_coe]
 have second:=Q.outputsFun (f d)
 rw [←relay] at second
 let run:=gt P.tm Q.tm aU _ mid _ _ _ (P.outputsFun d) second
 refine {run with steps_le_m:=run.steps_le_m.trans ?_}
 have len:=iY.pn P d
 change (eb (f d)).length≤ size.eval (ea d).length at len
 have limit:=mG Q.time len
 simp [mid,Polynomial.eval_comp]
 omega
end ae.hY
namespace ae.iT
open Turing TM2 StateTransition aD
variable (m n:FinTM2)
abbrev c6:Z4→ Type
 | false=>A m
 | true=>B m
abbrev cS:=(Z4×Z4)⊕ ((Z4×Z5 (A m))⊕ ((Z4×Z5 (B m))⊕ Unit))
abbrev eS:=Z5 (A m)×Z5 (B m)
abbrev a8:=aW.a8 m n (cS m)
abbrev cb:=aW.cb m n Z4 (cS m) (eS m) (c6 m)
def take (output buffer:Z4):cS m:=.inl (output,buffer)
def gY (buffer:Z4) (x:Z5 (A m)):cS m:=.inr (.inl (buffer,x))
def gq (buffer:Z4) (x:Z5 (B m)):cS m:=.inr (.inr (.inl (buffer,x)))
def tj:cS m:=.inr (.inr (.inr ()))
def cJ (p:cS m):a8 m n:=.inr (.inr p)
def aJ (l:a8 m n):cb m n:=
 .load (fun _=>(m.initialState,n.initialState,none,none)) (.goto (fun _=>l))
def cP (input:A m≃ A n) (output:B m≃ B n):cS m→ cb m n
 | .inl (false,false)=>.pop (.inl m.k₀) (fun s x=>(s.1,s.2.1,x,none)) (.goto (fun s=>cJ m n (gY m false s.2.2.1)))
 | .inl (false,true)=>.pop (.inr (.inr false)) (fun s x=>(s.1,s.2.1,x,none)) (.goto (fun s=>cJ m n (gY m true s.2.2.1)))
 | .inl (true,false)=>.pop (.inl m.k₁) (fun s x=>(s.1,s.2.1,none,x)) (.goto (fun s=>cJ m n (gq m false s.2.2.2)))
 | .inl (true,true)=>.pop (.inr (.inr true)) (fun s x=>(s.1,s.2.1,none,x)) (.goto (fun s=>cJ m n (gq m true s.2.2.2)))
 | .inr (.inl (false,some x))=>.push (.inr (.inr false)) (fun _=>x) (aJ m n (cJ m n (take m false false)))
 | .inr (.inl (false,none))=>aJ m n (cJ m n (take m false true))
 | .inr (.inl (true,some x))=>.push (.inl m.k₀) (fun _=>x)
   (.push (.inr (.inl n.k₀)) (fun _=>input x) (aJ m n (cJ m n (take m false true))))
 | .inr (.inl (true,none))=>aJ m n (.inl m.main)
 | .inr (.inr (.inl (false,some y)))=>.push (.inr (.inr true)) (fun _=>y) (aJ m n (cJ m n (take m true false)))
 | .inr (.inr (.inl (false,none)))=>aJ m n (cJ m n (take m true true))
 | .inr (.inr (.inl (true,some y)))=>.push (.inr (.inl n.k₁)) (fun _=>output y) (aJ m n (cJ m n (take m true true)))
 | .inr (.inr (.inl (true,none)))=>.halt
 | .inr (.inr (.inr ()))=>aJ m n (.inr (.inl n.main))
def bN (input:A m≃ A n) (output:B m≃ B n):=
 aW.bN m n Z4 (cS m) (eS m) (c6 m) (tj m) (take m true false) (cP m n input output)
local instance:Z1 m.K:=m.kFin
local instance:Z1 n.K:=n.kFin
local instance:Z1 m.Λ:=m.ΛFin
local instance:Z1 n.Λ:=n.ΛFin
local instance:Z1 m.σ:=m.σFin
local instance:Z1 n.σ:=n.σFin
local instance:Z1 (A m):=m.Γk₀Fin
variable [Z1 (B m)]
abbrev ai (input:A m≃ A n) (output:B m≃ B n):FinTM2 where
 K:=aW.kz m n Z4
 k₀:=.inl m.k₀
 k₁:=.inr (.inl n.k₁)
 Γ:=aW.cF m n Z4 (c6 m)
 Γk₀Fin:=m.Γk₀Fin
 Λ:=a8 m n
 main:=cJ m n (take m false false)
 σ:=aW.bX m n (eS m)
 initialState:=(m.initialState,n.initialState,none,none)
 m:=bN m n input output
def lO (x:Z9 (A m)) (y:Z9 (B m)):∀ k,Z9 (c6 m k)
 | false=>x
 | true=>y
def en (w:Z9 (A n)):=aW.en m n Z4 (cS m) (eS m) (c6 m) (tj m)
 n.initialState (none,none) (aK n n.k₀ w) (lO m [] [])
def eM (w:Z9 (B m)):=aW.eM m n Z4 (cS m) (eS m) (c6 m) (take m true false)
 m.initialState (none,none) (aK m m.k₁ w) (lO m [] [])
def state (l:Z5 (a8 m n)) (v:eS m) (x:∀ k,Z9 (m.Γ k)) (y:∀ k,Z9 (n.Γ k))
  (a:Z9 (A m)) (b:Z9 (B m)):TM2.Cfg (aW.cF m n Z4 (c6 m)) (a8 m n) (aW.bX m n (eS m)):=
 ⟨l,(m.initialState,n.initialState,v),aW.bO m n Z4 (c6 m) x y (lO m a b)⟩
def d0 (p:cS m) (v:Z5 (A m)) (x y:Z9 (A m)) (z:Z9 (A n)):=
 state m n (some (cJ m n p)) (v,none) (aK m m.k₀ x) (aK n n.k₀ z) y []
def eI (p:cS m) (v:Z5 (B m)) (x y:Z9 (B m)) (z:Z9 (B n)):=
 state m n (some (cJ m n p)) (none,v) (aK m m.k₁ x) (aK n n.k₁ z) [] y
variable (input:A m≃ A n) (output:B m≃ B n)
lemma start (xs:Z9 (A m)):initList (ai m n input output) xs=d0 m n (take m false false) none xs [] []:=by
 apply ae.Frame.cfg_ext<;>try rfl
 rintro (k | (j | t))
 ·by_cases h:k=m.k₀
  ·subst k;simp [initList,d0,state,aW.bO,dS]
  ·simp [initList,d0,state,aW.bO,aK,da,h]
 ·simp [d0,state,aW.bO,gv,da,initList]
 ·cases t<;>rfl
lemma uu (w:Z9 (B m)) (z:Z9 (A n)):
  (ai m n input output).step ((en m n z).aw (haltList m w))=
   some ((eM m n w).aw (initList n z)):=by
 apply congrArg some;apply ae.Frame.cfg_ext<;>try rfl
 rintro (k | (j | t))
 ·change (haltList m w).stk k=aK m m.k₁ w k
  rw [mg]
 ·change aK n n.k₀ z j=(initList n z).stk j
  rw [mj]
 ·rfl
omit [Z1 (B m)] in
lemma Aa (w:Z9 (B m)) (z:Z9 (B n)):
  (eM m n w).aw (haltList n z)=eI m n (take m true false) none w [] z:=by
 unfold eI
 rw [←mg n z]
 rfl
end ae.iT
namespace ae.iT
open Turing TM2 StateTransition aD
variable (m n:FinTM2) [Z1 (B m)] (input:A m≃ A n) (output:B m≃ B n)
lemma sI (x b:Z9 (A m)) (y:Z9 (A n)):
  (ai m n input output).step (d0 m n (take m false false) none x b y)=
  some (d0 m n (gY m false x.head?) x.head? x.tail b y):=by
 apply congrArg some;apply ae.Frame.cfg_ext
 ·change some (cJ m n (gY m false ((aK m m.k₀ x) m.k₀).head?))=_
  rw [dS];rfl
 ·change (m.initialState,n.initialState,((aK m m.k₀ x) m.k₀).head?,none)=_
  rw [dS];rfl
 ·intro k
  change Function.update (aW.bO m n Z4 (c6 m) _ _ _) (.inl m.k₀) (((aK m m.k₀ x) m.k₀).tail) k=_
  rw [dS,aW.ly]
  unfold aK
  rw [Function.update_idem]
  rfl
lemma A4 (z:A m) (x b:Z9 (A m)) (y:Z9 (A n)):
  (ai m n input output).step (d0 m n (gY m false (some z)) (some z) x b y)=
  some (d0 m n (take m false false) none x (z::b) y):=by
 apply congrArg some;apply ae.Frame.cfg_ext<;>try rfl
 rintro (k | (j | t))<;>try rfl
 cases t<;>rfl
lemma wS (b:Z9 (A m)):
  (ai m n input output).step (d0 m n (gY m false none) none [] b [])=
  some (d0 m n (take m false true) none [] b []):=rfl
lemma sH (x b:Z9 (A m)) (y:Z9 (A n)):
  (ai m n input output).step (d0 m n (take m false true) none x b y)=
  some (d0 m n (gY m true b.head?) b.head? x b.tail y):=by
 apply congrArg some;apply ae.Frame.cfg_ext<;>try rfl
 rintro (k | (j | t))<;>try rfl
 cases t<;>rfl
lemma wi (z:A m) (x b:Z9 (A m)) (y:Z9 (A n)):
  (ai m n input output).step (d0 m n (gY m true (some z)) (some z) x b y)=
  some (d0 m n (take m false true) none (z::x) b (input z::y)):=by
 apply congrArg some;apply ae.Frame.cfg_ext<;>try rfl
 intro k
 let s:=aW.bO m n Z4 (c6 m) (aK m m.k₀ x) (aK n n.k₀ y) (lO m b [])
 let t:=Function.update s (.inl m.k₀) (z::(aK m m.k₀ x) m.k₀)
 change Function.update t (.inr (.inl n.k₀)) (input z::t (.inr (.inl n.k₀))) k=_
 unfold t s
 rw [dS,aW.ly]
 change Function.update (aW.bO m n Z4 (c6 m) _ _ _) (.inr (.inl n.k₀)) (input z::(aK n n.k₀ y) n.k₀) k=_
 rw [dS,aW.nk]
 unfold aK
 rw [Function.update_idem,Function.update_idem]
 rfl
lemma ub (x:Z9 (A m)) (y:Z9 (A n)):
  (ai m n input output).step (d0 m n (gY m true none) none x [] y)=
  some ((en m n y).aw (initList m x)):=by
 apply congrArg some;apply ae.Frame.cfg_ext<;>try rfl
 rintro (k | (j | t))<;>try rfl
 change aK m m.k₀ x k=(initList m x).stk k
 rw [mj]
lemma sM (x b:Z9 (B m)) (y:Z9 (B n)):
  (ai m n input output).step (eI m n (take m true false) none x b y)=
  some (eI m n (gq m false x.head?) x.head? x.tail b y):=by
 apply congrArg some;apply ae.Frame.cfg_ext
 ·change some (cJ m n (gq m false ((aK m m.k₁ x) m.k₁).head?))=_
  rw [dS];rfl
 ·change (m.initialState,n.initialState,none,((aK m m.k₁ x) m.k₁).head?)=_
  rw [dS];rfl
 ·intro k
  change Function.update (aW.bO m n Z4 (c6 m) _ _ _) (.inl m.k₁) (((aK m m.k₁ x) m.k₁).tail) k=_
  rw [dS,aW.ly]
  unfold aK
  rw [Function.update_idem]
  rfl
lemma A6 (z:B m) (x b:Z9 (B m)) (y:Z9 (B n)):
  (ai m n input output).step (eI m n (gq m false (some z)) (some z) x b y)=
  some (eI m n (take m true false) none x (z::b) y):=by
 apply congrArg some;apply ae.Frame.cfg_ext<;>try rfl
 rintro (k | (j | t))<;>try rfl
 cases t<;>rfl
lemma wU (b:Z9 (B m)) (y:Z9 (B n)):
  (ai m n input output).step (eI m n (gq m false none) none [] b y)=
  some (eI m n (take m true true) none [] b y):=rfl
lemma sJ (b:Z9 (B m)) (y:Z9 (B n)):
  (ai m n input output).step (eI m n (take m true true) none [] b y)=
  some (eI m n (gq m true b.head?) b.head? [] b.tail y):=by
 apply congrArg some;apply ae.Frame.cfg_ext<;>try rfl
 rintro (k | (j | t))<;>try rfl
 cases t<;>rfl
lemma zy (z:B m) (b:Z9 (B m)) (y:Z9 (B n)):
  (ai m n input output).step (eI m n (gq m true (some z)) (some z) [] b y)=
  some (eI m n (take m true true) none [] b (output z::y)):=by
 apply congrArg some;apply ae.Frame.cfg_ext<;>try rfl
 intro k
 change Function.update (aW.bO m n Z4 (c6 m) _ _ _) (.inr (.inl n.k₁)) (output z::(aK n n.k₁ y) n.k₁) k=_
 rw [dS,aW.nk]
 unfold aK
 rw [Function.update_idem]
 rfl
lemma n7 (y:Z9 (B n)):
  (ai m n input output).step (eI m n (gq m true none) none [] [] y)=some (haltList (ai m n input output) y):=by
 apply congrArg some;apply ae.Frame.cfg_ext<;>try rfl
 rintro (k | (j | t))
 ·change aK m m.k₁ [] k=[]
  rw [gv];rfl
 ·by_cases h:j=n.k₁
  ·subst j;simp [haltList,dS,aW.bO,TM2.stepAux,cP,bN,aW.bN,cJ,gq]
  ·simp [haltList,h,aK,da,aW.bO,TM2.stepAux,cP,bN,aW.bN,cJ,gq]
 ·cases t<;>rfl
end ae.iT
namespace ae.iT
open Turing TM2 StateTransition aD
variable (m n:FinTM2) [Z1 (B m)] (input:A m≃ A n) (output:B m≃ B n)
def Ad (x b:Z9 (A m)):
  Z3 (ai m n input output).step (d0 m n (take m false false) none x b [])
  (some (d0 m n (take m false true) none [] (x.reverse++b) [])) (2*x.length+2):=by
 induction x generalizing b with
 | nil=>exact ar.a5 (sI m n input output [] b []) (ar.bM (wS m n input output b))
 | cons z x ih=>
  have r:=ar.a5 (sI m n input output (z::x) b [])
   (ar.a5 (A4 m n input output z x b []) (ih (z::b)))
  simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r
def vI (b x:Z9 (A m)) (y:Z9 (A n)):
  Z3 (ai m n input output).step (d0 m n (take m false true) none x b y)
  (some ((en m n (b.reverse.map input++y)).aw (initList m (b.reverse++x)))) (2*b.length+2):=by
 induction b generalizing x y with
 | nil=>exact ar.a5 (sH m n input output x [] y) (ar.bM (ub m n input output x y))
 | cons z b ih=>
  have r:=ar.a5 (sH m n input output x (z::b) y)
   (ar.a5 (wi m n input output z x b y) (ih (z::x) (input z::y)))
  simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r
def Ae (x b:Z9 (B m)) (y:Z9 (B n)):
  Z3 (ai m n input output).step (eI m n (take m true false) none x b y)
  (some (eI m n (take m true true) none [] (x.reverse++b) y)) (2*x.length+2):=by
 induction x generalizing b with
 | nil=>exact ar.a5 (sM m n input output [] b y) (ar.bM (wU m n input output b y))
 | cons z x ih=>
  have r:=ar.a5 (sM m n input output (z::x) b y)
   (ar.a5 (A6 m n input output z x b y) (ih (z::b)))
  simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r
def xG (b:Z9 (B m)) (y:Z9 (B n)):
  Z3 (ai m n input output).step (eI m n (take m true true) none [] b y)
  (some (haltList (ai m n input output) (b.reverse.map output++y))) (2*b.length+2):=by
 induction b generalizing y with
 | nil=>exact ar.a5 (sJ m n input output [] y) (ar.bM (n7 m n input output y))
 | cons z b ih=>
  have r:=ar.a5 (sJ m n input output (z::b) y)
   (ar.a5 (zy m n input output z b y) (ih (output z::y)))
  simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r
def gt (x:Z9 (A m)) (y:Z9 (B m)) (z:Z9 (B n)) (t u:ℕ)
  (first:Z8 m x (some y) t) (second:Z8 n (x.map input) (some z) u):
  Z8 (ai m n input output) x (some (y.map output++z)) (4*x.length+t+u+4*y.length+9):=by
 let M:=ai m n input output
 have a:=Ad m n input output x []
 have b:=vI m n input output x.reverse [] []
 have c:=(en m n (x.map input)).it (bN m n input output) (fun _=>rfl) first
 have d:=ar.bM (uu m n input output y (x.map input))
 have e:=(eM m n y).it (bN m n input output) (fun _=>rfl) second
 have f:=Ae m n input output y [] z
 have g:=xG m n input output y.reverse z
 simp only [List.append_nil] at a f
 simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at b g
 rw [←start m n input output] at a
 rw [←Aa] at f
 have ab:=EvalsToInTime.trans M.step _ _ _ _ _ a b
 have abc:=EvalsToInTime.trans M.step _ _ _ _ _ ab c
 have abcd:=EvalsToInTime.trans M.step _ _ _ _ _ abc d
 have abcde:=EvalsToInTime.trans M.step _ _ _ _ _ abcd e
 have abcdef:=EvalsToInTime.trans M.step _ _ _ _ _ abcde f
 have allSteps:=EvalsToInTime.trans M.step _ _ _ _ _ abcdef g
 have clock:4*x.length+t+u+4*y.length+9=
   (2*y.length+2)+((2*y.length+2)+(u+(1+(t+((2*x.length+2)+(2*x.length+2)))))):=by omega
 change Z3 M.step _ (some (haltList M _)) _
 rw [clock]
 exact allSteps
def append {D X Y:Type} [Z1 Y] {ea:D→ Z9 X} {f g:D→ Z9 Y}
  (P:Z2 ea id f) (Q:Z2 ea id g):
  Z2 ea id (fun d=>f d++g d):=by
 let input:=P.inputAlphabet.trans Q.inputAlphabet.symm
 let output:=P.outputAlphabet.trans Q.outputAlphabet.symm
 letI:Z1 (B P.tm):=Fintype.ofEquiv Y P.outputAlphabet.symm
 let size:=iY.lp P
 refine {tm:=ai P.tm Q.tm input output,inputAlphabet:=P.inputAlphabet,outputAlphabet:=Q.outputAlphabet,time:=4*Polynomial.X+P.time+Q.time+4*size+9,outputsFun:=?_}
 intro d
 let x:=(ea d).map P.inputAlphabet.invFun
 let y:=(f d).map P.outputAlphabet.invFun
 have hin:x.map input=(ea d).map Q.inputAlphabet.invFun:=by
  simp [x,input,List.map_map,Equiv.invFun_as_coe,Function.comp_def]
 have hout:y.map output=(f d).map Q.outputAlphabet.invFun:=by
  simp [y,output,List.map_map,Equiv.invFun_as_coe,Function.comp_def]
 have second:=Q.outputsFun d
 rw [←hin] at second
 have r:=gt P.tm Q.tm input output x y _ _ _ (P.outputsFun d) second
 rw [hout,←List.map_append] at r
 refine {r with steps_le_m:=r.steps_le_m.trans ?_}
 have h:=iY.pn P d
 change (f d).length≤ size.eval (ea d).length at h
 simp [x,y]
 omega
end ae.iT
namespace ae.iS
open Turing TM2 StateTransition
variable (Y:Type)
inductive dN | input | buffer | front | output deriving DecidableEq
instance:Z1 dN:=⟨{.input,.buffer,.front,.output},fun t=>by cases t<;>decide⟩
abbrev cF:dN→ Type
 | .input=>Z5 Y
 | .buffer | .front=>Y
 | .output=>Z4
abbrev a8:=(Z4⊕ Z5 (Z5 Y))⊕ (Z5 Y⊕ (Z4⊕ Z4))
abbrev bX:=Z5 (Z5 Y)×Z5 Y
abbrev cb:=TM2.Stmt (cF Y) (a8 Y) (bX Y)
def bd:a8 Y:=.inl (.inl false)
def jt:a8 Y:=.inl (.inl true)
def m7 (x:Z5 (Z5 Y)):a8 Y:=.inl (.inr x)
def kh (x:Z5 Y):a8 Y:=.inr (.inl x)
def gp (ok:Z4):a8 Y:=.inr (.inr (.inl ok))
def gZ (ok:Z4):a8 Y:=.inr (.inr (.inr ok))
def aJ (l:a8 Y):cb Y:=.load (fun _=>(none,none)) (.goto (fun _=>l))
def bN [Z7 Y]:a8 Y→ cb Y
 | .inl (.inl false)=>.pop .input (fun _ x=>(x,none)) (.goto (fun s=>m7 Y s.1))
 | .inl (.inr (some (some x)))=>.push .buffer (fun _=>x) (aJ Y (bd Y))
 | .inl (.inr _)=>aJ Y (jt Y)
 | .inl (.inl true)=>.pop .buffer (fun _ x=>(none,x)) (.goto (fun s=>kh Y s.2))
 | .inr (.inl (some x))=>.push .front (fun _=>x) (aJ Y (jt Y))
 | .inr (.inl none)=>aJ Y (gp Y true)
 | .inr (.inr (.inl ok))=>
  .pop .input (fun _ x=>(x,none)) (.pop .front (fun s y=>(s.1,y))
   (.branch (fun s=>s.1.isSome)
    (.branch (fun s=>ok && decide (s.1.join=s.2)) (aJ Y (gp Y true)) (aJ Y (gp Y false)))
    (.branch (fun s=>ok && s.2.isNone) (aJ Y (gZ Y true)) (aJ Y (gZ Y false)))))
 | .inr (.inr (.inr ok))=>
  .pop .front (fun _ y=>(none,y)) (.branch (fun s=>s.2.isSome)
   (aJ Y (gZ Y false))
   (.push .output (fun _=>ok) (.load (fun _=>(none,none)) .halt)))
abbrev ai [Z1 Y] [Z7 Y]:FinTM2 where
 K:=dN
 k₀:=.input
 k₁:=.output
 Γ:=cF Y
 Γk₀Fin:=inferInstanceAs (Z1 (Z5 Y))
 Λ:=a8 Y
 main:=bd Y
 σ:=bX Y
 initialState:=(none,none)
 m:=bN Y
def cfg (l:Z5 (a8 Y)) (v:bX Y) (x:Z9 (Z5 Y)) (b a:Z9 Y) (o:Z9 Z4:=[]):
  TM2.Cfg (cF Y) (a8 Y) (bX Y):=
 ⟨l,v,fun k=>match k with  |  .input=>x | .buffer=>b | .front=>a | .output=>o⟩
def gr (p:Z9 Y×Z9 Y):=p.1.map some++none::p.2.map some
variable [Z1 Y] [Z7 Y]
lemma start (xs:Z9 (Z5 Y)):initList (ai Y) xs=cfg Y (some (bd Y)) (none,none) xs [] []:=by
 apply Frame.cfg_ext<;>try rfl
 intro k;cases k<;>rfl
lemma sE (x:Z9 (Z5 Y)) (b:Z9 Y):
  (ai Y).step (cfg Y (some (bd Y)) (none,none) x b [])=some (cfg Y (some (m7 Y x.head?)) (x.head?,none) x.tail b []):=by
 apply congrArg some;apply Frame.cfg_ext<;>try rfl
 intro k;cases k<;>rfl
lemma Aw (y:Y) (x:Z9 (Z5 Y)) (b:Z9 Y):
  (ai Y).step (cfg Y (some (m7 Y (some (some y)))) (some (some y),none) x b [])=
   some (cfg Y (some (bd Y)) (none,none) x (y::b) []):=by
 apply congrArg some;apply Frame.cfg_ext<;>try rfl
 intro k;cases k<;>rfl
lemma pk (x:Z9 (Z5 Y)) (b:Z9 Y):
  (ai Y).step (cfg Y (some (m7 Y (some none))) (some none,none) x b [])=
   some (cfg Y (some (jt Y)) (none,none) x b []):=rfl
lemma sC (x:Z9 (Z5 Y)) (b a:Z9 Y):
  (ai Y).step (cfg Y (some (jt Y)) (none,none) x b a)=
   some (cfg Y (some (kh Y b.head?)) (none,b.head?) x b.tail a):=by
 apply congrArg some;apply Frame.cfg_ext<;>try rfl
 intro k;cases k<;>rfl
lemma e8 (y:Y) (x:Z9 (Z5 Y)) (b a:Z9 Y):
  (ai Y).step (cfg Y (some (kh Y (some y))) (none,some y) x b a)=
   some (cfg Y (some (jt Y)) (none,none) x b (y::a)):=by
 apply congrArg some;apply Frame.cfg_ext<;>try rfl
 intro k;cases k<;>rfl
lemma t9 (x:Z9 (Z5 Y)) (a:Z9 Y):
  (ai Y).step (cfg Y (some (kh Y none)) (none,none) x [] a)=
   some (cfg Y (some (gp Y true)) (none,none) x [] a):=rfl
lemma wv (y:Y) (ok:Z4) (x a:Z9 Y):
  (ai Y).step (cfg Y (some (gp Y ok)) (none,none) (some y::x.map some) [] a)=
   some (cfg Y (some (gp Y (ok && decide (some y=a.head?)))) (none,none) (x.map some) [] a.tail):=by
 cases h:ok && decide (some y=a.head?)<;>
  apply congrArg some<;>apply Frame.cfg_ext<;>simp [bN,TM2.stepAux,cfg,gp,aJ,h]
 all_goals intro k;cases k<;>rfl
lemma wr (ok:Z4) (a:Z9 Y):
  (ai Y).step (cfg Y (some (gp Y ok)) (none,none) [] [] a)=
   some (cfg Y (some (gZ Y (ok && a.head?.isNone))) (none,none) [] [] a.tail):=by
 cases h:ok && a.head?.isNone<;>
  apply congrArg some<;>apply Frame.cfg_ext<;>simp [bN,TM2.stepAux,cfg,gp,gZ,aJ,h]
 all_goals intro k;cases k<;>rfl
lemma wf (z:Y) (a:Z9 Y) (ok:Z4):
  (ai Y).step (cfg Y (some (gZ Y ok)) (none,none) [] [] (z::a))=
   some (cfg Y (some (gZ Y false)) (none,none) [] [] a):=by
 apply congrArg some;apply Frame.cfg_ext<;>try rfl
 intro k;cases k<;>rfl
lemma tK (ok:Z4):(ai Y).step (cfg Y (some (gZ Y ok)) (none,none) [] [] [])=
  some (haltList (ai Y) [ok]):=by
 apply congrArg some;apply Frame.cfg_ext<;>try rfl
 intro k;cases k<;>rfl
end ae.iS
namespace ae.iS
open Turing TM2 StateTransition
variable (Y:Type) [Z1 Y] [Z7 Y]
def hJ (xs:Z9 Y) (tail:Z9 (Z5 Y)) (b:Z9 Y):
  Z3 (ai Y).step (cfg Y (some (bd Y)) (none,none) (xs.map some++none::tail) b [])
   (some (cfg Y (some (jt Y)) (none,none) tail (xs.reverse++b) [])) (2*xs.length+2):=by
 induction xs generalizing b with
 | nil=>exact ar.a5 (sE Y (none::tail) b) (ar.bM (pk Y tail b))
 | cons z xs ih=>
  have r:=ar.a5 (sE Y (some z::(xs.map some++none::tail)) b)
   (ar.a5 (Aw Y z _ b) (ih (z::b)))
  simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r
def wQ (b:Z9 Y) (x:Z9 (Z5 Y)) (a:Z9 Y):
  Z3 (ai Y).step (cfg Y (some (jt Y)) (none,none) x b a)
   (some (cfg Y (some (gp Y true)) (none,none) x [] (b.reverse++a))) (2*b.length+2):=by
 induction b generalizing a with
 | nil=>exact ar.a5 (sC Y x [] a) (ar.bM (t9 Y x a))
 | cons z b ih=>
  have r:=ar.a5 (sC Y x (z::b) a)
   (ar.a5 (e8 Y z x b a) (ih (z::a)))
  simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r
def uR (a:Z9 Y) (ok:Z4):
  Z3 (ai Y).step (cfg Y (some (gZ Y ok)) (none,none) [] [] a)
   (some (haltList (ai Y) [ok && a.isEmpty])) (a.length+1):=by
 induction a generalizing ok with
 | nil=>simpa [FinTM2.Cfg] using ar.bM (tK Y ok)
 | cons z a ih=>simpa [FinTM2.Cfg] using ar.a5 (wf Y z a ok) (ih false)
def Bq (xs a:Z9 Y) (ok:Z4):
  Z3 (ai Y).step (cfg Y (some (gp Y ok)) (none,none) (xs.map some) [] a)
   (some (haltList (ai Y) [ok && decide (xs=a)])) (xs.length+a.length+2):=by
 induction xs generalizing a ok with
 | nil=>
  have r:=ar.a5 (wr Y ok a) (uR Y a.tail (ok && a.head?.isNone))
  have e:(ok && a.head?.isNone && a.tail.isEmpty)=(ok && decide ([]=a)):=by cases a<;>simp
  rw [e] at r
  exact {r with steps_le_m:=r.steps_le_m.trans (by simp [List.length_tail])}
 | cons x xs ih=>
  let flag:=ok && decide (some x=a.head?)
  have r:=ar.a5 (wv Y x ok xs a) (ih a.tail flag)
  have e:(flag && decide (xs=a.tail))=(ok && decide (x::xs=a)):=by
   cases a with
   | nil=>simp [flag]
   | cons y a=>simp [flag,Bool.and_assoc];rfl
  rw [e] at r
  exact {r with steps_le_m:=r.steps_le_m.trans (by simp [List.length_tail];omega)}
def gt (a b:Z9 Y):Z8 (ai Y) (gr Y (a,b)) (some [decide (a=b)]) (5*a.length+b.length+6):=by
 have x:=hJ Y a (b.map some) []
 have y:=wQ Y a.reverse (b.map some) []
 have z:=Bq Y b a true
 simp only [List.append_nil] at x
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at y
 simp only [Bool.true_and] at z
 have ab:=EvalsToInTime.trans (ai Y).step _ _ _ _ _ x y
 have r:=EvalsToInTime.trans (ai Y).step _ _ _ _ _ ab z
 change Z3 _ (initList _ _) (some (haltList _ _)) _
 rw [start,gr]
 have eq:decide (a=b)=decide (b=a):=by by_cases h:a=b<;>simp_all [eq_comm]
 rw [eq]
 exact {r with steps_le_m:=r.steps_le_m.trans (by omega)}
def c2:Z2 (gr Y) (fun b:Z4=>[b]) (fun p=>decide (p.1=p.2)) where
 tm:=ai Y
 inputAlphabet:=Equiv.refl (Z5 Y)
 outputAlphabet:=Equiv.refl Z4
 time:=5*Polynomial.X+1
 outputsFun p:=by
  obtain ⟨a,b⟩:=p
  change Z8 (ai Y) ((gr Y (a,b)).map id) (some ([decide (a=b)].map id)) _
  rw [List.map_id,List.map_id]
  let r:=gt Y a b
  exact {r with steps_le_m:=r.steps_le_m.trans (by simp [gr];omega)}
end ae.iS
namespace ae.dh
open Turing
def dB {α β δ A B:Type} {ea:α→ Z9 A} {eb:β→ Z9 B} {f:α→β}
  (u:δ→α) (m:Z2 ea eb f):
  Z2 (ea ∘ u) eb (f ∘ u):=
 {m with outputsFun:=fun z=>m.outputsFun (u z)}
end ae.dh
namespace ae.aX
open Turing
def aq {D X Y:Type} {e:D→ Z9 X} {f g:D→ Z9 Y}
  (M:Z2 e id f) (eq:∀ d,f d=g d):Z2 e id g:=by
 have aP:=funext eq
 exact aP ▸ M
lemma fS {D E F X Y Z:Type} {ea:D→ Z9 X} {eb:E→ Z9 Y} {ec:F→ Z9 Z}
  {f:D→ E} {g:E→ F} (M:Z2 ea eb f) (N:Z2 eb ec g):
  Nonempty (Z2 ea ec (g ∘ f)):=⟨hY.bQ M N⟩
def bE {D X Y Z:Type} {e:D→ Z9 X} {f:D→ Z9 Y} {g:Z9 Y→ Z9 Z}
  (M:Z2 e id f) (N:Z2 id id g):
  Z2 e id (g ∘ f):=
 Classical.choice (aX.fS M N)
def th {X Y:Type} (f:X→ Z9 Y):aC.dY Unit X Y where
 b6:=()
 action _ s:=(f s,())
 dw _:=[]
lemma Bb {X Y:Type} (f:X→ Z9 Y) (xs:Z9 X):
  aC.runFrom (th f) () xs=xs.flatMap f:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>exact congrArg (f x++·) ih
def dC {X Y:Type} [Z1 X] [Z1 Y] (f:X→ Z9 Y):
  Z2 id id (List.flatMap f):=
 aq (aC.c2 (th f)) (Bb f)
end ae.aX
namespace ae.aD
open Turing
def x8 {D E X Y:Type} [Inhabited X] [Z1 Y]
  {ea:D→ Z9 X} {eb:E→ Z9 Y} {f:D→ E} (M:Z2 ea eb f):
  Z2 (a9 ea) (a9 eb) (List.map f):=by
 exact x7 M (iY.lp M) (iY.pn M)
end ae.aD
namespace ae.bj
open Turing
open aX (aq bE dC)
def append {D X Ω:Type} [Z1 X] [Z1 Ω] {e:D→ Z9 X} {f g:D→ Z9 Ω}
  (M:Z2 e id f) (N:Z2 e id g):
  Z2 e id (fun d=>f d++g d):=by
 exact iT.append M N
def n9 (Y:Type):aC.dY Unit (Z5 Y) Y where
 b6:=()
 action _ s:=(s.toList,())
 dw _:=[]
lemma wP {Y:Type} (xs:Z9 (Z5 Y)):
  aC.runFrom (n9 Y) () xs=xs.filterMap id:=by
 induction xs with
 | nil=>rfl
 | cons s xs ih=>cases s with
  | none=>exact ih
  | some s=>exact congrArg (s::·) ih
lemma BM {D Y:Type} (e:D→ Z9 Y) (ds:Z9 D):
  (aD.a9 e ds).filterMap id=ds.flatMap e:=by
 induction ds with
 | nil=>rfl
 | cons d ds ih=>
  rw [aD.j1,List.filterMap_append]
  change ((e d).map some).filterMap id++(aD.a9 e ds).filterMap id=_
  rw [ih]
  simp
def pW {D X Y:Type} [Inhabited X] [Z1 Y] {e:D→ Z9 X} {f:D→ Z9 Y}
  (M:Z2 e id f):Z2 (aD.a9 e) id (List.flatMap f):=by
 let mw:=aD.x8 M
 let flat:=dh.dB (aD.a9 (id:Z9 Y→ Z9 Y)) (aC.c2 (n9 Y))
 let bD:=Classical.choice (aX.fS mw flat)
 apply aq bD
 intro ds
 change aC.runFrom (n9 Y) () (aD.a9 id (ds.map f))=_
 rw [wP,BM]
 rw [List.flatMap_id,List.flatMap_def (l:=ds)]
end ae.bj
namespace ae.bj
open Turing
open aX (aq bE dC)
def qw (X:Type) {Y:Type} (out:Z9 Y):aC.dY Unit X Y where
 b6:=()
 action _ _:=([],())
 dw _:=out
lemma vE {X Y:Type} (out:Z9 Y) (xs:Z9 X):
  aC.runFrom (qw X out) () xs=out:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>exact ih
def constant {D X Y:Type} [Z1 X] [Z1 Y] (e:D→ Z9 X) (out:Z9 Y):
  Z2 e id (fun _=>out):=
 aq (dh.dB e (aC.c2 (qw X out))) (fun d=>vE _ (e d))
def dy {X Y:Type} [Z1 X] [Z1 Y] (f:X→ Y):
  Z2 id id (List.map f):=
 aq (dC (fun x=>[f x])) (fun xs=>by induction xs with
  | nil=>rfl
  | cons x xs ih=>exact congrArg (f x::·) ih)
abbrev bC {D X:Type} (e:D→ Z9 X) (p:D→ Z4):=
 Z2 e id (fun d=>[p d])
def q1 (Y:Type):aC.dY Z4 (Z4⊕ Y) Y where
 b6:=false
 action b s:=match s with
  | .inl c=>([],c)
  | .inr y=>(if b then [y] else [],b)
 dw _:=[]
lemma w0 {Y:Type} (b:Z4) (xs:Z9 Y):
  aC.runFrom (q1 Y) b (xs.map Sum.inr)=if b then xs else []:=by
 induction xs with
 | nil=>cases b<;>rfl
 | cons x xs ih=>cases b with
  | false=>exact ih
  | true=>exact congrArg (x::·) ih
def g4 {D X Y:Type} [Z1 X] [Z1 Y] {e:D→ Z9 X} {p:D→ Z4} {f:D→ Z9 Y}
  (P:bC e p) (M:Z2 e id f):
  Z2 e id (fun d=>if p d then f d else []):=by
 let flag:=bE P (dy (Sum.inl:Z4→ Z4⊕ Y))
 let payload:=bE M (dy (Sum.inr:Y→ Z4⊕ Y))
 let bD:=append flag payload
 refine aq (bE bD (aC.c2 (q1 Y))) (fun d=>?_)
 exact w0 (p d) (f d)
def e5 {D X:Type} {e:D→ Z9 X} {p:D→ Z4} (P:bC e p):bC e (fun d=>!(p d)):=
 aq (bE P (dy Bool.not)) (fun _=>rfl)
def tV:aC.dY Z4 Z4 Z4 where
 b6:=true
 action state cT:=([],state && cT)
 dw state:=[state]
def bU {D X:Type} [Z1 X] {e:D→ Z9 X} {p q:D→ Z4}
  (P:bC e p) (Q:bC e q):bC e (fun d=>p d && q d):=by
 refine aq (bE (append P Q) (aC.c2 tV)) (fun d=>?_)
 change [true && p d && q d]=_
 rw [Bool.true_and]
def d3 {D X:Type} [Z1 X] {e:D→ Z9 X} {p q:D→ Z4}
  (P:bC e p) (Q:bC e q):bC e (fun d=>p d||q d):=
 aq (e5 (bU (e5 P) (e5 Q))) (fun d=>by change [!(!p d && !q d)]=[p d||q d];cases p d<;>cases q d<;>rfl)
def h5:aC.dY Z4 Z4 Z4 where
 b6:=false
 action state cT:=([],state||cT)
 dw state:=[state]
lemma tW (b:Z4) (xs:Z9 Z4):
  aC.runFrom h5 b xs=[b||xs.any id]:=by
 induction xs generalizing b with
 | nil=>cases b<;>rfl
 | cons x xs ih=>
  change aC.runFrom h5 (b||x) xs=_
  rw [ih]
  simp [Bool.or_assoc]
end ae.bj
namespace ae.lG
open Turing
open aX (aq bE dC)
open bj
abbrev At {D X:Type} (e:D→ Z9 X):=(d:D)×Fin (e d).length
def e7 {D X:Type} (e:D→ Z9 X) (p:At e):=bi.point (e p.1) p.2.val
def jr {D X:Type} (e:D→ Z9 X) (d:D):Z9 (At e):=
 (List.finRange (e d).length).map (fun i=>⟨d,i⟩)
lemma zn {D X:Type} (e:D→ Z9 X) (d:D):
  aD.bR (bi.bA (e d))=aD.a9 (e7 e) (jr e d):=by
 rw [bi.Ap]
 simp only [aD.a9,jr,List.map_map,Function.comp_def,e7]
def w3 {D X:Type} [Inhabited X] [Z1 X] (e:D→ Z9 X):
  Z2 e (aD.a9 (e7 e)) (jr e):=by
 let an:=dh.dB e (bi.c2 X)
 refine {an with outputsFun:=fun d=>?_}
 simpa only [Function.comp_apply,id_eq,zn] using an.outputsFun d
def c9 {D X Y:Type} [Inhabited X] [Z1 X] [Z1 Y] {e:D→ Z9 X}
  {f:At e→ Z9 Y} (M:Z2 (e7 e) id f):
  Z2 e id (fun d=>(jr e d).flatMap f):=by
 let nn:=aX.fS (w3 e) (pW M)
 exact Classical.choice nn
def s6 {S X Y:Type} (b6:S) (step:S→ X→ S) (bz:S→ Z9 Y):
  aC.dY S X Y where
 b6:=b6
 action q x:=([],step q x)
 dw:=bz
lemma AB {S X Y:Type} (b6 q:S) (step:S→ X→ S) (bz:S→ Z9 Y) (xs:Z9 X):
  aC.runFrom (s6 b6 step bz) q xs=bz (xs.foldl step q):=by
 induction xs generalizing q with
 | nil=>rfl
 | cons x xs ih=>exact ih _
def bd {D S X Y:Type} [Z1 S] [Z1 X] [Z1 Y] (e:D→ Z9 X)
  (q:S) (step:S→ X→ S) (bz:S→ Z9 Y):
  Z2 e id (fun d=>bz ((e d).foldl step q)):=
 aq (dh.dB e (aC.c2 (s6 q step bz)))
  (fun d=>AB _ _ _ _ (e d))
def my {X Y:Type} (f:X→ Z9 Y) (m:bi.bn X):=if m.2 then f m.1 else []
lemma uS {X Y:Type} (f:X→ Z9 Y) (xs:Z9 X):
  (xs.map bi.clear).flatMap (my f)=[]:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>exact ih
lemma yS {X Y:Type} (f:X→ Z9 Y) (xs:Z9 X) (i:Fin xs.length):
  (bi.point xs i.val).flatMap (my f)=f (xs.get i):=by
 induction xs with
 | nil=>exact Fin.elim0 i
 | cons x xs ih=>
  refine Fin.cases ?_ (fun j=>?_) i
  ·change f x++(xs.map bi.clear).flatMap (my f)=f x
   rw [uS,List.append_nil]
  ·exact ih j
def fr {D X Y:Type} [Z1 X] [Z1 Y] (e:D→ Z9 X) (f:X→ Z9 Y):
  Z2 (e7 e) id (fun p=>f ((e p.1).get p.2)):=
 aq (dh.dB (e7 e) (dC (my f))) (fun p=>yS f (e p.1) p.2)
lemma wx {X:Type} (w:Z9 X) (i:ℕ):(bi.point w i).map Prod.fst=w:=by
 induction w generalizing i with
 | nil=>rfl
 | cons x w ih=>cases i with
  | zero=>simp [bi.point,bi.du,bi.clear,List.map_map,Function.comp_def]
  | succ i=>exact congrArg (x::·) (ih i)
def gH {D X:Type} [Z1 X] (e:D→ Z9 X):
  Z2 (e7 e) e Sigma.fst:=by
 let M:=dh.dB (e7 e) (dy (Prod.fst:bi.bn X→ X))
 refine {M with outputsFun:=fun p=>?_}
 have eq:(e7 e p).map Prod.fst=e p.1:=wx _ _
 simpa only [Function.comp_apply,id_eq,eq] using M.outputsFun p
end ae.lG
namespace ae.aA
open Turing
open aX (aq bE dC)
open bj lG
abbrev bg (X:Type):=X⊕ Unit
def dV {X:Type}:bg X:=.inr ()
instance (X:Type):Inhabited (bg X):=⟨dV⟩
def cR (n:ℕ):=List.replicate n ()
abbrev aj {D X:Type} (e:D→ Z9 X) (f:D→ℕ):=Z2 e cR f
def cA {D X:Type} (e:D→ Z9 X) (d:D) (n:ℕ):Z9 (bg X):=
 (e d).map Sum.inl++List.replicate n dV
abbrev Ix {D:Type} (b:D→ℕ):=(d:D)×Fin (b d)
def aH {D X:Type} (e:D→ Z9 X) (b:D→ℕ) (q:Ix b):=cA e q.1 q.2.val
def cO {D:Type} (b:D→ℕ) (d:D):Z9 (Ix b):=(List.finRange (b d)).map (fun i=>⟨d,i⟩)
def ed {D X:Type} (e:D→ Z9 X) (b:D→ℕ) (d:D):=cA e d (b d)
def u4 {D X:Type} [Z1 X] {e:D→ Z9 X} {b:D→ℕ} (B:aj e b):
  Z2 e id (ed e b):=by
 let l:=dh.dB e (dy (Sum.inl:X→ bg X))
 let aO:Z2 e id (fun d=>cR (b d)):={B with outputsFun:=B.outputsFun}
 let r:=bE aO (dy (fun _:Unit=>(dV:bg X)))
 refine aq (append l r) (fun d=>?_)
 change (e d).map Sum.inl++(List.replicate (b d) ()).map _=_
 simp [ed,cA]
def gz (X:Type):aC.dY Z4 (bi.bn (bg X)) (Z5 (bg X)) where
 b6:=true
 action active m:=match m.1 with
  | .inl x=>([some (.inl x)],active)
  | .inr _=>(if active && !m.2 then [some dV] else [],active && !m.2)
 dw _:=[none]
def rX {X:Type} (x:X):bi.bn (bg X):=bi.clear (.inl x)
lemma Bn {X:Type} (xs:Z9 X) (tail:Z9 (bi.bn (bg X))):
  aC.runFrom (gz X) true (xs.map rX++tail)=
   (xs.map (some ∘ Sum.inl))++aC.runFrom (gz X) true tail:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>exact congrArg (some (Sum.inl x)::·) ih
lemma Bo (X:Type) (i:ℕ) (tail:Z9 (bi.bn (bg X))):
  aC.runFrom (gz X) true (List.replicate i (bi.clear dV)++tail)=
  List.replicate i (some dV)++aC.runFrom (gz X) true tail:=by
 induction i with
 | zero=>rfl
 | succ i ih=>rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append];exact congrArg (some dV::·) ih
lemma A9 (X:Type) (i:ℕ):
  aC.runFrom (gz X) false (List.replicate i (bi.clear dV))=[none]:=by
 induction i with
 | zero=>rfl
 | succ i ih=>rw [List.replicate_succ];exact ih
lemma zl {A:Type} (xs ys:Z9 A) (j:ℕ):
  bi.point (xs++ys) (xs.length+j)=xs.map bi.clear++bi.point ys j:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>
  rw [List.length_cons,Nat.succ_add,List.cons_append,List.map_cons,List.cons_append]
  exact congrArg (bi.clear x::·) ih
lemma zm {A:Type} (a:A) (i k:ℕ):
  bi.point (List.replicate (i+1+k) a) i=List.replicate i (bi.clear a)++bi.du a::List.replicate k (bi.clear a):=by
 induction i with
 | zero=>rw [Nat.zero_add,Nat.one_add,List.replicate_succ];simp [bi.point]
 | succ i ih=>
  rw [show i.succ+1+k=(i+1+k)+1 by omega,List.replicate_succ,List.replicate_succ (n:=i)]
  exact congrArg (bi.clear a::·) ih
def i2 {X:Type} (xs:Z9 (bg X)):=xs.map some++[none]
lemma Bm {D X:Type} (e:D→ Z9 X) (d:D) (n i:ℕ) (hi:i< n):
  aC.run (gz X) (bi.point (cA e d n) ((e d).length+i))=i2 (cA e d i):=by
 let k:=n-(i+1)
 have hn:n=i+1+k:=by dsimp [k];omega
 rw [cA,show (e d).length=((e d).map (Sum.inl:X→ bg X)).length by simp,zl,hn,zm]
 change aC.runFrom (gz X) true (((e d).map Sum.inl).map bi.clear++_)=_
 have h:((e d).map (Sum.inl:X→ bg X)).map bi.clear=(e d).map rX:=by rw [List.map_map];rfl
 rw [h,Bn,Bo]
 change (e d).map (some ∘ Sum.inl)++(List.replicate i (some dV)++aC.runFrom (gz X) false (List.replicate k (bi.clear dV)))=_
 rw [A9]
 simp [i2,cA,List.map_append,List.map_map,List.append_assoc]
def j7 {X:Type}:bg X→ Z4
 | .inl _=>false
 | .inr _=>true
def h7 {D X:Type} (e:D→ Z9 X) (b:D→ℕ) (p:At (ed e b)):Z9 (Z5 (bg X)):=
 if j7 ((ed e b p.1).get p.2) then
  aC.run (gz X) (e7 (ed e b) p) else []
def t6 {D X:Type} [Z1 X] (e:D→ Z9 X) (b:D→ℕ):
  Z2 (e7 (ed e b)) id (h7 e b):=
 g4 (fr (ed e b) (fun c=>[j7 c]))
  (dh.dB (e7 (ed e b)) (aC.c2 (gz X)))
end ae.aA
namespace ae.aA
open Turing
open aX (aq bE dC)
open bj lG
lemma ti {D X:Type} (e:D→ Z9 X) (b:D→ℕ) (d:D):
  (ed e b d).length=(e d).length+b d:=by simp [ed,cA]
def d4 {D X:Type} (e:D→ Z9 X) (d:D) (j:ℕ):=
 if j<(e d).length then [] else i2 (cA e d (j-(e d).length))
lemma t7 {D X:Type} (e:D→ Z9 X) (b:D→ℕ) (p:At (ed e b)):
  h7 e b p=d4 e p.1 p.2.val:=by
 obtain ⟨d,j⟩:=p
 have size:j.val<(e d).length+b d:=j.isLt.trans_le (ti e b d).le
 by_cases h:j.val<(e d).length
 ·have ht:j7 ((ed e b d).get j)=false:=by
   change j7 (((e d).map Sum.inl++List.replicate (b d) dV)[j.val]'j.isLt)=false
   erw [List.getElem_append_left (by simpa using h),List.getElem_map];rfl
  simp only [h7,ht,Bool.false_eq_true,if_false,d4,if_pos h]
 ·have ht:j7 ((ed e b d).get j)=true:=by
   change j7 (((e d).map Sum.inl++List.replicate (b d) dV)[j.val]'j.isLt)=true
   erw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h),List.getElem_replicate];rfl
  simp only [h7,ht,if_true,d4,if_neg h]
  let k:=j.val-(e d).length
  have eq:j.val=(e d).length+k:=by dsimp [k];omega
  change aC.run (gz X) (bi.point (cA e d (b d)) j.val)=i2 (cA e d k)
  conv_lhs=>rw [eq]
  exact Bm e d _ _ (by dsimp [k];omega)
lemma mc {Y:Type} (n:ℕ) (f:ℕ→ Z9 Y):
  (List.finRange n).flatMap (fun i=>f i.val)=(List.range n).flatMap f:=by
 have h:(List.finRange n).map Fin.val=List.range n:=by
  apply List.ext_getElem
  ·simp
  ·intro i hi hj;simp
 rw [←h,List.flatMap_map]
lemma zx {D X:Type} (e:D→ Z9 X) (d:D) (n:ℕ):
  (List.range ((e d).length+n)).flatMap (d4 e d)=(List.range n).flatMap (fun i=>i2 (cA e d i)):=by
 rw [List.range_add,List.flatMap_append,List.flatMap_map]
 have skip:(List.range (e d).length).flatMap (d4 e d)=[]:=by
  apply List.flatMap_eq_nil_iff.mpr
  intro j hj;simp [d4,List.mem_range.mp hj]
 rw [skip,List.nil_append]
 congr 1
 funext j
 simp [d4]
lemma xn {D X:Type} (e:D→ Z9 X) (b:D→ℕ) (d:D):
  (jr (ed e b) d).flatMap (h7 e b)=aD.a9 (aH e b) (cO b d):=by
 have first:(jr (ed e b) d).flatMap (h7 e b)=
   (List.finRange (ed e b d).length).flatMap (fun j=>d4 e d j.val):=by
  rw [jr,List.flatMap_map]
  congr 1
  funext j;exact t7 e b ⟨d,j⟩
 have last:aD.a9 (aH e b) (cO b d)=
   (List.finRange (b d)).flatMap (fun j=>i2 (cA e d j.val)):=by
  simp only [aD.a9,aD.bR,cO,List.map_map,List.flatMap_map]
  rfl
 rw [first,last,mc _ (d4 e d),mc _ (fun j=>i2 (cA e d j)),ti,zx]
def xl {D X:Type} [Z1 X] {e:D→ Z9 X} {b:D→ℕ} (B:aj e b):
  Z2 e (aD.a9 (aH e b)) (cO b):=by
 let gr:=u4 B
 let gb:Z2 e (ed e b) id:={gr with outputsFun:=gr.outputsFun}
 let bd:=c9 (t6 e b)
 let bD:=Classical.choice (aX.fS gb bd)
 refine {bD with outputsFun:=fun d=>?_}
 simpa only [Function.comp_apply,id_eq,xn] using bD.outputsFun d
def co {D:Type} {Y:Type} (b:D→ℕ) (dE:Ix b→ Z9 Y) (d:D):=
 (List.finRange (b d)).flatMap fun i=>dE ⟨d,i⟩
def fs {D X Y:Type} [Z1 X] [Z1 Y] {e:D→ Z9 X} {b:D→ℕ}
  {f:Ix b→ Z9 Y} (B:aj e b) (M:Z2 (aH e b) id f):
  Z2 e id (co b f):=by
 let bD:=Classical.choice (aX.fS (xl B) (pW M))
 refine aq bD (fun d=>?_)
 change ((List.finRange (b d)).map _).flatMap f=_
 rw [List.flatMap_map];rfl
end ae.aA
namespace ae.aT
open Turing
open aX (aq bE dC)
open bj aA
def aO {D X:Type} {e:D→ Z9 X} {f:D→ℕ} (M:aj e f):
  Z2 e id (fun d=>cR (f d)):={M with outputsFun:=M.outputsFun}
def gb {D X:Type} {e:D→ Z9 X} {f:D→ℕ} (M:Z2 e id (fun d=>cR (f d))):
  aj e f:={M with outputsFun:=M.outputsFun}
lemma BL (xs:Z9 Unit):xs=cR xs.length:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>cases a;exact congrArg (()::·) ih
def me {D X:Type} {e:D→ Z9 X} {f:D→ℕ} {out:D→ Z9 Unit}
  (M:Z2 e id out) (h:∀ d,(out d).length=f d):aj e f:=
 gb (aq M (fun d=>(BL (out d)).trans (congrArg cR (h d))))
def bq {D X:Type} [Z1 X] (e:D→ Z9 X) (n:ℕ):aj e (fun _=>n):=
 gb (constant e (cR n))
def size {D X:Type} [Z1 X] (e:D→ Z9 X):aj e (fun d=>(e d).length):=
 me (dh.dB e (dy (fun _:X=>()))) (fun _=>List.length_map ..)
def add {D X:Type} [Z1 X] {e:D→ Z9 X} {f g:D→ℕ} (F:aj e f) (G:aj e g):
  aj e (fun d=>f d+g d):=
 me (append (aO F) (aO G)) (fun _=>by simp [cR])
def l3 {X:Type}:bg X→ Z9 X
 | .inl x=>[x]
 | .inr _=>[]
def j8 {X:Type}:bg X→ Z9 Unit
 | .inl _=>[]
 | .inr _=>[()]
lemma t5 {X:Type} (xs:Z9 X):(xs.map Sum.inl).flatMap l3=xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>exact congrArg (x::·) ih
lemma pV {X:Type} (xs:Z9 X):(xs.map Sum.inl).flatMap j8=[]:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>exact ih
lemma Bt (X:Type) (i:ℕ):(List.replicate i (dV:bg X)).flatMap l3=[]:=by
 induction i with
 | zero=>rfl
 | succ i ih=>exact ih
lemma tv (X:Type) (i:ℕ):(List.replicate i (dV:bg X)).flatMap j8=cR i:=by
 induction i with
 | zero=>rfl
 | succ i ih=>exact congrArg (()::·) ih
def cP {D X:Type} [Z1 X] (e:D→ Z9 X) (b:D→ℕ):
  Z2 (aH e b) e Sigma.fst:=by
 let M:=dh.dB (aH e b) (dC l3)
 refine {M with outputsFun:=fun q=>?_}
 have eq:(aH e b q).flatMap l3=e q.1:=by
  rw [aA.aH,cA,List.flatMap_append,t5,Bt,List.append_nil]
 simpa only [Function.comp_apply,id_eq,eq] using M.outputsFun q
def bV {D X:Type} [Z1 X] (e:D→ Z9 X) (b:D→ℕ):
  aj (aH e b) (fun q=>q.2.val):=by
 apply gb
 refine aq (dh.dB (aH e b) (dC j8)) (fun q=>?_)
 change (aH e b q).flatMap j8=_
 rw [aA.aH,cA,List.flatMap_append,pV,tv,List.nil_append]
def aw {D X E Y:Type} [Z1 X] {e:D→ Z9 X} {o:E→ Z9 Y} {f:D→ E}
  (b:D→ℕ) (M:Z2 e o f):
  Z2 (aH e b) o (fun q=>f q.1):=by
 let bD:=aX.fS (cP e b) M
 exact Classical.choice bD
lemma uX {D Y:Type} (b:D→ℕ) (f:D→ Z9 Y) (d:D):
  (co b (fun q=>f q.1) d).length=b d*(f d).length:=by
 simp [co,List.length_flatMap]
def mul {D X:Type} [Z1 X] {e:D→ Z9 X} {f g:D→ℕ} (F:aj e f) (G:aj e g):
  aj e (fun d=>f d*g d):=by
 let dE:=aw f (aO G)
 refine me (fs F dE) (fun d=>?_)
 rw [uX f (fun d=>cR (g d)) d]
 simp [cR]
def oA {D X Y:Type} [Z1 X] [Z1 Y] [Z7 Y] {e:D→ Z9 X} {f g:D→ Z9 Y}
  (F:Z2 e id f) (G:Z2 e id g):bC e (fun d=>decide (f d=g d)):=by
 let l:=bE F (dy (some:Y→ Z5 Y))
 let r:=bE G (dy (some:Y→ Z5 Y))
 let enc:=append (append l (constant e [none])) r
 let align:=aq enc (g:=fun d=>iS.gr Y (f d,g d)) (fun d=>by
  change ((f d).map some++[none])++(g d).map some=_
  simp [iS.gr,List.append_assoc])
 let paired:Z2 e (iS.gr Y) (fun d=>(f d,g d)):=
  {align with outputsFun:=align.outputsFun}
 let bD:=hY.bQ paired (iS.c2 Y)
 exact {bD with outputsFun:=bD.outputsFun}
def bu {D X:Type} [Z1 X] {e:D→ Z9 X} {f g:D→ℕ} (F:aj e f) (G:aj e g):
  bC e (fun d=>decide (f d=g d)):=by
 refine aq (oA (aO F) (aO G)) (fun d=>?_)
 change [decide (cR (f d)=cR (g d))]=_
 have eq:cR (f d)=cR (g d)↔f d=g d:=by
  constructor
  ·intro h;simpa [cR] using congrArg List.length h
  ·exact congrArg cR
 simp only [eq]
end ae.aT
namespace ae.aT
open Turing
open bj aA
open aX (aq bE)
def l6 {D X:Type} [Z1 X] {e:D→ Z9 X} {b:D→ℕ} {p:Ix b→ Z4}
  (B:aj e b) (P:bC (aA.aH e b) p):
  bC e (fun d=>(List.finRange (b d)).any fun i=>p ⟨d,i⟩):=by
 let kG:=fs B P
 refine aq (bE kG (aC.c2 h5)) (fun d=>?_)
 change aC.runFrom h5 false (co b (fun q=>[p q]) d)=_
 rw [tW]
 simp [co]
def lt {D X:Type} [Z1 X] {e:D→ Z9 X} {f g:D→ℕ} (F:aj e f) (G:aj e g):
  bC e (fun d=>decide (f d< g d)):=by
 let cw:=bu (bV e g) (aw g F)
 refine aq (l6 G cw) (fun d=>?_)
 apply congrArg List.singleton
 apply Bool.eq_iff_iff.mpr
 simp only [List.any_eq_true,List.mem_finRange,decide_eq_true_eq,true_and]
 constructor
 ·rintro ⟨i,eq⟩;exact eq ▸ i.isLt
 ·intro h;exact ⟨⟨f d,h⟩,rfl⟩
def le {D X:Type} [Z1 X] {e:D→ Z9 X} {f g:D→ℕ} (F:aj e f) (G:aj e g):
  bC e (fun d=>decide (f d≤ g d)):=by
 refine aq (e5 (lt G F)) (fun d=>?_)
 change [!decide (g d< f d)]=[decide (f d≤ g d)]
 by_cases h:f d≤ g d<;>simp_all
def count {D X:Type} [Z1 X] {e:D→ Z9 X} {b:D→ℕ} {p:Ix b→ Z4}
  (B:aj e b) (P:bC (aA.aH e b) p):
  aj e (fun d=>(List.finRange (b d)).countP fun i=>p ⟨d,i⟩):=by
 let bz:=g4 P (constant (aA.aH e b) [()])
 refine me (fs B bz) (fun d=>?_)
 change ((List.finRange (b d)).flatMap (fun i=>if p ⟨d,i⟩ then [()] else [])).length=_
 generalize List.finRange (b d)=xs
 induction xs with
 | nil=>rfl
 | cons x xs ih=>by_cases h:p ⟨d,x⟩=true<;>simp [List.flatMap_cons,h,ih]
lemma ta {A Y:Type} [Z7 A] (xs:Z9 A) (x:A) (v:A→ Z9 Y)
  (nd:xs.Nodup) (mem:x∈xs):xs.flatMap (fun i=>if i=x then v i else [])=v x:=by
 induction xs with
 | nil=>cases mem
 | cons y ys ih=>
  obtain ⟨fresh,unique⟩:=List.nodup_cons.mp nd
  by_cases h:y=x
  ·subst y
   have tail:ys.flatMap (fun i=>if i=x then v i else [])=[]:=
    List.flatMap_eq_nil_iff.mpr fun z hz=>by
     have ne:z≠x:=fun e=>fresh (e ▸ hz)
     simp only [if_neg ne]
   simp [List.flatMap_cons,tail]
  ·have later:=(List.mem_cons.mp mem).resolve_left (Ne.symm h)
   simp [List.flatMap_cons,h,ih unique later]
def l9 {D X:Type} [Z1 X] {e:D→ Z9 X} {b f:D→ℕ} {p:Ix b→ Z4}
  (B:aj e b) (P:bC (aA.aH e b) p) (small:∀ d,f d< b d)
  (spec:∀ q:Ix b,p q=true↔q.2.val=f q.1):aj e f:=by
 let bz:=g4 P (aO (bV e b))
 refine gb (aq (fs B bz) (fun d=>?_))
 let k:Fin (b d):=⟨f d,small d⟩
 have eq (i:Fin (b d)):p ⟨d,i⟩=true↔i=k:=(spec ⟨d,i⟩).trans (show i.val=k.val↔i=k from Fin.ext_iff.symm)
 change (List.finRange (b d)).flatMap (fun i=>if p ⟨d,i⟩ then cR i.val else [])=cR (f d)
 simp only [eq]
 exact ta _ k (fun i=>cR i.val) (List.nodup_finRange _) (List.mem_finRange _)
def succ {D X:Type} [Z1 X] {e:D→ Z9 X} {f:D→ℕ} (F:aj e f):
  aj e (fun d=>f d+1):=add F (bq e 1)
def branch {D X:Type} [Z1 X] {e:D→ Z9 X} {p:D→ Z4} {f g:D→ℕ}
  (P:bC e p) (F:aj e f) (G:aj e g):aj e (fun d=>if p d then f d else g d):=by
 refine gb (aq (append (g4 P (aO F)) (g4 (e5 P) (aO G))) (fun d=>?_))
 cases p d<;>simp
end ae.aT
namespace ae.aT
open Turing bj aA
open aX (aq)
def sub {D X:Type} [Z1 X] {e:D→ Z9 X} {f g:D→ℕ} (F:aj e f) (G:aj e g):
  aj e (fun d=>f d-g d):=by
 let bound:=fun d=>f d+1
 let i:=bV e bound
 let a:=aw bound F
 let b:=aw bound G
 let zero:=bq (aA.aH e bound) 0
 let cw:=d3 (bU (le a b) (bu i zero)) (bu (add i b) a)
 refine l9 (succ F) cw (fun d=>by omega) (fun q=>?_)
 change (decide (f q.1≤ g q.1) && decide (q.2.val=0)||decide (q.2.val+g q.1=f q.1))=true↔_
 simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq];omega
lemma zM (a b i:ℕ):
  (b=0∧i=0∨0< b∧i*b≤ a∧a<(i+1)*b)↔i=a/b:=by
 by_cases eq:b=0
 ·subst b;simp
 ·have pos:=Nat.pos_of_ne_zero eq
  simp only [eq,false_and,false_or,pos,true_and]
  constructor
  ·rintro ⟨lo,hi⟩;exact (Nat.div_eq_of_lt_le lo hi).symm
  ·rintro rfl
   exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)⟩
def div {D X:Type} [Z1 X] {e:D→ Z9 X} {f g:D→ℕ} (F:aj e f) (G:aj e g):
  aj e (fun d=>f d/g d):=by
 let bound:=fun d=>f d+1
 let i:=bV e bound
 let a:=aw bound F
 let b:=aw bound G
 let zero:=bq (aA.aH e bound) 0
 let none:=bU (bu b zero) (bu i zero)
 let some:=bU (lt zero b) (bU (le (mul i b) a) (lt a (mul (succ i) b)))
 refine l9 (succ F) (d3 none some) (fun d=>Nat.lt_succ_of_le (Nat.div_le_self _ _)) (fun q=>?_)
 change (decide (g q.1=0) && decide (q.2.val=0)||
  (decide (0< g q.1) && (decide (q.2.val*g q.1≤ f q.1) && decide (f q.1<(q.2.val+1)*g q.1))))=true↔_
 simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
 exact zM _ _ _
def mod {D X:Type} [Z1 X] {e:D→ Z9 X} {f g:D→ℕ} (F:aj e f) (G:aj e g):
  aj e (fun d=>f d%g d):=by
 let M:=sub F (mul G (div F G))
 have eq:(fun d=>f d-g d*(f d/g d))=(fun d=>f d%g d):=by
  funext d
  have h:=Nat.mod_add_div (f d) (g d)
  omega
 exact eq ▸ M
end ae.aT
namespace ae.fz
open Turing
open bj aA lG
open aX (aq bE)
open aT (aO)
def oh (X:Type):aC.dY Z4 (bi.bn X) Unit where
 b6:=true
 action b m:=(if b && !m.2 then [()] else [],b && !m.2)
 dw _:=[]
lemma wA {X:Type} (xs:Z9 (bi.bn X)):
  aC.runFrom (oh X) false xs=[]:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>exact ih
lemma zj {X:Type} (xs:Z9 X) (i:Fin xs.length):
  aC.runFrom (oh X) true (bi.point xs i.val)=cR i.val:=by
 induction xs with
 | nil=>exact Fin.elim0 i
 | cons x xs ih=>
  refine Fin.cases ?_ (fun j=>?_) i
  ·exact wA _
  ·exact congrArg (()::·) (ih j)
def zk {D X:Type} [Z1 X] (e:D→ Z9 X):
  aj (e7 e) (fun q=>q.2.val):=by
 apply aT.gb
 refine aq (dh.dB (e7 e) (aC.c2 (oh X))) (fun q=>?_)
 exact zj (e q.1) q.2
def xY {D E X Y:Type} [Z1 X] {e:D→ Z9 X} {o:E→ Z9 Y} {f:D→ E}
  (M:Z2 e o f):Z2 (e7 e) o (fun q=>f q.1):=by
 let bD:=aX.fS (gH e) M
 exact Classical.choice bD
lemma BK {X Y:Type} (xs:Z9 X) (k:ℕ) (bz:X→ Z9 Y):
  (List.finRange xs.length).flatMap (fun i=>if i.val=k then bz (xs.get i) else [])=
  xs[k]?.elim [] bz:=by
 by_cases h:k< xs.length
 ·let j:Fin xs.length:=⟨k,h⟩
  have eq (i:Fin xs.length):i.val=k↔i=j:=(show i.val=j.val↔i=j from Fin.ext_iff.symm)
  rw [List.getElem?_eq_getElem h]
  simp only [eq,Option.elim_some]
  exact aT.ta _ j (fun i=>bz (xs.get i)) (List.nodup_finRange _) (List.mem_finRange _)
 ·rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
  apply List.flatMap_eq_nil_iff.mpr
  intro i _
  have ne:i.val≠k:=fun eq=>h (eq ▸ i.isLt)
  simp only [if_neg ne]
def h6 {D X Y:Type} [Z1 X] [Inhabited X] [Z1 Y] {e:D→ Z9 X} {f:D→ℕ}
  (F:aj e f) (bz:X→ Z9 Y):
  Z2 e id (fun d=>(e d)[f d]?.elim [] bz):=by
 let gJ:=aT.bu (zk e) (xY F)
 let take:=g4 gJ (fr e bz)
 refine aq (c9 take) (fun d=>?_)
 change ((List.finRange (e d).length).map _).flatMap _=_
 rw [List.flatMap_map]
 simpa only [Function.comp_apply,decide_eq_true_eq] using BK (e d) (f d) bz
end ae.fz
namespace ae.fz
open Turing
open bj aA
open aX (aq bE dC)
def pair {Y:Type} (p:Z9 Y×ℕ):=cA Prod.fst p p.2
def y1 (Y:Type) [Z1 Y]:aj (@pair Y) Prod.snd:=by
 apply aT.gb
 refine aq (dh.dB pair (dC (@aT.j8 Y))) (fun p=>?_)
 change (cA Prod.fst p p.2).flatMap aT.j8=cR p.2
 rw [cA,List.flatMap_append,aT.pV,aT.tv,List.nil_append]
def n2 {Y Z:Type} (f:Y→ Z9 Z):bg Y→ Z9 Z
 | .inl y=>f y
 | .inr _=>[]
lemma y3 {Y Z:Type} (xs:Z9 Y) (i:ℕ) (bz:Y→ Z9 Z):
  (pair (xs,i))[i]?.elim [] (n2 bz)=xs[i]?.elim [] bz:=by
 by_cases bW:i< xs.length
 ·have valid':i<(pair (xs,i)).length:=by simp [pair,cA];omega
  rw [List.getElem?_eq_getElem valid',List.getElem?_eq_getElem bW]
  change n2 bz ((xs.map Sum.inl++List.replicate i dV)[i]'valid')=_
  erw [List.getElem_append_left (by simpa using bW),List.getElem_map];rfl
 ·rw [List.getElem?_eq_none (Nat.le_of_not_lt bW)]
  unfold pair cA
  simp only [List.getElem?_append,List.length_map,if_neg bW]
  cases h:(List.replicate i (dV:bg Y))[i-xs.length]? with
  | none=>rfl
  | some s=>
   have mem:=List.mem_of_getElem? h
   have eq:=List.eq_of_mem_replicate mem
   subst s;rfl
def load {D X Y:Type} [Z1 X] [Z1 Y] {e:D→ Z9 X} {w:D→ Z9 Y} {i:D→ℕ}
  (W:Z2 e id w) (I:aj e i):
  Z2 e pair (fun d=>(w d,i d)):=by
 let l:=bE W (dy (Sum.inl:Y→ bg Y))
 let r:=bE (aT.aO I) (dy (fun _:Unit=>(dV:bg Y)))
 let enc:=aq (append l r) (g:=fun d=>pair (w d,i d)) (fun d=>by
  change (w d).map Sum.inl++(List.replicate (i d) ()).map _=_
  simp [pair,cA])
 exact {enc with outputsFun:=enc.outputsFun}
def g7 {D X Y Z:Type} [Z1 X] [Z1 Y] [Z1 Z] {e:D→ Z9 X} {w:D→ Z9 Y} {i:D→ℕ}
  (W:Z2 e id w) (I:aj e i) (bz:Y→ Z9 Z):
  Z2 e id (fun d=>(w d)[i d]?.elim [] bz):=by
 let get:=h6 (y1 Y) (n2 bz)
 let bD:=Classical.choice (aX.fS (load W I) get)
 exact aq bD (fun d=>y3 (w d) (i d) bz)
def cT {D X:Type} [Z1 X] {e:D→ Z9 X} {w:D→ Z9 Z4} {i:D→ℕ}
  (W:Z2 e id w) (I:aj e i):
  bC e (fun d=>(w d)[i d]?.getD false):=by
 let read:=g7 W I (fun b=>[b])
 refine aq (bE read (aC.c2 h5)) (fun d=>?_)
 change aC.runFrom h5 false ((w d)[i d]?.elim [] (fun b=>[b]))=[(w d)[i d]?.getD false]
 cases (w d)[i d]? with
 | none=>rfl
 | some b=>cases b<;>rfl
end ae.fz
namespace ae.cc
open Turing bj aA aT
open aX (aq)
def cO (p:ℕ→ Z4) (b:ℕ):=(List.range b).filter p
def count (p:ℕ→ Z4) (b:ℕ):=(cO p b).length
def nth (p:ℕ→ Z4) (b k:ℕ):=(cO p b)[k]?.getD 0
lemma eZ {p:ℕ→ Z4} {b i:ℕ}:i∈cO p b↔i< b∧p i=true:=by
 simp [cO]
lemma m1 {p:ℕ→ Z4} {i b:ℕ} (hi:i< b) (hp:p i=true):
  (cO p b)[count p i]?=some i:=by
 let k:=b-(i+1)
 have split:b=(i+1)+k:=by dsimp [k];omega
 have words:cO p b=cO p i++i::((List.range k).map (i+1+·)).filter p:=by
  rw [split,cO,List.range_add,List.range_succ,List.filter_append,List.filter_append]
  simp [cO,hp,List.append_assoc]
 rw [words]
 simp [count]
lemma mt {p:ℕ→ Z4} {b k i:ℕ}:
  (cO p b)[k]?=some i↔i< b∧p i=true∧count p i=k:=by
 constructor
 ·intro h
  obtain ⟨hi,hp⟩:=eZ.mp (List.mem_of_getElem? h)
  have eq:=(m1 hi hp).trans h.symm
  have hk:count p i<(cO p b).length:=by
   by_contra! nh
   have no:=List.getElem?_eq_none nh
   rw [m1 hi hp] at no;cases no
  exact ⟨hi,hp,(List.getElem?_inj hk ((List.nodup_range.filter _))).mp eq⟩
 ·rintro ⟨hi,hp,rfl⟩;exact m1 hi hp
lemma yJ (p:ℕ→ Z4) (b k:ℕ):nth p b k< b+1:=by
 unfold nth
 cases h:(cO p b)[k]? with
 | none=>simp
 | some i=>exact Nat.lt_succ_of_lt (mt.mp h).1
lemma yK (p:ℕ→ Z4) (b k i:ℕ):
  (count p b≤ k∧i=0∨i< b∧p i=true∧count p i=k)↔i=nth p b k:=by
 unfold nth
 cases h:(cO p b)[k]? with
 | none=>
  have out:count p b≤ k:=List.getElem?_eq_none_iff.mp h
  have no:¬(i< b∧p i=true∧count p i=k):=by
   intro t;have yes:=mt.mpr t;rw [h] at yes;cases yes
  simp [out,no]
 | some j=>
  have inBounds:k< count p b:=by
   by_contra! out
   have no:(cO p b)[k]?=none:=List.getElem?_eq_none out
   rw [h] at no;cases no
  rw [←mt,h]
  simp [Nat.not_le_of_lt inBounds,eq_comm]
structure kA {D X:Type} (e:D→ Z9 X) (p:D→ℕ→ Z4) where
 cw:∀ {C A:Type} [Z1 A] {enc:C→ Z9 A} {an:C→ D} {j:C→ℕ},
  Z2 enc e an→ aj enc j→ bC enc (fun c=>p (an c) (j c))
def mY {D X C A:Type} [Z1 A] {e:D→ Z9 X} {p:D→ℕ→ Z4}
  (P:kA e p) {enc:C→ Z9 A} {b:C→ℕ} {s:C→ D}
  (S:Z2 enc e s) (B:aj enc b):
  aj enc (fun c=>count (p (s c)) (b c)):=by
 let cw:=P.cw (aw b S) (bV enc b)
 let M:=aT.count B cw
 have eq (c:C):(List.finRange (b c)).countP (fun i=>p (s c) i.val)=count (p (s c)) (b c):=by
  have vals:(List.finRange (b c)).map Fin.val=List.range (b c):=by
   apply List.ext_getElem
   ·simp
   ·intro i hi hj;simp
  rw [count,cO,←vals,←List.countP_eq_length_filter,List.countP_map]
  rfl
 exact funext eq ▸ M
def s9 {D X C A:Type} [Z1 A] {e:D→ Z9 X} {p:D→ℕ→ Z4}
  (P:kA e p) {enc:C→ Z9 A} {b k:C→ℕ} {s:C→ D}
  (S:Z2 enc e s) (B:aj enc b) (K:aj enc k):
  aj enc (fun c=>nth (p (s c)) (b c) (k c)):=by
 let bound:=fun c=>b c+1
 let i:=bV enc bound
 let an:=aw bound S
 let zero:=bq (aA.aH enc bound) 0
 let endAt:=aw bound B
 let desired:=aw bound K
 let missing:=bU (le (mY P an endAt) desired) (bu i zero)
 let found:=bU (lt i endAt) (bU (P.cw an i) (bu (mY P an i) desired))
 refine l9 (succ B) (d3 missing found) (fun c=>yJ _ _ _) (fun q=>?_)
 change (decide (count (p (s q.1)) (b q.1)≤ k q.1) && decide (q.2.val=0)||
  (decide (q.2.val< b q.1) && (p (s q.1) q.2.val && decide (count (p (s q.1)) q.2.val=k q.1))))=true↔_
 simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
 exact yK _ _ _ _
end ae.cc
namespace ae.hX
open aA
structure gh (D:Type) where
 n:D→ℕ
 vbound:D→ℕ
 pbound:D→ℕ
 vertex:(d:D)→ Fin (vbound d)→ Z5 (Fin (n d))
 vertex_order:∀ d,(List.finRange (vbound d)).filterMap (vertex d)=List.finRange (n d)
 dI:(d:D)→ Fin (pbound d)→ Z5 (Fin 4→ Fin (n d))
 edge:(d:D)→ Fin (n d)→ Fin (n d)→ Z4
namespace gh
variable {D:Type} (L:gh D)
def ep (d:D):=(List.finRange (L.pbound d)).filterMap (L.dI d)
def g5 (q:Ix L.vbound):=(L.vertex q.1 q.2).elim [] (fun _=>[true])
def gk (q:Ix L.vbound):=L.vbound q.1
def gj (q:Ix L.pbound):=L.vbound q.1
def bP (q:Ix L.gk):Z9 Z4:=
 (L.vertex q.1.1 q.1.2).elim [] fun u=>(L.vertex q.1.1 q.2).elim [] fun v=>[L.edge q.1.1 u v]
def cJ (j:Fin 4) (q:Ix L.gj):Z9 Z4:=
 (L.dI q.1.1 q.1.2).elim [] fun p=>(L.vertex q.1.1 q.2).elim [] fun v=>[decide (v=p j)]
def cV (q:Ix L.vbound):=co L.gk L.bP q
def jk (j:Fin 4) (q:Ix L.pbound):=co L.gj (L.cJ j) q
def iu (q:Ix L.pbound):=L.jk 0 q++L.jk 1 q++L.jk 2 q++L.jk 3 q
def cn (d:D):=co L.vbound L.g5 d++[false]++co L.vbound L.cV d++co L.pbound L.iu d
lemma e9 {A B Y:Type} (xs:Z9 A) (get:A→ Z5 B) (f:B→ Z9 Y):
  xs.flatMap (fun x=>(get x).elim [] f)=(xs.filterMap get).flatMap f:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
  cases h:get x<;>simp [List.flatMap_cons,h,ih]
lemma nf {A Y:Type} (xs:Z9 A) (f:A→ Y):xs.flatMap (fun x=>[f x])=xs.map f:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>exact congrArg (f x::·) ih
lemma xh (d:D):co L.vbound L.g5 d=List.replicate (L.n d) true:=by
 change (List.finRange (L.vbound d)).flatMap (fun i=>(L.vertex d i).elim [] (fun _=>[true]))=_
 rw [e9,L.vertex_order,nf _ (fun _=>true)]
 simp
lemma Al (d:D) (i:Fin (L.vbound d)):
  L.cV ⟨d,i⟩=(L.vertex d i).elim [] (fun u=>(List.finRange (L.n d)).map (L.edge d u)):=by
 unfold cV co bP gk
 cases h:L.vertex d i with
 | none=>simp [h]
 | some u=>
  simp only [h,Option.elim_some]
  rw [e9,L.vertex_order,nf]
lemma yh (d:D):co L.vbound L.cV d=
  (List.finRange (L.n d)).flatMap (fun u=>(List.finRange (L.n d)).map (L.edge d u)):=by
 simp only [co,L.Al]
 rw [e9,L.vertex_order]
lemma yQ (j:Fin 4) (d:D) (i:Fin (L.pbound d)):
  L.jk j ⟨d,i⟩=(L.dI d i).elim [] (fun p=>(List.finRange (L.n d)).map (fun v=>decide (v=p j))):=by
 unfold jk co cJ gj
 cases h:L.dI d i with
 | none=>simp [h]
 | some p=>
  simp only [h,Option.elim_some]
  rw [e9 _ (L.vertex d) (fun v=>[decide (v=p j)]),L.vertex_order,nf _ (fun v=>decide (v=p j))]
lemma xM (d:D) (i:Fin (L.pbound d)):
  L.iu ⟨d,i⟩=(L.dI d i).elim [] (fun p=>(List.finRange 4).flatMap fun j=>
   (List.finRange (L.n d)).map fun v=>decide (v=p j)):=by
 simp only [iu,yQ]
 cases h:L.dI d i with
 | none=>rfl
 | some p=>
  change (_++_++_++_)=List.flatMap _ [0,1,2,3]
  simp [List.append_assoc]
lemma za (d:D):co L.pbound L.iu d=(L.ep d).flatMap (fun p=>
  (List.finRange 4).flatMap fun j=>(List.finRange (L.n d)).map fun v=>decide (v=p j)):=by
 simp only [co,L.xM,ep]
 rw [e9]
lemma tI (d:D):L.cn d=List.replicate (L.n d) true++[false]++
  ((List.finRange (L.n d)).flatMap (fun u=>(List.finRange (L.n d)).map (L.edge d u)))++
  ((L.ep d).flatMap (fun p=>(List.finRange 4).flatMap fun j=>
   (List.finRange (L.n d)).map fun v=>decide (v=p j))):=by
 rw [cn,xh,yh,za]
lemma zX (d:D) (G:SimpleGraph (Fin (L.n d))) (cZ:∀ u v,L.edge d u v=true↔G.Adj u v):
  L.cn d=OMA.S_mo_267038.encode G (L.ep d):=by
 classical
 have eq (u:Fin (L.n d)):L.edge d u=(fun v=>decide (G.Adj u v)):=by
  funext v;apply Bool.eq_iff_iff.mpr;simp [cZ]
 rw [tI,OMA.S_mo_267038.encode]
 simp only [eq,List.append_assoc]
end gh
end ae.hX
namespace ae.hX.gh
open Turing bj aA aT
open aX (aq)
variable {D X:Type} [Z1 X] (L:gh D) (e:D→ Z9 X)
structure lH where
 cL:aj e L.vbound
 eL:aj e L.pbound
 g5:Z2 (aA.aH e L.vbound) id L.g5
 edge:Z2 (aA.aH (aA.aH e L.vbound) L.gk) id L.bP
 vertexLabel:∀ j:Fin 4,Z2
  (aA.aH (aA.aH e L.pbound) L.gj) id (L.cJ j)
def lB (Q:L.lH e):Z2 e id L.cn:=by
 let head:=fs Q.cL Q.g5
 let delim:=constant e [false]
 let vx:aj (aA.aH e L.vbound) L.gk:=aw L.vbound Q.cL
 let px:aj (aA.aH e L.pbound) L.gj:=aw L.pbound Q.cL
 let cV:Z2 (aA.aH e L.vbound) id L.cV:=fs vx Q.edge
 let ft:=fs Q.cL cV
 let d5 (i:Fin 4):Z2 (aA.aH e L.pbound) id (L.jk i):=
  fs px (Q.vertexLabel i)
 let cJ:Z2 (aA.aH e L.pbound) id L.iu:=
  append (append (append (d5 0) (d5 1)) (d5 2)) (d5 3)
 let eL:=fs Q.eL cJ
 exact append (append (append head delim) ft) eL
def zY (Q:L.lH e) (G:(d:D)→ SimpleGraph (Fin (L.n d)))
  (cZ:∀ d u v,L.edge d u v=true↔(G d).Adj u v):
  Z2 e id (fun d=>OMA.S_mo_267038.encode (G d) (L.ep d)):=
 aq (L.lB e Q) (fun d=>L.zX d (G d) (cZ d))
end ae.hX.gh
namespace ae.ca
open Turing aA bj
def k9:aC.dY Z4 Z4 Unit where
 b6:=true
 action active b:=(if active && b then [()] else [],active && b)
 dw _:=[]
lemma sp (xs:Z9 Z4):aC.runFrom k9 false xs=[]:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>exact ih
def g6 {D X:Type} [Z1 X] (e:D→ Z9 X):Z2 e e id:=by
 let M:=dh.dB e (dy (@id X))
 refine {M with outputsFun:=fun d=>?_}
 simpa only [Function.comp_apply,id_eq,List.map_id] using M.outputsFun d
end ae.ca
namespace ae.bh
open Turing aA bj aT
open aX (aq)
def bQ {C D E X Y Z:Type} {e:C→ Z9 X} {i:D→ Z9 Y} {o:E→ Z9 Z}
  {f:C→ D} {h:D→ E} (M:Z2 e i f) (N:Z2 i o h):
  Z2 e o (fun c=>h (f c)):=
 Classical.choice (aX.fS M N)
def fj {C X Y:Type} [Z1 X] [Z1 Y] {e:C→ Z9 X} {p:C→ Z4}
  {f g:C→ Z9 Y} (P:bC e p) (F:Z2 e id f) (G:Z2 e id g):
  Z2 e id (fun c=>if p c then f c else g c):=by
 refine aq (append (g4 P F) (g4 (e5 P) G)) (fun c=>?_)
 cases p c<;>simp
end ae.bh
namespace ae.ew
open Turing aA bj aT
open aX (aq bE)
abbrev cx:=Z9 Z4×Z9 Z4
abbrev bk:=OMA.S_mo_267038.encodePair
def im (want:Z4):aC.dY Z4 (Z5 Z4) Z4 where
 b6:=false
 action phase s:=match s with
  | none=>([],true)
  | some b=>(if phase=want then [b] else [],phase)
 dw _:=[]
lemma rc (want ph:Z4) (w:Z9 Z4) (tail:Z9 (Z5 Z4)):
  aC.runFrom (im want) ph (w.map some++tail)=
   (if ph=want then w else [])++aC.runFrom (im want) ph tail:=by
 induction w with
 | nil=>simp
 | cons b w ih=>
  change (if ph=want then [b] else [])++aC.runFrom (im want) ph (w.map some++tail)=_
  rw [ih]
  by_cases eq:ph=want<;>simp [eq]
lemma xb (want:Z4) (p:cx):
  aC.run (im want) (Frame.iI p)=if want then p.1 else p.2:=by
 change aC.runFrom (im want) false ((p.2.map some++[none])++p.1.map some)=_
 rw [List.append_assoc,rc]
 change (if false=want then p.2 else [])++aC.runFrom (im want) true (p.1.map some)=_
 have last:=rc want true p.1 []
 simp only [List.append_nil] at last
 rw [last]
 cases want<;>simp [aC.runFrom,im]
def rb (want:Z4):Z2 bk id (fun p=>if want then p.1 else p.2):=by
 let read:=dh.dB Frame.iI (aC.c2 (im want))
 exact aq (bh.bQ Frame.pP.c2 read) (xb want)
def first:Z2 bk id (@Prod.fst (Z9 Z4) (Z9 Z4)):=rb true
def second:Z2 bk id (@Prod.snd (Z9 Z4) (Z9 Z4)):=rb false
def x6 {D X:Type} [Z1 X] {e:D→ Z9 X} {f g:D→ Z9 Z4}
  (F:Z2 e id f) (G:Z2 e id g):
  Z2 e bk (fun d=>(f d,g d)):=by
 let head:=bE F (dy (fun _=>true))
 let M:=append (append (append head (constant e [false])) F) G
 let enc:=aq M (g:=fun d=>bk (f d,g d)) (fun d=>by
  change ((List.map _ (f d)++[false])++f d)++g d=_
  simp [bk,OMA.S_mo_267038.encodePair,List.append_assoc])
 exact {enc with outputsFun:=enc.outputsFun}
def eh (w:Z9 Z4):=(w.takeWhile id).length
lemma we (w:Z9 Z4):
  aC.runFrom ca.k9 true w=cR (eh w):=by
 induction w with
 | nil=>rfl
 | cons b w ih=>
  cases b with
  | false=>exact ca.sp w
  | true=>exact congrArg (()::·) ih
def wd:aj id eh:=
 gb (aq (aC.c2 ca.k9) we)
def cT (w:Z9 Z4) (i:ℕ):=w[i]?.getD false
def yf (n u v:ℕ):=n+1+u*n+v
def ke (w:Z9 Z4) (n u v:ℕ):=cT w (yf n u v)
def an (n:ℕ):=n+1+n*n
def eL (w:Z9 Z4) (n:ℕ):=(w.length-an n)/(4*n)
def os (n p j v:ℕ):=an n+(p*4+j)*n+v
def j9 (w:Z9 Z4) (n p j v:ℕ):=cT w (os n p j v)
def du (w:Z9 Z4) (n p j:ℕ):=cc.nth (j9 w n p j) n 0
def rE {D X:Type} [Z1 X] {e:D→ Z9 X} {w:D→ Z9 Z4} {n u v:D→ℕ}
  (W:Z2 e id w) (N:aj e n) (U:aj e u) (V:aj e v):
  bC e (fun d=>ke (w d) (n d) (u d) (v d)):=
 fz.cT W (add (add (succ N) (mul U N)) V)
def tg {D X:Type} [Z1 X] {e:D→ Z9 X} {n:D→ℕ} (N:aj e n):
  aj e (fun d=>an (n d)):=add (succ N) (mul N N)
def sU {D X:Type} [Z1 X] {e:D→ Z9 X} {w:D→ Z9 Z4} {n:D→ℕ}
  (W:Z2 e id w) (N:aj e n):
  aj e (fun d=>eL (w d) (n d)):=
 div (sub (bh.bQ W (size id)) (tg N)) (mul (bq e 4) N)
def oq {D X:Type} [Z1 X] {e:D→ Z9 X} {w:D→ Z9 Z4} {n p j v:D→ℕ}
  (W:Z2 e id w) (N:aj e n) (P:aj e p) (J:aj e j) (V:aj e v):
  bC e (fun d=>j9 (w d) (n d) (p d) (j d) (v d)):=
 fz.cT W (add (add (tg N) (mul (add (mul P (bq e 4)) J) N)) V)
def sD {D X:Type} [Z1 X] {e:D→ Z9 X} {w:D→ Z9 Z4} {n p j:D→ℕ}
  (W:Z2 e id w) (N:aj e n) (P:aj e p) (J:aj e j):
  aj e (fun d=>du (w d) (n d) (p d) (j d)):=by
 let kZ:cc.kA e (fun d=>j9 (w d) (n d) (p d) (j d)):=
  {cw:=fun S V=>oq (bh.bQ S W) (bh.bQ S N) (bh.bQ S P) (bh.bQ S J) V}
 exact cc.s9 kZ (ca.g6 e) N (bq e 0)
end ae.ew
namespace ae.ew
open OMA.S_mo_267038 (encode)
open di (ft h8 gn gE lS mO kf)
open aX (aq)
lemma pa {A X:Type} (xs:Z9 A) (bY:A→ Z9 X) (n:ℕ) (len:∀ a,(bY a).length=n)
  (i:Fin xs.length) (j:Fin n):(xs.flatMap bY)[i.val*n+j.val]?=(bY (xs.get i))[j.val]?:=by
 induction xs with
 | nil=>exact Fin.elim0 i
 | cons a xs ih=>
  refine Fin.cases ?_ (fun k=>?_) i
  ·change (bY a++xs.flatMap bY)[0*n+j.val]?=_
   rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by rw [len];exact j.isLt)]
   rfl
  ·change (bY a++xs.flatMap bY)[(k.val+1)*n+j.val]?=_
   rw [Nat.succ_mul,List.getElem?_append_right (by rw [len];omega),len]
   rw [show k.val*n+n+j.val-n=k.val*n+j.val by omega]
   exact ih k
lemma xi (n:ℕ) (tail:Z9 Z4):eh (List.replicate n true++false::tail)=n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  rw [List.replicate_succ,List.cons_append]
  change eh (List.replicate n true++false::tail)+1=_
  rw [ih]
lemma l2 {n:ℕ} (G:SimpleGraph (Fin n)) (xs:Z9 (Fin 4→ Fin n)):
  eh (encode G xs)=n:=by rw [gE];exact xi n _
lemma pf {n:ℕ} (G:SimpleGraph (Fin n)) (xs:Z9 (Fin 4→ Fin n)):
  eL (encode G xs) n=xs.length:=by
 rw [eL,lS]
 change ((n+1+n*n+xs.length*(4*n))-(n+1+n*n))/(4*n)=_
 rw [Nat.add_sub_cancel_left]
 cases n with
 | zero=>
  cases xs with
  | nil=>rfl
  | cons a xs=>exact Fin.elim0 (a 0)
 | succ n=>exact Nat.mul_div_cancel _ (by omega)
lemma td {A:Type} (s t:Z9 A) (j:ℕ):
  (s++t)[s.length+j]?=t[j]?:=by
 rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
lemma yg {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v:Fin n):
  (ft G)[u.val*n+v.val]?=some (decide (G.Adj u v)):=by
 classical
 let f (i:Fin n):=(List.finRange n).map fun j=>decide (G.Adj i j)
 let a:Fin (List.finRange n).length:=⟨u.val,by simp⟩
 have ma:ft G=(List.finRange n).flatMap f:=by
  unfold ft
  congr 1
  funext i
  unfold f
  congr 1
  funext j
  apply Bool.eq_iff_iff.mpr
  simp
 have eq:(List.finRange n).get a=u:=by apply Fin.ext;simp [a]
 rw [ma,show u.val=a.val from rfl,pa _ f n (by simp [f]) a v,eq]
 simp [f]
lemma rF {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (xs:Z9 (Fin 4→ Fin n)) (u v:Fin n):
  ke (encode G xs) n u.val v.val=decide (G.Adj u v):=by
 rw [ke,cT,gE]
 let pre:=List.replicate n true++[false]
 have h:pre.length=n+1:=by simp [pre]
 change (((List.replicate n true)++false::(_++_))[n+1+u.val*n+v.val]?).getD false=_
 rw [←List.singleton_append (x:=false),←List.append_assoc]
 change ((pre++(ft G++xs.flatMap gn))[n+1+u.val*n+v.val]?).getD false=_
 rw [show n+1+u.val*n+v.val=pre.length+(u.val*n+v.val) by omega,td]
 have bound:u.val*n+v.val<(ft G).length:=by
  rw [kf]
  have step:=Nat.mul_le_mul_right n u.isLt
  rw [Nat.succ_mul] at step
  omega
 rw [List.getElem?_append_left bound,yg]
 rfl
lemma y7 {n:ℕ} (a:Fin 4→ Fin n) (j:Fin 4) (v:Fin n):
  (gn a)[j.val*n+v.val]?=some (decide (v=a j)):=by
 let q:Fin (List.finRange 4).length:=⟨j.val,by simp⟩
 have r:=pa (List.finRange 4) (fun k=>h8 (a k)) n (by simp [h8]) q v
 have eq:(List.finRange 4).get q=j:=by apply Fin.ext;simp [q]
 rw [eq] at r
 change (gn a)[j.val*n+v.val]?=_ at r
 rw [r];simp [h8]
lemma xJ {n:ℕ} (G:SimpleGraph (Fin n)) (xs:Z9 (Fin 4→ Fin n)) (p:Fin xs.length) (j:Fin 4) (v:Fin n):
  j9 (encode G xs) n p.val j.val v.val=decide (v=xs.get p j):=by
 let pre:=(List.replicate n true++[false])++ft G
 have len:pre.length=an n:=by simp [pre,an,kf];omega
 have cn:encode G xs=pre++xs.flatMap gn:=by rw [gE];simp [pre,List.append_assoc]
 rw [j9,cT,cn]
 have pos:os n p.val j.val v.val=pre.length+(p.val*(4*n)+(j.val*n+v.val)):=by rw [len,os];ring
 rw [pos,td]
 have hv:j.val*n+v.val<4*n:=by
  have h:=Nat.mul_le_mul_right n j.isLt
  rw [Nat.succ_mul] at h
  omega
 rw [pa xs gn (4*n) mO p ⟨_,hv⟩,y7]
 rfl
lemma uD {p:ℕ→ Z4} {n:ℕ} (i:Fin n) (unique:∀ j:Fin n,p j.val=decide (j=i)):
  cc.nth p n 0=i.val:=by
 have yes:p i.val=true:=by simp [unique i]
 have h7:(List.range i.val).filter p=[]:=by
  apply List.filter_eq_nil_iff.mpr
  intro j hj
  have lt:=List.mem_range.mp hj
  let q:Fin n:=⟨j,lt_trans lt i.isLt⟩
  have diff:q≠i:=fun h=>(Nat.ne_of_lt lt) (congrArg Fin.val h)
  simpa [q,diff] using unique q
 have rank:cc.count p i.val=0:=by simp [cc.count,cc.cO,h7]
 have h:=cc.m1 i.isLt yes
 rw [rank] at h
 simp [cc.nth,h]
lemma nF {n:ℕ} (G:SimpleGraph (Fin n)) (xs:Z9 (Fin 4→ Fin n)) (p:Fin xs.length) (j:Fin 4):
  du (encode G xs) n p.val j.val=(xs.get p j).val:=
 uD _ (xJ G xs p j)
end ae.ew
namespace ae.gB
open Turing aA bj aT ew hX
open aX (aq)
open OMA.S_mo_267038 (encode)
def cZ (w:Z9 Z4) (n u v:ℕ):Z4:=
 !decide (u=v) && (ke w n u v||ke w n v u)
def eD (w:Z9 Z4) (n:ℕ):SimpleGraph (Fin n):=
 SimpleGraph.fromRel (fun u v=>ke w n u.val v.val=true)
instance (w:Z9 Z4) (n:ℕ):DecidableRel (eD w n).Adj:=by
 unfold eD
 infer_instance
lemma jH (w:Z9 Z4) (n:ℕ) (u v:Fin n):
  cZ w n u.val v.val=true↔(eD w n).Adj u v:=by
 simp [cZ,eD,SimpleGraph.fromRel_adj,Fin.ext_iff]
lemma mf {n:ℕ} (G:SimpleGraph (Fin n)) (xs:Z9 (Fin 4→ Fin n)):eD (encode G xs) n=G:=by
 classical
 ext u v
 rw [←jH,cZ,rF,rF]
 simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,Bool.or_eq_true,decide_eq_true_eq,←Fin.ext_iff]
 exact ⟨fun h=>h.2.elim id SimpleGraph.Adj.symm,fun h=>⟨h.ne,Or.inl h⟩⟩
lemma uE (w:Z9 Z4) (n p j:ℕ) (hn:0< n):du w n p j< n:=by
 unfold du cc.nth
 cases h:(cc.cO (j9 w n p j) n)[0]? with
 | none=>exact hn
 | some q=>exact (cc.mt.mp h).1
def mN (w:Z9 Z4) (n:ℕ) (p:Fin (eL w n)) (j:Fin 4):Fin n:=
 ⟨du w n p.val j.val,uE w n p.val j.val (by
  by_contra! h
  have zero:n=0:=by omega
  subst n
  have:=p.isLt
  simp [eL] at this)⟩
def jo (w:Z9 Z4) (n:ℕ):=(List.finRange (eL w n)).map (mN w n)
lemma y9 {n:ℕ} (G:SimpleGraph (Fin n)) (xs:Z9 (Fin 4→ Fin n)):
  jo (encode G xs) n=xs:=by
 apply List.ext_getElem
 ·simp [jo,pf]
 ·intro i _ hi
  funext j
  apply Fin.ext
  unfold jo
  erw [List.getElem_map,List.getElem_finRange]
  exact nF G xs ⟨i,hi⟩ j
def aL (d:cx):=eh d.1
def jT (d:cx):=eL d.2 (aL d)
def kp (d:cx):=encode (eD d.1 (aL d)) (jo d.2 (aL d))
def dk:gh cx where
 n:=aL
 vbound:=aL
 pbound:=jT
 vertex _ i:=some i
 vertex_order _:=by simp
 dI d i:=some (mN d.2 (aL d) i)
 edge d u v:=cZ d.1 (aL d) u.val v.val
def e6 {D X:Type} {e:D→ Z9 X} {s:D→ cx}
  (S:Z2 e bk s):aj e (fun d=>aL (s d)):=
 bh.bQ (f:=fun d=>(s d).1) (h:=eh) (bh.bQ S first) wd
def vT {D X:Type} [Z1 X] {e:D→ Z9 X} {s:D→ cx}
  (S:Z2 e bk s):aj e (fun d=>jT (s d)):=
 sU (bh.bQ S second) (e6 S)
def jG {D X:Type} [Z1 X] {e:D→ Z9 X} {w:D→ Z9 Z4} {n u v:D→ℕ}
  (W:Z2 e id w) (N:aj e n) (U:aj e u) (V:aj e v):
  bC e (fun d=>cZ (w d) (n d) (u d) (v d)):=
 bU (e5 (bu U V)) (d3 (rE W N U V) (rE W N V U))
lemma rq {n:ℕ} (a b:Fin n):
  decide (a.val=b.val)=decide (a=b):=by
 apply Bool.eq_iff_iff.mpr
 simp [Fin.ext_iff]
def o8:dk.lH bk where
 cL:=e6 (ca.g6 bk)
 eL:=vT (ca.g6 bk)
 g5:=constant (aA.aH bk aL) [true]
 edge:=by
  let fst:=cP bk aL
  let s:=aw dk.gk fst
  let u:=aw dk.gk (bV bk aL)
  let v:=bV (aA.aH bk aL) dk.gk
  exact jG (bh.bQ s first) (e6 s) u v
 vertexLabel j:=by
  let fst:=cP bk jT
  let s:=aw dk.gj fst
  let u:=aw dk.gj (bV bk jT)
  let v:=bV (aA.aH bk jT) dk.gj
  let pos:=sD (bh.bQ s second) (e6 s) u (bq _ j.val)
  refine aq (bu v pos) (fun d=>?_)
  simp only [hX.gh.cJ,dk,Option.elim_some]
  exact congrArg List.singleton (rq (n:=aL d.1.1) d.2 (mN d.1.1.2 (aL d.1.1) d.1.2 j))
def sS:Z2 bk id kp:=by
 let M:=dk.zY bk o8 (fun d=>eD d.1 (aL d)) (fun d=>jH d.1 (aL d))
 refine aq M (fun d=>?_)
 apply congrArg (encode (eD d.1 (aL d)))
 change (List.finRange (jT d)).filterMap (fun p=>some (mN d.2 (aL d) p))=_
 rw [List.filterMap_eq_map']
 rfl
lemma sq {n:ℕ} (G:SimpleGraph (Fin n)) (xs ys:Z9 (Fin 4→ Fin n)):
  kp (encode G xs,encode G ys)=encode G ys:=by
 change encode (eD (encode G xs) (eh (encode G xs))) (jo (encode G ys) (eh (encode G xs)))=_
 rw [l2,mf,y9]
end ae.gB
namespace ae.fM
open Turing bj aA
open aX (aq)
noncomputable section
open Classical in
abbrev bL {D X:Type} (e:D→ Z9 X) (p:D→ Prop):=bC e (fun d=>decide (p d))
def eH {D X:Type} {e:D→ Z9 X} {p:D→ Prop} {b:D→ Z4}
  (B:bC e b) (gA:∀ d,b d=true↔p d):bL e p:=by
 classical
 refine aq B (fun d=>congrArg List.singleton ?_)
 apply Bool.eq_iff_iff.mpr
 simpa only [decide_eq_true_eq] using gA d
def bD {D X:Type} [Z1 X] {e:D→ Z9 X} {p q:D→ Prop} (P:bL e p) (Q:bL e q):
  bL e (fun d=>p d∧q d):=eH (bU P Q) (fun d=>by simp)
def wj {D X:Type} [Z1 X] {e:D→ Z9 X} {p q:D→ Prop} (P:bL e p) (Q:bL e q):
  bL e (fun d=>p d∨q d):=eH (d3 P Q) (fun d=>by simp)
def aY {D X:Type} {e:D→ Z9 X} {p:D→ Prop} (P:bL e p):
  bL e (fun d=>¬p d):=eH (e5 P) (fun d=>by simp)
def implies {D X:Type} [Z1 X] {e:D→ Z9 X} {p q:D→ Prop} (P:bL e p) (Q:bL e q):
  bL e (fun d=>p d→ q d):=eH (d3 (e5 P) Q) (fun d=>by classical simp [imp_iff_not_or])
def pq {D X:Type} [Z1 X] {e:D→ Z9 X} {b:D→ℕ} {p:Ix b→ Prop}
  (B:aj e b) (P:bL (aA.aH e b) p):bL e (fun d=>∃ i:Fin (b d),p ⟨d,i⟩):=
 eH (aT.l6 B P) (fun d=>by simp [List.any_eq_true])
def ie {D X:Type} [Z1 X] {e:D→ Z9 X} {b:D→ℕ} {p:Ix b→ Prop}
  (B:aj e b) (P:bL (aA.aH e b) p):bL e (fun d=>∀ i:Fin (b d),p ⟨d,i⟩):=
 eH (aY (pq B (aY P))) (fun d=>by classical simp)
def bu {D X:Type} [Z1 X] {e:D→ Z9 X} {f g:D→ℕ} (F:aj e f) (G:aj e g):
  bL e (fun d=>f d=g d):=eH (aT.bu F G) (fun _=>by simp)
def ko {D X:Type} {e:D→ Z9 X} {p q:D→ Prop} (P:bL e p) (equiv:∀ d,p d↔q d):
  bL e q:=eH P (fun d=>by simpa only [decide_eq_true_eq] using equiv d)
end
end ae.fM
namespace ae.iW
open Turing aA bj fM
open OMA.S_mo_267038 (pathEdges IsPath)
def tS {D X A:Type} [Z1 X] {e:D→ Z9 X} {p:A→ D→ Prop}
  (P:∀ a,bL e (p a)) (xs:Z9 A):bL e (fun d=>∀ a∈xs,p a d):=by
 induction xs with
 | nil=>exact eH (constant e [true]) (fun _=>by simp)
 | cons a xs ih=>exact ko (bD (P a) ih) (fun d=>by simp)
def kB {D X A:Type} [Z1 X] [Z1 A] {e:D→ Z9 X} {p:A→ D→ Prop}
  (P:∀ a,bL e (p a)):bL e (fun d=>∀ a,p a d):=by
 classical
 exact ko (tS P (Finset.univ:Z0 A).toList) (fun d=>by simp)
def AX {D X A:Type} [Z1 X] [Z1 A] {e:D→ Z9 X} {p:A→ D→ Prop}
  (P:∀ a,bL e (p a)):bL e (fun d=>∃ a,p a d):=by
 classical
 exact ko (aY (kB (fun a=>aY (P a)))) (fun d=>by simp)
def edgeSet {A:Type} [Z7 A] (a:Fin 4→ A):Z0 (Sym2 A):=
 {s(a 0,a 1),s(a 1,a 2),s(a 2,a 3)}
def d4 {A:Type} (a:Fin 4→ A) (j:Fin 3):=s(a j.castSucc,a j.succ)
lemma oJ {A:Type} [Z7 A] (a:Fin 4→ A) (z:Sym2 A):
  z∈edgeSet a↔∃ j:Fin 3,z=d4 a j:=by
 simp [edgeSet,Fin.exists_fin_succ,d4]
lemma qB {A:Type} [Z7 A] (a:Fin 4→ A) (u v:A):
  s(u,v)∈edgeSet a↔∃ j:Fin 3,(u=a j.castSucc∧v=a j.succ)∨(u=a j.succ∧v=a j.castSucc):=by
 rw [oJ]
 apply exists_congr
 intro j
 exact Sym2.eq_iff
lemma pB {A:Type} [Z7 A] (a b:Fin 4→ A):
  edgeSet a⊆edgeSet b↔∀ j:Fin 3,d4 a j∈edgeSet b:=by
 constructor
 ·intro h j;exact h ((oJ a _).mpr ⟨j,rfl⟩)
 ·intro h z hz;obtain ⟨j,rfl⟩:=(oJ a _).mp hz;exact h j
abbrev iR {D X:Type} (e:D→ Z9 X) (a:D→ Fin 4→ℕ):=∀ j,aj e (fun d=>a d j)
def h9 {D X:Type} [Z1 X] {e:D→ Z9 X} {a:D→ Fin 4→ℕ} {u v:D→ℕ}
  (A:iR e a) (U:aj e u) (V:aj e v):
  bL e (fun d=>s(u d,v d)∈edgeSet (a d)):=by
 let cw (j:Fin 3):=wj (bD (bu U (A j.castSucc)) (bu V (A j.succ)))
  (bD (bu U (A j.succ)) (bu V (A j.castSucc)))
 exact ko (AX cw) (fun d=>(qB ..).symm)
def subset {D X:Type} [Z1 X] {e:D→ Z9 X} {a b:D→ Fin 4→ℕ}
  (A:iR e a) (B:iR e b):bL e (fun d=>edgeSet (a d)⊆edgeSet (b d)):=
 ko (kB (fun j:Fin 3=>h9 B (A j.castSucc) (A j.succ))) (fun _=>(pB ..).symm)
def aP {D X:Type} [Z1 X] {e:D→ Z9 X} {a b:D→ Fin 4→ℕ}
  (A:iR e a) (B:iR e b):bL e (fun d=>edgeSet (a d)=edgeSet (b d)):=
 ko (bD (subset A B) (subset B A)) (fun _=>⟨fun h=>Finset.Subset.antisymm h.1 h.2,fun h=>⟨h.le,h.ge⟩⟩)
def bW (cZ:ℕ→ℕ→ Z4) (a:Fin 4→ℕ):=
 Function.Injective a∧∀ j:Fin 3,cZ (a j.castSucc) (a j.succ)=true
def BO {D X:Type} [Z1 X] {e:D→ Z9 X} {a:D→ Fin 4→ℕ} {cZ:D→ℕ→ℕ→ Z4}
  (A:iR e a) (E:∀ j:Fin 3,bC e (fun d=>cZ d (a d j.castSucc) (a d j.succ))):
  bL e (fun d=>bW (cZ d) (a d)):=by
 let fD (i j:Fin 4):=implies (bu (A i) (A j)) (eH (constant e [decide (i=j)]) (p:=fun _=>i=j) (fun _=>by simp))
 let injective:=kB (fun i=>kB (fD i))
 exact bD injective (kB (fun j=>eH (E j) (fun _=>Iff.rfl)))
def fG {n:ℕ} (a:Fin 4→ Fin n):=fun j=>(a j).val
lemma ty {n:ℕ} (a:Fin 4→ Fin n) (u v:Fin n):
  s(u.val,v.val)∈edgeSet (fG a)↔s(u,v)∈pathEdges a:=by
 change _↔s(u,v)∈edgeSet a
 simp only [qB,fG,←Fin.ext_iff]
lemma BF {n:ℕ} (a b:Fin 4→ Fin n):
  edgeSet (fG a)=edgeSet (fG b)↔pathEdges a=pathEdges b:=by
 change _↔edgeSet a=edgeSet b
 have fU (x y:Fin 4→ Fin n):edgeSet (fG x)⊆edgeSet (fG y)↔edgeSet x⊆edgeSet y:=by
  rw [pB,pB]
  apply forall_congr'
  intro j
  exact ty y (x j.castSucc) (x j.succ)
 constructor
 ·intro h
  exact Finset.Subset.antisymm ((fU a b).mp h.le) ((fU b a).mp h.ge)
 ·intro h
  exact Finset.Subset.antisymm ((fU a b).mpr h.le) ((fU b a).mpr h.ge)
lemma BG {n:ℕ} (G:SimpleGraph (Fin n)) (ad:ℕ→ℕ→ Z4)
  (ok:∀ u v:Fin n,ad u.val v.val=true↔G.Adj u v) (a:Fin 4→ Fin n):
  bW ad (fG a)↔IsPath G a:=by
 have inj:Function.Injective (fG a)↔Function.Injective a:=by
  change Function.Injective (Fin.val ∘ a)↔Function.Injective a
  exact Fin.val_injective.of_comp_iff a
 simp only [bW,inj,fG,ok,IsPath]
 apply and_congr_right'
 constructor
 ·intro h;exact ⟨h 0,h 1,h 2⟩
 ·rintro ⟨h0,h1,h2⟩ j;fin_cases j
  ·exact h0
  ·exact h1
  ·exact h2
end ae.iW
namespace ae.nt
open OMA.S_mo_267038 (pathEdges IsPath)
open Finset
def eW {n:ℕ} (G:SimpleGraph (Fin n)) (xs ys:Z9 (Fin 4→ Fin n)):Prop:=
 (∀ i:Fin xs.length,IsPath G (xs.get i)∧∃ j:Fin ys.length,pathEdges (ys.get j)=pathEdges (xs.get i))∧
 (∀ j:Fin ys.length,IsPath G (ys.get j))∧
 ∀ u v:Fin n,G.Adj u v→∃ j:Fin ys.length,
  s(u,v)∈pathEdges (ys.get j)∧∀ k:Fin ys.length,s(u,v)∈pathEdges (ys.get k)→ pathEdges (ys.get k)=pathEdges (ys.get j)
lemma eZ {n:ℕ} (ys:Z9 (Fin 4→ Fin n)) (P:Z0 (Sym2 (Fin n))):
  P∈ys.toFinset.image pathEdges↔∃ j:Fin ys.length,pathEdges (ys.get j)=P:=by
 classical
 simp only [mem_image,List.mem_toFinset]
 constructor
 ·rintro ⟨p,hp,eq⟩
  obtain ⟨j,rfl⟩:=List.mem_iff_get.mp hp
  exact ⟨j,eq⟩
 ·rintro ⟨j,h⟩;exact ⟨_,ys.get_mem j,h⟩
lemma wy {n:ℕ} (G:SimpleGraph (Fin n)) (xs ys:Z9 (Fin 4→ Fin n)):
  eW G xs ys↔di.iO G xs ys:=by
 classical
 constructor
 ·rintro ⟨ask,ep,cover⟩
  refine ⟨?_,?_,?_⟩
  ·intro p hp
   obtain ⟨i,rfl⟩:=List.mem_iff_get.mp hp
   exact ⟨(ask i).1,(eZ ys _).mpr (ask i).2⟩
  ·intro p hp
   obtain ⟨i,rfl⟩:=List.mem_iff_get.mp hp
   exact ep i
  ·intro e
   induction e using Sym2.inductionOn with
   | _ u v=>
    intro edge
    obtain ⟨j,h,unique⟩:=cover u v edge
    refine ⟨_,⟨(eZ ys _).mpr ⟨j,rfl⟩,h⟩,?_⟩
    rintro P ⟨hp,he⟩
    obtain ⟨k,rfl⟩:=(eZ ys P).mp hp
    exact unique k he
 ·rintro ⟨ask,ep,cover⟩
  refine ⟨fun i=>⟨(ask _ (xs.get_mem i)).1,(eZ ys _).mp (ask _ (xs.get_mem i)).2⟩,
   fun j=>ep _ (ys.get_mem j),?_⟩
  intro u v edge
  obtain ⟨P,⟨hp,he⟩,unique⟩:=cover s(u,v) edge
  obtain ⟨j,rfl⟩:=(eZ ys P).mp hp
  exact ⟨j,he,fun k hk=>unique _ ⟨(eZ ys _).mpr ⟨k,rfl⟩,hk⟩⟩
end ae.nt
namespace ae.iV
open Turing aA bj aT ew gB iW fM
open OMA.S_mo_267038 (encode)
def pt (d:cx) (parts:Z4):=if parts then d.2 else d.1
def count (d:cx) (parts:Z4):=eL (pt d parts) (aL d)
def fA (d:cx) (parts:Z4) (p:ℕ) (j:Fin 4):=du (pt d parts) (aL d) p j.val
def hZ (d:cx):=cZ d.1 (aL d)
def lZ (n x y:ℕ) (E:ℕ→ℕ→ Z4) (A:Fin x→ Fin 4→ℕ) (B:Fin y→ Fin 4→ℕ):=
 (∀ i,iW.bW E (A i)∧∃ j,edgeSet (B j)=edgeSet (A i))∧
 (∀ j,iW.bW E (B j))∧
 ∀ u v:Fin n,E u.val v.val=true→∃ j,s(u.val,v.val)∈edgeSet (B j)∧
  ∀ k,s(u.val,v.val)∈edgeSet (B k)→ edgeSet (B k)=edgeSet (B j)
def ii (d:cx):=lZ (aL d) (count d false) (count d true) (hZ d)
 (fun i=>fA d false i.val) (fun i=>fA d true i.val)
lemma BE {n:ℕ} (G:SimpleGraph (Fin n)) (E:ℕ→ℕ→ Z4)
  (ok:∀ u v:Fin n,E u.val v.val=true↔G.Adj u v) (xs ys:Z9 (Fin 4→ Fin n)):
  lZ n xs.length ys.length E (fun i=>fG (xs.get i)) (fun i=>fG (ys.get i))↔
   di.iO G xs ys:=by
 rw [←nt.wy]
 simp only [lZ,nt.eW,BG G E ok,BF,ty,ok]
lemma q7 {n:ℕ} (G:SimpleGraph (Fin n)) (xs ys:Z9 (Fin 4→ Fin n)):
  ii (encode G xs,encode G ys)↔di.iO G xs ys:=by
 let x:=encode G xs
 let y:=encode G ys
 have orderEq:aL (x,y)=n:=l2 G xs
 have countX:count (x,y) false=xs.length:=by change eL x (aL (x,y))=_;rw [orderEq,pf]
 have countY:count (x,y) true=ys.length:=by change eL y (aL (x,y))=_;rw [orderEq,pf]
 have ok (u v:Fin n):hZ (x,y) u.val v.val=true↔G.Adj u v:=by
  change cZ x (aL (x,y)) u.val v.val=true↔_
  rw [orderEq,jH,mf]
 change lZ (aL (x,y)) (count (x,y) false) (count (x,y) true) _ _ _↔_
 rw [orderEq,countX,countY]
 have a (i:Fin xs.length):fA (x,y) false i.val=fG (xs.get i):=by
  funext j;change du x (aL (x,y)) i.val j.val=_
  rw [orderEq];exact nF G xs i j
 have b (i:Fin ys.length):fA (x,y) true i.val=fG (ys.get i):=by
  funext j;change du y (aL (x,y)) i.val j.val=_
  rw [orderEq];exact nF G ys i j
 rw [funext a,funext b]
 exact BE G _ ok xs ys
def cn {D X:Type} {e:D→ Z9 X} {s:D→ cx} (S:Z2 e bk s)
  (b:Z4):Z2 e id (fun d=>pt (s d) b):=by
 cases b
 ·exact bh.bQ (f:=s) (h:=Prod.fst) S first
 ·exact bh.bQ (f:=s) (h:=Prod.snd) S second
def mI {D X:Type} [Z1 X] {e:D→ Z9 X} {s:D→ cx}
  (S:Z2 e bk s) (b:Z4):aj e (fun d=>count (s d) b):=
 sU (cn S b) (e6 S)
def ki {D X:Type} [Z1 X] {e:D→ Z9 X} {s:D→ cx} {p:D→ℕ}
  (S:Z2 e bk s) (b:Z4) (P:aj e p):iR e (fun d=>fA (s d) b (p d)):=
 fun j=>sD (cn S b) (e6 S) P (bq e j.val)
def s3 {D X:Type} [Z1 X] {e:D→ Z9 X} {s:D→ cx} {p:D→ℕ}
  (S:Z2 e bk s) (b:Z4) (P:aj e p):
  bL e (fun d=>iW.bW (hZ (s d)) (fA (s d) b (p d))):=by
 let A:=ki S b P
 exact BO A (fun j=>jG (cn S false) (e6 S) (A j.castSucc) (A j.succ))
def tY {D X:Type} [Z1 X] {e:D→ Z9 X} {s:D→ cx} {p:D→ℕ}
  (S:Z2 e bk s) (P:aj e p):
  bL e (fun d=>iW.bW (hZ (s d)) (fA (s d) false (p d))∧∃ j:Fin (count (s d) true),
   edgeSet (fA (s d) true j.val)=edgeSet (fA (s d) false (p d))):=by
 let b:=fun d=>count (s d) true
 let ju:=aw b S
 let matchPath:=aP (ki ju true (bV e b)) (ki ju false (aw b P))
 exact bD (s3 S false P) (pq (mI S true) matchPath)
end ae.iV
namespace ae.iV
open Turing aA bj aT ew gB iW fM
def vW {D X:Type} [Z1 X] {e:D→ Z9 X} {s:D→ cx} {u v:D→ℕ}
  (S:Z2 e bk s) (U:aj e u) (V:aj e v):
  bL e (fun d=>∃ j:Fin (count (s d) true),s(u d,v d)∈edgeSet (fA (s d) true j.val)∧
   ∀ k:Fin (count (s d) true),s(u d,v d)∈edgeSet (fA (s d) true k.val)→
    edgeSet (fA (s d) true k.val)=edgeSet (fA (s d) true j.val)):=by
 let b:=fun d=>count (s d) true
 let bb:=fun q:Ix b=>b q.1
 let n:=mI S true
 let one:=aw b S
 let i:=bV e b
 let two:=aw bb one
 let j:=bV (aA.aH e b) bb
 let r:=ki one true i
 let r':=ki two true (aw bb i)
 let t:=ki two true j
 let inside:=h9 r (aw b U) (aw b V)
 let other:=h9 t (aw bb (aw b U)) (aw bb (aw b V))
 let agrees:=aP t r'
 exact pq n (bD inside (ie (aw b n) (implies other agrees)))
def vV:bL bk ii:=by
 let S:=ca.g6 bk
 let b:=fun d=>count d false
 let p:=fun d=>count d true
 let left:=ie (mI S false) (tY (cP bk b) (bV bk b))
 let ep:=ie (mI S true) (s3 (cP bk p) true (bV bk p))
 let n:=e6 S
 let n':=fun q:Ix aL=>aL q.1
 let one:=cP bk aL
 let two:=aw n' one
 let u:=aw n' (bV bk aL)
 let v:=bV (aA.aH bk aL) n'
 let edge:=jG (cn two false) (e6 two) u v
 let cover:=implies (eH edge (fun _=>Iff.rfl)) (vW two u v)
 exact bD left (bD ep (ie n (ie (aw aL n) cover)))
def nU (d:cx) (u:ℕ):=(List.finRange (aL d)).countP (fun v=>hZ d u v.val)
def nP (d:cx):=∀ u:Fin (aL d),nU d u.val=3
def v5:bL bk nP:=by
 let S:=ca.g6 bk
 let n:=e6 S
 let n':=fun q:Ix aL=>aL q.1
 let two:=aw n' (cP bk aL)
 let u:=aw n' (bV bk aL)
 let v:=bV (aA.aH bk aL) n'
 let has:=jG (cn two false) (e6 two) u v
 let cK:=aT.count (aw aL n) has
 exact ie n (fM.bu cK (bq _ 3))
lemma wc {n:ℕ} (G:SimpleGraph (Fin n)) (E:ℕ→ℕ→ Z4)
  (ok:∀ u v:Fin n,E u.val v.val=true↔G.Adj u v) (u:Fin n):
  (List.finRange n).countP (fun v=>E u.val v.val)=(G.neighborSet u).ncard:=by
 classical
 let xs:=(List.finRange n).filter (fun v=>E u.val v.val)
 have aP:xs.toFinset=G.neighborFinset u:=by ext v;simp [xs,ok]
 have nd:xs.Nodup:=(List.nodup_finRange n).filter _
 rw [List.countP_eq_length_filter]
 change xs.length=_
 rw [←List.toFinset_card_of_nodup nd,aP]
 have coe:G.neighborSet u=↑(G.neighborFinset u):=by ext;simp
 exact (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard coe.symm)
lemma qC {n:ℕ} (G:SimpleGraph (Fin n)) (xs ys:Z9 (Fin 4→ Fin n)):
  nP (OMA.S_mo_267038.encode G xs,OMA.S_mo_267038.encode G ys)↔
  ∀ u,(G.neighborSet u).ncard=3:=by
 let x:=OMA.S_mo_267038.encode G xs
 change (∀ u:Fin (eh x),(List.finRange (eh x)).countP (fun v=>cZ x (eh x) u.val v.val)=3)↔_
 rw [l2]
 have ok (u v:Fin n):cZ x n u.val v.val=true↔G.Adj u v:=by
  rw [jH,mf]
 simp only [wc G _ ok]
end ae.iV
namespace ae.nr
open Turing aA bj aT
open aX (aq bE dC)
structure dr (D:Type) where
 n:D→ℕ
 target:D→ℕ
 edge:D→ℕ→ℕ→ Z4
structure dr.fy {D X:Type} (G:dr D) (e:D→ Z9 X) where
 aL:aj e G.n
 target:aj e G.target
 edge:∀ {C A:Type} [Z1 A] {enc:C→ Z9 A} {s:C→ D} {u v:C→ℕ},
  Z2 enc e s→ aj enc u→ aj enc v→ bC enc (fun d=>G.edge (s d) (u d) (v d))
abbrev fh {D:Type} (G:dr D):=(d:D)×(Fin (G.n d)→ Z4)
def cG {D:Type} (G:dr D) (s:fh G):=(List.finRange (G.n s.1)).map s.2
def f9 {D X:Type} (G:dr D) (e:D→ Z9 X) (s:fh G):Z9 (X⊕ Z4):=
 (e s.1).map Sum.inl++(cG G s).map Sum.inr
def b6 {D:Type} (G:dr D) (d:D):fh G:=⟨d,fun i=>decide (i.val=G.target d)⟩
def next {D:Type} (G:dr D) (s:fh G):fh G:=
 ⟨s.1,fun i=>s.2 i||(List.finRange (G.n s.1)).any (fun j=>s.2 j && G.edge s.1 i.val j.val)⟩
lemma wJ {D X:Type} (G:dr D) (e:D→ Z9 X) (s:fh G):
  (f9 G e (next G s)).length=(f9 G e s).length:=by simp [f9,cG,next]
def kT {X:Type}:X⊕ Z4→ Z9 X | .inl x=>[x] | .inr _=>[]
def lg {X:Type}:X⊕ Z4→ Z9 Z4 | .inl _=>[] | .inr b=>[b]
lemma xS {X:Type} (xs:Z9 X) (bs:Z9 Z4):
  (xs.map Sum.inl++bs.map Sum.inr).flatMap kT=xs:=by
 simp only [List.flatMap_append,List.flatMap_map]
 have ones:xs.flatMap (fun x=>kT (Sum.inl x))=xs:=by induction xs<;>simp_all [kT]
 have zero:bs.flatMap (fun b=>@kT X (Sum.inr b))=[]:=List.flatMap_eq_nil_iff.mpr (by intros;rfl)
 rw [ones,zero,List.append_nil]
lemma Af {X:Type} (xs:Z9 X) (bs:Z9 Z4):
  (xs.map Sum.inl++bs.map Sum.inr).flatMap lg=bs:=by
 simp only [List.flatMap_append,List.flatMap_map]
 have zero:xs.flatMap (fun x=>lg (Sum.inl x))=[]:=List.flatMap_eq_nil_iff.mpr (by intros;rfl)
 have ones:bs.flatMap (fun b=>@lg X (Sum.inr b))=bs:=by induction bs<;>simp_all [lg]
 rw [zero,ones,List.nil_append]
def nM {D X:Type} [Z1 X] (G:dr D) (e:D→ Z9 X):
  Z2 (f9 G e) e Sigma.fst:=by
 let aO:=aq (dh.dB (f9 G e) (dC (@kT X))) (fun s=>xS (e s.1) (cG G s))
 exact {aO with outputsFun:=aO.outputsFun}
def tC {D X:Type} [Z1 X] (G:dr D) (e:D→ Z9 X):
  Z2 (f9 G e) id (cG G):=
 aq (dh.dB (f9 G e) (dC (@lg X))) (fun s=>Af (e s.1) (cG G s))
def ro {C D X A:Type} [Z1 X] [Z1 A] {G:dr D} {e:D→ Z9 X}
  {enc:C→ Z9 A} {s:C→ fh G} (S:Z2 enc e (fun c=>(s c).1))
  (V:Z2 enc id (fun c=>cG G (s c))):
  Z2 enc (f9 G e) s:=by
 let aO:Z2 enc id (fun c=>e (s c).1):={S with outputsFun:=S.outputsFun}
 let M:=append (bE aO (dy (Sum.inl:X→ X⊕ Z4))) (bE V (dy (Sum.inr:Z4→ X⊕ Z4)))
 exact {M with outputsFun:=M.outputsFun}
lemma uf {D:Type} (G:dr D) (s:fh G) (j:Fin (G.n s.1)):ew.cT (cG G s) j.val=s.2 j:=by
 simp [ew.cT,cG]
lemma mw {n:ℕ} (f:Fin n→ Z4):
  (List.finRange n).flatMap (fun i=>[f i])=(List.finRange n).map f:=hX.gh.nf _ _
def xu {D X:Type} [Z1 X] {G:dr D} {e:D→ Z9 X} (C:G.fy e):
  Z2 e (f9 G e) (b6 G):=by
 let v:=bu (bV e G.n) (aw G.n C.target)
 let cn:=aq (fs C.aL v) (g:=fun d=>cG G (b6 G d)) (fun d=>mw _)
 exact ro (s:=b6 G) (ca.g6 e) cn
def yA {D X:Type} [Z1 X] {G:dr D} {e:D→ Z9 X} (C:G.fy e):
  Z2 (f9 G e) (f9 G e) (next G):=by
 let enc:=f9 G e
 let b:=fun s:fh G=>G.n s.1
 let bb:=fun i:Ix b=>b i.1
 let bnd:=bh.bQ (nM G e) C.aL
 let i:=bV enc b
 let data:=aw b (nM G e)
 let prior:=aw b (tC G e)
 let j:=bV (aA.aH enc b) bb
 let edge:=C.edge (aw bb data) (aw bb i) j
 let reach:=bU (fz.cT (aw bb prior) j) edge
 let any:=l6 (aw b bnd) reach
 let c4:=d3 (fz.cT prior i) any
 let precise:=aq c4 (g:=fun q:Ix b=>[(next G q.1).2 q.2]) (fun q=>by
  change [ew.cT (cG G q.1) q.2.val||(List.finRange (b q.1)).any (fun j=>ew.cT (cG G q.1) j.val && G.edge q.1.1 q.2.val j.val)]=_
  simp only [uf]
  rfl)
 let cn:=aq (fs bnd precise) (g:=fun d=>cG G (next G d)) (fun d=>mw _)
 exact ro (s:=next G) (nM G e) cn
end ae.nr
namespace ae.lC
open Turing aA bj aT nr
open aX (aq bE)
def z1 {D S X A:Type} [Z1 X] [Z1 A] [Inhabited A] {e:D→ Z9 X} {enc:S→ Z9 A}
  {s:D→ S} {n:D→ℕ} {f:S→ S} (S₁:Z2 e enc s) (N:aj e n)
  (step:Z2 enc enc f) (small:∀ z,(enc (f z)).length≤(enc z).length):
  Z2 e enc (fun d=>f^[n d] (s d)):=by
 let rawState:Z2 e id (fun d=>enc (s d)):={S₁ with outputsFun:=S₁.outputsFun}
 let cn:=bE rawState (dy (@some A))
 let delims:=bE (aO N) (dy (fun _:Unit=>(none:Z5 A)))
 let bD:=aq (append cn delims) (g:=fun d=>eu.g0 enc (s d,n d)) (fun d=>by
  simp [eu.g0,eu.hh,cR])
 let fi:Z2 e (eu.g0 enc) (fun d=>(s d,n d)):={bD with outputsFun:=bD.outputsFun}
 let cP:=eu.c2 step small
 exact bh.bQ (f:=fun d=>(s d,n d)) (h:=fun z=>f^[z.2] z.1) fi cP
def iw {D:Type} (G:dr D) (d:D):ℕ→ Fin (G.n d)→ Z4
 | 0,i=>decide (i.val=G.target d)
 | k+1,i=>iw G d k i||(List.finRange (G.n d)).any (fun j=>iw G d k j && G.edge d i.val j.val)
lemma xF {D:Type} (G:dr D) (d:D) (k:ℕ):
  (next G)^[k] (b6 G d)=⟨d,iw G d k⟩:=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [Function.iterate_succ_apply',ih];rfl
def kR {D:Type} (G:dr D) (d:D):=(List.finRange (G.n d)).map (iw G d (G.n d))
def hK {D X:Type} [Z1 X] {G:dr D} {e:D→ Z9 X} (C:G.fy e):
  Z2 e id (kR G):=by
 letI:Inhabited (X⊕ Z4):=⟨Sum.inr false⟩
 let M:=z1 (xu C) C.aL (yA C) (fun s=>(wJ G e s).le)
 let cn:=bh.bQ M (tC G e)
 refine aq cn (fun d=>?_)
 rw [xF]
 rfl
lemma xP {D:Type} (N:dr D) (d:D) (G:SimpleGraph (Fin (N.n d))) [DecidableRel G.Adj]
  (t:Fin (N.n d)) (ht:N.target d=t.val) (cZ:∀ i j:Fin (N.n d),N.edge d i.val j.val=true↔G.Adj i j)
  (k:ℕ) (i:Fin (N.n d)):iw N d k i=true↔i∈di.gW G t k:=by
 induction k generalizing i with
 | zero=>simp [iw,di.gW,ht,Fin.ext_iff]
 | succ k ih=>
  simp [iw,di.gW,List.any_eq_true,ih,cZ]
lemma AJ {D:Type} (N:dr D) (d:D) (G:SimpleGraph (Fin (N.n d))) [DecidableRel G.Adj]
  (s t:Fin (N.n d)) (ht:N.target d=t.val) (cZ:∀ i j:Fin (N.n d),N.edge d i.val j.val=true↔G.Adj i j):
  ew.cT (kR N d) s.val=true↔G.Reachable s t:=by
 have h6:ew.cT (kR N d) s.val=iw N d (N.n d) s:=by
  simp [ew.cT,kR]
 rw [h6]
 exact (xP N d G t ht cZ _ s).trans (di.lM G t s)
end ae.lC
namespace ae.kw
open Turing aA bj aT ew gB nr
open iV (hZ)
abbrev V:=Ix aL
def lm (q:V):=aL q.1
abbrev E:=Ix lm
abbrev tG:=aA.aH bk aL
abbrev l4:=aA.aH tG lm
def left (q:E):=q.1.2.val
def right (q:E):=q.2.val
def op (u v i j:ℕ):=!((decide (u=i) && decide (v=j))||(decide (u=j) && decide (v=i)))
def mH:dr E where
 n q:=aL q.1.1
 target:=right
 edge q i j:=hZ q.1.1 i j && op (left q) (right q) i j
def ju:Z2 l4 bk (fun q:E=>q.1.1):=
 aw lm (cP bk aL)
def ou:aj l4 left:=aw lm (bV bk aL)
def pg:aj l4 right:=bV tG lm
def yz:mH.fy l4 where
 aL:=e6 ju
 target:=pg
 edge {C A} _ {e s i j} S I J:=by
  let an:=bh.bQ S ju
  let u:=bh.bQ S ou
  let v:=bh.bQ S pg
  let aO:=jG (iV.cn an false) (e6 an) I J
  let removed:=d3 (bU (bu u I) (bu v J)) (bU (bu u J) (bu v I))
  exact bU aO (e5 removed)
def cw (p:cx):=∀ u:Fin (aL p),∀ v:Fin (aL p),hZ p u.val v.val=true→
 ew.cT (lC.kR mH ⟨⟨p,u⟩,v⟩) u.val=true
def d9:fM.bL bk cw:=by
 let n:=e6 (ca.g6 bk)
 let edge:=jG (iV.cn ju false) (e6 ju) ou pg
 let reached:=fz.cT (lC.hK yz) ou
 let cV:=fM.implies (fM.eH edge (fun _=>Iff.rfl)) (fM.eH reached (fun _=>Iff.rfl))
 exact fM.ie n (fM.ie (aw aL n) cV)
lemma tN (p:cx) (u v i j:Fin (aL p)):
  mH.edge ⟨⟨p,u⟩,v⟩ i.val j.val=true↔(di.l1 (eD p.1 (aL p)) u v).Adj i j:=by
 change (cZ p.1 (aL p) i.val j.val && op u.val v.val i.val j.val)=true↔_
 simp only [Bool.and_eq_true,jH,op,Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_false_imp,
  di.l1,SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff,Fin.ext_iff]
 by_cases h₁:u.val=i.val<;>by_cases h₂:v.val=j.val<;>by_cases h₃:u.val=j.val<;>by_cases h₄:v.val=i.val<;>
  simp_all [eq_comm]
lemma Br (p:cx):cw p↔∀ h∈(eD p.1 (aL p)).edgeSet,¬(eD p.1 (aL p)).IsBridge h:=by
 classical
 let G:=eD p.1 (aL p)
 rw [←di.ul G,di.nC,decide_eq_true_eq]
 apply forall_congr'
 intro u
 apply forall_congr'
 intro v
 change (cZ p.1 (aL p) u.val v.val=true→_)↔_
 rw [jH]
 apply imp_congr_right
 intro _
 rw [di.lM]
 exact lC.AJ mH ⟨⟨p,u⟩,v⟩ (di.l1 G u v) u v rfl (tN p u v)
end ae.kw

/- 验证器将输入和证书重新编码，比对原串，检查三正则性、删边后的可达性以及无序边集的唯一覆盖。 -/
namespace ae.pO
open Turing aA bj aT ew gB
open fM iV
open OMA.S_mo_267038 (encode Recognition InNP NPHard PolyTime)
open aX (aq)
def kG (p:cx):=(gB.kp (p.1,p.1)=p.1∧gB.kp p=p.2)∧nP p∧kw.cw p∧ii p
def qe:bL bk kG:=by
 let sameInput:=x6 first first
 let x:=bh.bQ sameInput sS
 let xOK:=eH (p:=fun p:cx=>gB.kp (p.1,p.1)=p.1) (oA x first) (fun _=>by simp)
 let wOK:=eH (p:=fun p:cx=>gB.kp p=p.2) (oA sS second) (fun _=>by simp)
 exact bD (bD xOK wOK) (bD v5 (bD kw.d9 vV))
lemma p5 {n:ℕ} (G:SimpleGraph (Fin n)) (xs ys:Z9 (Fin 4→ Fin n)):
  kw.cw (encode G xs,encode G ys)↔∀ e∈G.edgeSet,¬G.IsBridge e:=by
 rw [kw.Br]
 change (∀ e∈(eD (encode G xs) (eh (encode G xs))).edgeSet,
  ¬(eD (encode G xs) (eh (encode G xs))).IsBridge e)↔_
 rw [l2,mf]
lemma uC (p:cx):kG p↔di.nn p.1 p.2:=by
 obtain ⟨x,w⟩:=p
 constructor
 ·rintro ⟨⟨hx,hw⟩,nU,bridges,parts⟩
  let n:=eh x
  let G:=eD x n
  let xs:=jo x n
  let ys:=jo w n
  change encode G xs=x at hx
  change encode G ys=w at hw
  have cub:=qC G xs ys
  have free:=p5 G xs ys
  have partition:=q7 G xs ys
  rw [hx,hw] at cub free partition
  exact ⟨n,G,xs,ys,hx,hw,cub.mp nU,free.mp bridges,partition.mp parts⟩
 ·rintro ⟨n,G,xs,ys,rfl,rfl,aE,bridges,parts⟩
  exact ⟨⟨sq G xs xs,sq G xs ys⟩,
   (qC G xs ys).mpr aE,(p5 G xs ys).mpr bridges,(q7 G xs ys).mpr parts⟩
theorem recognition_inNP : InNP Recognition:=by
 classical
 let v (p:cx):=decide (kG p)
 refine ⟨(Polynomial.X+1)*(4*Polynomial.X+1),v,FiniteAlphabet.sh.mpr ?_,?_⟩
 ·exact ⟨{qe with outputsFun:=qe.outputsFun}⟩
 ·intro x
  simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
   Polynomial.eval_ofNat,v,decide_eq_true_eq,uC] using di.AR x
end ae.pO
section

/- 二分图的边用行列坐标表示。三种颜色分别记录一条三边路径的中间边和两侧边。局部构造把指定颜色转换为指定路径。 -/
open di
namespace ae
open Finset
noncomputable section
abbrev aF (n:ℕ):=Fin n×Fin n
abbrev az (n:ℕ):=Z0 (aF n)
structure bH (n:ℕ) where
 left:Fin n
 right:Fin n
 leftEnd:Fin n
 rightEnd:Fin n
deriving DecidableEq,Fintype
def ba {n} (t:bH n) (k:Fin 3):aF n:=
 ![(t.left,t.right),(t.left,t.rightEnd),(t.leftEnd,t.right)] k
def bW {n} (G:az n) (t:bH n):=t.left≠t.leftEnd∧t.right≠t.rightEnd∧∀ k,ba t k∈G
def iN {n} (G:az n) (B:Z0 (bH n)):Prop:=
 (∀ t∈B,bW G t)∧∀ e∈G,∃! t,t∈B∧∃ k,ba t k=e
def cV {n} (G:az n) (v:Fin n):=G.filter (fun e=>e.1=v)
def bI {n} (G:az n) (v:Fin n):=G.filter (fun e=>e.2=v)
def cubic {n} (G:az n):=(∀ v,(cV G v).card=3)∧∀ v,(bI G v).card=3
def dF {n} (G:az n) (c:aF n→ Fin 3):=
 (∀ v k,∃! e,e∈cV G v∧c e=k)∧∀ v k,∃! e,e∈bI G v∧c e=k
def fC {n} (c:aF n→ Fin 3) (t:bH n):=∀ k,c (ba t k)=k
lemma rv {n} {G:az n} {t:bH n} (ok:bW G t):Function.Injective (ba t):=by
 obtain ⟨hl,hr,_⟩:=ok
 intro a b h
 fin_cases a<;>fin_cases b<;>simp_all [ba,Prod.ext_iff]
lemma pG {n} {G:az n} {B:Z0 (bH n)} (h:iN G B)
  {t s} (ht:t∈B) (hs:s∈B) {i j} (aP:ba t i=ba s j):t=s∧i=j:=by
 have edge:=(h.1 t ht).2.2 i
 have uq:=h.2 _ edge
 have ts:=uq.unique ⟨ht,i,rfl⟩ ⟨hs,j,aP.symm⟩
 subst s
 exact ⟨rfl,rv (h.1 t ht) aP⟩
lemma Bu {n} {G:az n} {B:Z0 (bH n)} (h:iN G B):
  B.card*3=G.card:=by
 let f (x:B×Fin 3):G:=⟨ba x.1.val x.2,(h.1 _ x.1.prop).2.2 x.2⟩
 have inj:Function.Injective f:=by
  rintro ⟨⟨t,ht⟩,i⟩ ⟨⟨s,hs⟩,j⟩ aP
  obtain ⟨rfl,rfl⟩:=pG h ht hs (congrArg Subtype.val aP)
  rfl
 have surj:Function.Surjective f:=by
  rintro ⟨e,he⟩
  obtain ⟨t,⟨ht,k,eq⟩,_⟩:=h.2 e he
  exact ⟨(⟨t,ht⟩,k),Subtype.ext eq⟩
 simpa using Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
lemma v6 {n} {G:az n} (h:cubic G):G.card=n*3:=by
 have count:=card_eq_sum_card_fiberwise (s:=G) (t:=(univ:Z0 (Fin n))) (f:=Prod.fst) (fun _ _=>mem_univ _)
 change G.card=∑ v:Fin n,(cV G v).card at count
 simpa [h.1] using count
lemma qY {α:Type*} [Z7 α] {S:Z0 α} (size:S.card=3)
  {a b x y:α} (am:a∈S) (bm:b∈S) (xm:x∈S) (ym:y∈S)
  (ab:a≠b) (xy:x≠y) (ax:a≠x) (ay:a≠y) (bx:b≠x) (by':b≠y):False:=by
 have sub:{a,b,x,y} ⊆ S:=by
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl<;>assumption
 have big:=card_le_card sub
 simp [ab,xy,ax,ay,bx,by',size] at big
lemma uA {n} {G:az n} {B:Z0 (bH n)} (h:iN G B) (hg:cubic G):
  Function.Bijective (fun t:B=>t.val.left)∧Function.Bijective (fun t:B=>t.val.right):=by
 have card:Fintype.card B=Fintype.card (Fin n):=by
  have eq:=(Bu h).trans (v6 hg)
  simpa using (Nat.eq_of_mul_eq_mul_right (by decide:0<3) eq)
 have diff {s t:bH n} (hs:s∈B) (ht:t∈B) (ne:s≠t) (i j:Fin 3):
   ba s i≠ba t j:=fun eq=>ne (pG h hs ht eq).1
 have own {t:bH n} (ht:t∈B) {i j:Fin 3} (ne:i≠j):
   ba t i≠ba t j:=fun eq=>ne (rv (h.1 _ ht) eq)
 constructor
 ·apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,card⟩
  rintro ⟨s,hs⟩ ⟨t,ht⟩ aP
  apply Subtype.ext
  by_contra ne
  change s.left=t.left at aP
  have s0:ba s 0∈cV G s.left:=mem_filter.mpr ⟨(h.1 _ hs).2.2 _,rfl⟩
  have s1:ba s 1∈cV G s.left:=mem_filter.mpr ⟨(h.1 _ hs).2.2 _,rfl⟩
  have t0:ba t 0∈cV G s.left:=mem_filter.mpr ⟨(h.1 _ ht).2.2 _,aP.symm⟩
  have t1:ba t 1∈cV G s.left:=mem_filter.mpr ⟨(h.1 _ ht).2.2 _,aP.symm⟩
  exact qY (hg.1 _) s0 s1 t0 t1 (own hs (by decide)) (own ht (by decide))
   (diff hs ht ne _ _) (diff hs ht ne _ _) (diff hs ht ne _ _) (diff hs ht ne _ _)
 ·apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,card⟩
  rintro ⟨s,hs⟩ ⟨t,ht⟩ aP
  apply Subtype.ext
  by_contra ne
  change s.right=t.right at aP
  have s0:ba s 0∈bI G s.right:=mem_filter.mpr ⟨(h.1 _ hs).2.2 _,rfl⟩
  have s2:ba s 2∈bI G s.right:=mem_filter.mpr ⟨(h.1 _ hs).2.2 _,rfl⟩
  have t0:ba t 0∈bI G s.right:=mem_filter.mpr ⟨(h.1 _ ht).2.2 _,aP.symm⟩
  have t2:ba t 2∈bI G s.right:=mem_filter.mpr ⟨(h.1 _ ht).2.2 _,aP.symm⟩
  exact qY (hg.2 _) s0 s2 t0 t2 (own hs (by decide)) (own ht (by decide))
   (diff hs ht ne _ _) (diff hs ht ne _ _) (diff hs ht ne _ _) (diff hs ht ne _ _)
end
end ae
namespace ae
open Finset
noncomputable section
def lw {n} (B:Z0 (bH n)) (e:aF n):Fin 3:=
 if h:∃ k,∃ t∈B,ba t k=e then h.choose else 0
lemma pF {n} {G:az n} {B:Z0 (bH n)} (h:iN G B)
  {t} (ht:t∈B):fC (lw B) t:=by
 intro k
 have ex:∃ i,∃ s∈B,ba s i=ba t k:=⟨k,t,ht,rfl⟩
 rw [lw,dif_pos ex]
 obtain ⟨s,hs,eq⟩:=ex.choose_spec
 exact (pG h hs ht eq).2
lemma nj {n} {G:az n} {B:Z0 (bH n)} (h:iN G B)
  (cg:aF n→ Fin n) (center:bH n→ Fin n) (j:Fin 3)
  (bij:Function.Bijective (fun t:B=>center t.val)) (role:∀ t,cg (ba t j)=center t)
  (v:Fin n):∃! e,e∈G.filter (fun e=>cg e=v)∧lw B e=j:=by
 obtain ⟨t,ht⟩:=bij.2 v
 refine ⟨ba t.val j,⟨mem_filter.mpr ⟨(h.1 _ t.prop).2.2 _,(role _).trans ht⟩,pF h t.prop j⟩,?_⟩
 rintro e ⟨hm,hj⟩
 obtain ⟨eg,sv⟩:=mem_filter.mp hm
 obtain ⟨s,⟨hs,k,rfl⟩,_⟩:=h.2 e eg
 rw [pF h hs k] at hj
 subst j
 have eq:(⟨s,hs⟩:B)=t:=bij.1 ((role s).symm.trans (sv.trans ht.symm))
 exact congrArg (fun x:B=>ba x.val k) eq
lemma mK {α:Type} [Z7 α] (S:Z0 α) (c:α→ Fin 3) (k:Fin 3):
  (S.filter (fun x=>c x=k)).card=1↔∃! x,x∈S∧c x=k:=by
 rw [card_eq_one]
 constructor
 ·rintro ⟨a,eq⟩
  have iff (x):x∈S∧c x=k↔x=a:=by
   simpa only [mem_filter,mem_singleton] using (show x∈S.filter (fun z=>c z=k)↔x∈({a}:Z0 α) by rw [eq])
  exact ⟨a,(iff a).mpr rfl,fun x h=>(iff x).mp h⟩
 ·rintro ⟨a,ha,uniq⟩
  refine ⟨a,?_⟩
  ext x
  simp only [mem_filter,mem_singleton]
  exact ⟨uniq x,fun e=>e ▸ ha⟩
lemma tt {α:Type} [Z7 α] (S:Z0 α) (c:α→ Fin 3) (size:S.card=3)
  (h0:∃! x,x∈S∧c x=0) (h12:(∃! x,x∈S∧c x=1)∨(∃! x,x∈S∧c x=2))
  (k:Fin 3):∃! x,x∈S∧c x=k:=by
 have count:=card_eq_sum_card_fiberwise (s:=S) (t:=(univ:Z0 (Fin 3))) (f:=c) (fun _ _=>mem_univ _)
 rw [size,Fin.sum_univ_three] at count
 let M (j:Fin 3):=(S.filter (fun x=>c x=j)).card
 change 3=M 0+M 1+M 2 at count
 have z:M 0=1:=(mK S c 0).mpr h0
 have sides:M 1=1∨M 2=1:=h12.imp (mK S c 1).mpr (mK S c 2).mpr
 apply (mK S c k).mp
 change M k=1
 fin_cases k
 ·exact z
 ·change M 1=1;omega
 ·change M 2=1;omega
lemma u1 {n} {G:az n} {B:Z0 (bH n)} (h:iN G B) (hg:cubic G):
  dF G (lw B):=by
 obtain ⟨left,right⟩:=uA h hg
 constructor
 ·intro v
  apply tt _ _ (hg.1 v) (nj h Prod.fst bH.left 0 left (fun _=>rfl) v)
  exact Or.inl (nj h Prod.fst bH.left 1 left (fun _=>rfl) v)
 ·intro v
  apply tt _ _ (hg.2 v) (nj h Prod.snd bH.right 0 right (fun _=>rfl) v)
  exact Or.inr (nj h Prod.snd bH.right 2 right (fun _=>rfl) v)
lemma ox {n} {G:az n} {c:aF n→ Fin 3} (hc:dF G c)
  {e f:aF n} (eg:e∈G) (fg:f∈G) (eq:e.1=f.1) (color:c e=c f):e=f:=
 (hc.1 f.1 (c f)).unique ⟨mem_filter.mpr ⟨eg,eq⟩,color⟩ ⟨mem_filter.mpr ⟨fg,rfl⟩,rfl⟩
lemma pi {n} {G:az n} {c:aF n→ Fin 3} (hc:dF G c)
  {e f:aF n} (eg:e∈G) (fg:f∈G) (eq:e.2=f.2) (color:c e=c f):e=f:=
 (hc.2 f.2 (c f)).unique ⟨mem_filter.mpr ⟨eg,eq⟩,color⟩ ⟨mem_filter.mpr ⟨fg,rfl⟩,rfl⟩
lemma oD {n} {G:az n} {c:aF n→ Fin 3} (hc:dF G c)
  (e:aF n) (he:e∈G) (h0:c e=0):
  ∃ t,bW G t∧fC c t∧ba t 0=e:=by
 rcases e with ⟨b,w⟩
 obtain ⟨⟨l,r⟩,⟨hx,h1⟩,_⟩:=hc.1 b 1
 obtain ⟨lx,lb⟩:=mem_filter.mp hx
 change l=b at lb
 subst l
 obtain ⟨⟨u,v⟩,⟨hy,h2⟩,_⟩:=hc.2 w 2
 obtain ⟨uy,vw⟩:=mem_filter.mp hy
 change v=w at vw
 subst v
 refine ⟨⟨b,w,u,r⟩,⟨?_,?_,?_⟩,?_,rfl⟩
 ·change b≠u
  rintro rfl
  omega
 ·change w≠r
  rintro rfl
  omega
 ·intro k;fin_cases k<;>assumption
 ·intro k;fin_cases k<;>assumption
lemma uz {n} {G:az n} {c:aF n→ Fin 3} (hc:dF G c)
  {t s:bH n} (vt:bW G t) (vs:bW G s) (ct:fC c t) (cs:fC c s)
  (dH:ba t 0=ba s 0):t=s:=by
 have l:=congrArg Prod.fst dH
 have r:=congrArg Prod.snd dH
 have wing1:=ox hc (vt.2.2 1) (vs.2.2 1) l ((ct 1).trans (cs 1).symm)
 have wing2:=pi hc (vt.2.2 2) (vs.2.2 2) r ((ct 2).trans (cs 2).symm)
 cases t;cases s
 simp_all [ba,Prod.ext_iff]
lemma Bv {n} {G:az n} {c:aF n→ Fin 3} (hc:dF G c)
  {t s:bH n} (vt:bW G t) (vs:bW G s) (ct:fC c t) (cs:fC c s)
  {i j} (aP:ba t i=ba s j):t=s:=by
 have eq:=(ct i).symm.trans ((congrArg c aP).trans (cs j))
 subst j
 apply uz hc vt vs ct cs
 fin_cases i
 ·exact aP
 ·exact ox hc (vt.2.2 0) (vs.2.2 0) (show t.left=s.left from congrArg Prod.fst aP) ((ct 0).trans (cs 0).symm)
 ·exact pi hc (vt.2.2 0) (vs.2.2 0) (show t.right=s.right from congrArg Prod.snd aP) ((ct 0).trans (cs 0).symm)
lemma u3 {n} {G:az n} {c:aF n→ Fin 3} (hc:dF G c) (e:aF n) (he:e∈G):
  ∃ t,bW G t∧fC c t∧∃ i,ba t i=e:=by
 generalize h:c e=k
 fin_cases k
 ·obtain ⟨t,v,bI,h⟩:=oD hc e he h
  exact ⟨t,v,bI,0,h⟩
 ·obtain ⟨f,⟨mem,c0⟩,_⟩:=hc.1 e.1 0
  obtain ⟨fg,cV⟩:=mem_filter.mp mem
  obtain ⟨t,v,bI,eq⟩:=oD hc f fg c0
  exact ⟨t,v,bI,1,ox hc (v.2.2 1) he ((congrArg Prod.fst eq).trans cV) ((bI 1).trans h.symm)⟩
 ·obtain ⟨f,⟨mem,c0⟩,_⟩:=hc.2 e.2 0
  obtain ⟨fg,column⟩:=mem_filter.mp mem
  obtain ⟨t,v,bI,eq⟩:=oD hc f fg c0
  exact ⟨t,v,bI,2,pi hc (v.2.2 2) he ((congrArg Prod.snd eq).trans column) ((bI 2).trans h.symm)⟩
lemma wC {n} (G:az n) (req:Z0 (bH n)) (hg:cubic G):
  (∃ B,iN G B∧req⊆B)↔∃ c,dF G c∧∀ t∈req,bW G t∧fC c t:=by
 classical
 constructor
 ·rintro ⟨B,h,sub⟩
  exact ⟨lw B,u1 h hg,fun t ht=>⟨h.1 _ (sub ht),pF h (sub ht)⟩⟩
 ·rintro ⟨c,hc,reqc⟩
  let B:=univ.filter (fun t=>bW G t∧fC c t)
  refine ⟨B,⟨fun t h=>(mem_filter.mp h).2.1,?_⟩,fun t ht=>mem_filter.mpr ⟨mem_univ _,reqc t ht⟩⟩
  intro e he
  obtain ⟨t,vt,ct,k,tk⟩:=u3 hc e he
  refine ⟨t,⟨mem_filter.mpr ⟨mem_univ _,vt,ct⟩,k,tk⟩,?_⟩
  rintro s ⟨sm,j,sj⟩
  have sc:=(mem_filter.mp sm).2
  exact Bv hc sc.1 vt sc.2 ct (sj.trans tk.symm)
end
end ae
namespace ae
open Finset
noncomputable section
def p4:az 3:=univ.erase (0,0)
def cB (c:Fin 3):bH 3:=⟨c+1,c+2,c,c⟩
def hR (c:Fin 3) (e:aF 3):=e.1+e.2+c
abbrev fD (f:Fin 3→ Fin 3):=f 0≠f 1∧f 0≠f 2∧f 1≠f 2
def k2 (m:aF 3→ Fin 3) (out:Fin 3) (i j:Fin 3):=
 if i=0∧j=0 then out else m (i,j)
abbrev kU (m:aF 3→ Fin 3) (out:Fin 3):=
 (∀ i,fD (fun j=>m (i,j)))∧∀ j,fD (fun i=>k2 m out i j)
def iE (s:Fin 6):Fin 3→ Fin 3:=
 ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] s
lemma lP (f:Fin 3→ Fin 3) (distinct':fD f):∃ s,f=iE s:=by
 have all:∀ a b c:Fin 3,a≠b→ a≠c→ b≠c→
   ∃ s:Fin 6,iE s 0=a∧iE s 1=b∧iE s 2=c:=by decide+kernel
 obtain ⟨s,ha,hb,hc⟩:=all (f 0) (f 1) (f 2) distinct'.1 distinct'.2.1 distinct'.2.2
 exact ⟨s,funext fun i=>by fin_cases i<;>first | exact ha.symm | exact hb.symm | exact hc.symm⟩
def j2 (a b c:Fin 6) (x:aF 3):Fin 3:=![iE a,iE b,iE c] x.1 x.2
lemma qf (m:aF 3→ Fin 3) (h:∀ i,fD (fun j=>m (i,j))):
  ∃ a b c,m=j2 a b c:=by
 obtain ⟨a,ha⟩:=lP _ (h 0)
 obtain ⟨b,hb⟩:=lP _ (h 1)
 obtain ⟨c,hc⟩:=lP _ (h 2)
 refine ⟨a,b,c,?_⟩
 funext ⟨i,j⟩
 fin_cases i
 ·exact congrFun ha j
 ·exact congrFun hb j
 ·exact congrFun hc j
set_option maxHeartbeats 2000000 in
lemma BD (m:aF 3→ Fin 3) (out:Fin 3) (h:kU m out):out=m (0,0):=by
 have finite:∀ a b c:Fin 6,∀ y:Fin 3,
   (∀ j,fD (fun i=>k2 (j2 a b c) y i j))→ y=j2 a b c (0,0):=by decide+kernel
 obtain ⟨a,b,c,rfl⟩:=qf m h.1
 exact finite a b c out h.2
set_option maxHeartbeats 2000000 in
lemma zg (m:aF 3→ Fin 3) (out k:Fin 3) (h:kU m out) (pinned:fC m (cB k)):
  out=k∧m=hR k:=by
 have aM:∀ a b c:Fin 6,∀ y k:Fin 3,
   (∀ j,fD (fun i=>k2 (j2 a b c) y i j))→
   (∀ j,j2 a b c (ba (cB k) j)=j)→
   y=k∧∀ i j,j2 a b c (i,j)=hR k (i,j):=by decide+kernel
 obtain ⟨a,b,c,rfl⟩:=qf m h.1
 obtain ⟨eq,full⟩:=aM a b c out k h.2 pinned
 exact ⟨eq,funext fun ⟨i,j⟩=>full i j⟩
lemma k6 (k:Fin 3):
  bW p4 (cB k)∧fC (hR k) (cB k)∧kU (hR k) k:=by
 have d9:∀ k:Fin 3,(cB k).left≠(cB k).leftEnd∧(cB k).right≠(cB k).rightEnd∧
   (∀ i,ba (cB k) i∈p4)∧(∀ i,hR k (ba (cB k) i)=i)∧kU (hR k) k:=by decide+kernel
 obtain ⟨hl,hr,edge,color,legal⟩:=d9 k
 exact ⟨⟨hl,hr,edge⟩,color,legal⟩
end
end ae
namespace ae
open Finset OMA.S_mo_267038
noncomputable section
structure dq (n m:ℕ) where
 L:Fin n→ Fin m
 R:Fin n→ Fin m
 li:Function.Injective L
 ri:Function.Injective R
 apart:∀ i j,L i≠R j
def dj {n m} (d:dq n m) (G:az n):SimpleGraph (Fin m) where
 Adj u v:=∃ i j,(i,j)∈G∧((u=d.L i∧v=d.R j)∨(v=d.L i∧u=d.R j))
 symm:=⟨by rintro _ _ ⟨i,j,ij,h⟩;exact ⟨i,j,ij,h.symm⟩⟩
 loopless:=⟨by rintro x ⟨i,j,_,h | h⟩<;>exact d.apart i j (h.1.symm.trans h.2)⟩
def aU {n m} (d:dq n m) (e:aF n):=s(d.L e.1,d.R e.2)
lemma pI {n m} (d:dq n m):Function.Injective (aU d):=by
 rintro ⟨i,j⟩ ⟨u,v⟩ h
 rcases Sym2.eq_iff.mp h with h | h
 ·exact Prod.ext (d.li h.1) (d.ri h.2)
 ·exact (d.apart i v h.1).elim
def cL {n m} (d:dq n m) (t:bH n):Fin 4→ Fin m:=
 ![d.R t.rightEnd,d.L t.left,d.R t.right,d.L t.leftEnd]
def aS {n m} (d:dq n m) (t:bH n):=(univ:Z0 (Fin 3)).image (fun k=>aU d (ba t k))
lemma k4 {n m} (d:dq n m) (t:bH n):pathEdges (cL d t)=aS d t:=by
 ext e
 simp [pathEdges,cL,aS,ba,Fin.exists_fin_succ,aU,Sym2.eq_swap]
 tauto
lemma xU {n} {G:az n} {t s:bH n} (vt:bW G t) (vs:bW G s)
  (ht:∀ k,∃ j,ba t k=ba s j):t=s:=by
 obtain ⟨i,hi⟩:=ht 0
 obtain ⟨j,hj⟩:=ht 1
 obtain ⟨k,hk⟩:=ht 2
 obtain ⟨tl,tr,_⟩:=vt
 obtain ⟨sl,sr,_⟩:=vs
 cases t;cases s
 fin_cases i<;>fin_cases j<;>fin_cases k<;>simp_all [ba,Prod.ext_iff]
lemma B3 {n m} (d:dq n m) {G:az n} {t s:bH n} (vt:bW G t) (vs:bW G s)
  (eq:aS d t=aS d s):t=s:=by
 apply xU vt vs
 intro k
 have h:aU d (ba t k)∈aS d s:=eq ▸ mem_image_of_mem _ (mem_univ k)
 obtain ⟨j,_,hj⟩:=mem_image.mp h
 exact ⟨j,pI d hj.symm⟩
lemma j4 {n m} (d:dq n m) {G:az n} (i:Fin n) (v:Fin m):
  (dj d G).Adj (d.L i) v↔∃ j,(i,j)∈G∧v=d.R j:=by
 constructor
 ·rintro ⟨u,j,edge,h | h⟩
  ·exact ⟨j,d.li h.1 ▸ edge,h.2⟩
  ·exact (d.apart _ _ h.2).elim
 ·rintro ⟨j,edge,rfl⟩
  exact ⟨i,j,edge,Or.inl ⟨rfl,rfl⟩⟩
lemma kQ {n m} (d:dq n m) {G:az n} (j:Fin n) (v:Fin m):
  (dj d G).Adj (d.R j) v↔∃ i,(i,j)∈G∧v=d.L i:=by
 constructor
 ·rintro ⟨i,u,edge,h | h⟩
  ·exact (d.apart _ _ h.1.symm).elim
  ·exact ⟨i,d.ri h.2 ▸ edge,h.1⟩
 ·rintro ⟨i,edge,rfl⟩
  exact ⟨i,j,edge,Or.inr ⟨rfl,rfl⟩⟩
lemma r6 {n m} (d:dq n m) {G:az n} {t:bH n} (v:bW G t):
  IsPath (dj d G) (cL d t):=by
 refine ⟨?_,(kQ d _ _).mpr ⟨_,v.2.2 1,rfl⟩,(j4 d _ _).mpr ⟨_,v.2.2 0,rfl⟩,(kQ d _ _).mpr ⟨_,v.2.2 2,rfl⟩⟩
 intro i j h
 have left:=d.li.ne v.1
 have right:=d.ri.ne v.2.1
 fin_cases i<;>fin_cases j<;>simp_all [cL]<;>grind [d.apart]
def ny {m} (a:Fin 4→ Fin m):Fin 4→ Fin m:=![a 3,a 2,a 1,a 0]
lemma Ab {m} (a:Fin 4→ Fin m):pathEdges (ny a)=pathEdges a:=by
 ext e
 simp [pathEdges,ny,Sym2.eq_swap]
 tauto
lemma yF {n m} (d:dq n m) {G:az n} (a:Fin 4→ Fin m)
  (ok:IsPath (dj d G) a):∃ t,bW G t∧pathEdges a=aS d t:=by
 obtain ⟨inj,h01,h12,h23⟩:=ok
 obtain ⟨i,j,mid,lr | rl⟩:=h12
 ·obtain ⟨v,left,e0⟩:=(j4 d i (a 0)).mp (lr.1 ▸ h01.symm)
  obtain ⟨u,right,e3⟩:=(kQ d j (a 3)).mp (lr.2 ▸ h23)
  let t:bH n:=⟨i,j,u,v⟩
  have aeq:a=cL d t:=by funext k;fin_cases k<;>first | exact e0 | exact lr.1 | exact lr.2 | exact e3
  refine ⟨t,⟨?_,?_,?_⟩,aeq ▸ k4 d t⟩
  ·intro h;exact (by decide:(1:Fin 4)≠3) (inj (lr.1.trans ((congrArg d.L h).trans e3.symm)))
  ·intro h;exact (by decide:(2:Fin 4)≠0) (inj (lr.2.trans ((congrArg d.R h).trans e0.symm)))
  ·intro k;fin_cases k<;>assumption
 ·obtain ⟨v,left,e3⟩:=(j4 d i (a 3)).mp (rl.1 ▸ h23)
  obtain ⟨u,right,e0⟩:=(kQ d j (a 0)).mp (rl.2 ▸ h01.symm)
  let t:bH n:=⟨i,j,u,v⟩
  have aeq:ny a=cL d t:=by funext k;fin_cases k<;>first | exact e3 | exact rl.1 | exact rl.2 | exact e0
  refine ⟨t,⟨?_,?_,?_⟩,(Ab a).symm.trans (aeq ▸ k4 d t)⟩
  ·intro h;exact (by decide:(2:Fin 4)≠0) (inj (rl.1.trans ((congrArg d.L h).trans e0.symm)))
  ·intro h;exact (by decide:(1:Fin 4)≠3) (inj (rl.2.trans ((congrArg d.R h).trans e3.symm)))
  ·intro k;fin_cases k<;>assumption
lemma tH {n m} (d:dq n m) {G:az n} (e:aF n):
  aU d e∈(dj d G).edgeSet↔e∈G:=by
 change (dj d G).Adj (d.L e.1) (d.R e.2)↔e∈G
 rw [j4]
 constructor
 ·rintro ⟨j,edge,eq⟩
  simpa only [←d.ri eq] using edge
 ·exact fun h=>⟨_,h,rfl⟩
lemma qL {n m} (d:dq n m) {G:az n} (e:Sym2 (Fin m)) (h:e∈(dj d G).edgeSet):
  ∃ f∈G,aU d f=e:=by
 induction e using Sym2.inductionOn with
 | _ u v=>
  obtain ⟨i,j,edge,eq | eq⟩:=h
  ·exact ⟨(i,j),edge,by dsimp only at eq;rw [eq.1,eq.2];rfl⟩
  ·exact ⟨(i,j),edge,by dsimp only at eq;rw [eq.1,eq.2];exact Sym2.eq_swap⟩
lemma mD {n m} (d:dq n m) (t:bH n) (e:aF n):
  aU d e∈aS d t↔∃ k,ba t k=e:=by
 simp [aS,pI d|>.eq_iff]
end
end ae
namespace ae
open Finset OMA.S_mo_267038
noncomputable section
lemma BP {n m} (d:dq n m) {G:az n} {t:bH n} (h:IsPath (dj d G) (cL d t)):
  bW G t:=by
 obtain ⟨inj,h01,h12,h23⟩:=h
 have p {i j} (edge:(dj d G).Adj (d.L i) (d.R j)):(i,j)∈G:=(tH d _).mp edge
 refine ⟨fun e=>(by decide:(1:Fin 4)≠3) (inj (show cL d t 1=cL d t 3 from congrArg d.L e)),
  fun e=>(by decide:(2:Fin 4)≠0) (inj (show cL d t 2=cL d t 0 from congrArg d.R e)),?_⟩
 intro k
 fin_cases k
 ·exact p h12
 ·exact p h01.symm
 ·exact p h23.symm
lemma yV {n m} (d:dq n m) (G:az n) (xs:Z9 (bH n)):
  Extends (dj d G) (xs.map (cL d))↔∃ B,iN G B∧xs.toFinset⊆B:=by
 classical
 constructor
 ·rintro ⟨parts,req,ep,cover⟩
  let B:=(univ:Z0 (bH n)).filter (fun t=>bW G t∧aS d t∈parts)
  refine ⟨B,⟨fun t ht=>(mem_filter.mp ht).2.1,?_⟩,?_⟩
  ·intro e he
   obtain ⟨P,⟨Pin,inP⟩,unique⟩:=cover (aU d e) ((tH d e).mpr he)
   obtain ⟨a,ha,Peq⟩:=ep P Pin
   obtain ⟨t,vt,tP⟩:=yF d a ha
   have full:=Peq.trans tP
   refine ⟨t,⟨mem_filter.mpr ⟨mem_univ _,vt,full ▸ Pin⟩,(mD d t e).mp (full ▸ inP)⟩,?_⟩
   rintro s ⟨sm,contains⟩
   have sc:=(mem_filter.mp sm).2
   exact B3 d sc.1 vt ((unique _ ⟨sc.2,(mD d s e).mpr contains⟩).trans full)
  ·intro t ht
   have inX:=List.mem_toFinset.mp ht
   have spec:=req _ (List.mem_map.mpr ⟨t,inX,rfl⟩)
   exact mem_filter.mpr ⟨mem_univ _,BP d spec.1,k4 d t ▸ spec.2⟩
 ·rintro ⟨B,h,sub⟩
  refine ⟨B.image (aS d),?_,?_,?_⟩
  ·intro a ha
   obtain ⟨t,mem,rfl⟩:=List.mem_map.mp ha
   have ht:=sub (List.mem_toFinset.mpr mem)
   exact ⟨r6 d (h.1 _ ht),k4 d t ▸ mem_image_of_mem _ ht⟩
  ·intro P hp
   obtain ⟨t,ht,rfl⟩:=mem_image.mp hp
   exact ⟨cL d t,r6 d (h.1 _ ht),(k4 d t).symm⟩
  ·intro e he
   obtain ⟨f,fg,rfl⟩:=qL d e he
   obtain ⟨t,⟨ht,tm⟩,uq⟩:=h.2 f fg
   refine ⟨aS d t,⟨mem_image_of_mem _ ht,(mD d t f).mpr tm⟩,?_⟩
   rintro P ⟨pm,contains⟩
   obtain ⟨s,hs,rfl⟩:=mem_image.mp pm
   exact congrArg (aS d) (uq s ⟨hs,(mD d s f).mp contains⟩)
lemma oQ {n m} (d:dq n m) (G:az n) (xs:Z9 (bH n)) (hg:cubic G):
  Extends (dj d G) (xs.map (cL d))↔∃ c,dF G c∧∀ t∈xs,bW G t∧fC c t:=by
 rw [yV d G xs,wC G xs.toFinset hg]
 simp
end
end ae
namespace ae
open Finset
noncomputable section
abbrev aQ {n} (M:Z0 (aF n)):=Fin n⊕ (M×Fin 3)
abbrev dM {n} {M:Z0 (aF n)}:aQ M→ Type
 | .inl _=>Fin n
 | .inr _=>Fin 3
def cU {n} (G M:az n):aQ M→ aQ M→ Prop
 | .inl i,.inl j=>(i,j)∈G∧(i,j)∉M
 | .inl i,.inr (s,j)=>i=s.val.1∧j=0
 | .inr (s,i),.inl j=>j=s.val.2∧i=0
 | .inr (s,i),.inr (t,j)=>s=t∧¬(i=0∧j=0)
def ap {n} (M:az n) (right:Z4) (v:aQ M):dM v→ aQ M:=
 match v with
 | .inl i=>fun j=>
   let e:aF n:=if right then (j,i) else (i,j)
   if h:e∈M then .inr (⟨e,h⟩,0) else .inl j
 | .inr (s,i)=>fun j=>if i=0∧j=0 then .inl (if right then s.val.1 else s.val.2) else .inr (s,j)
def gl {n} {M:az n} (G:az n) (right:Z4) (v:aQ M):dM v→ Prop:=
 match v with
 | .inl i=>fun j=>(if right then (j,i) else (i,j))∈G
 | .inr _=>fun _=>True
lemma o1 {n} (M:az n) (right:Z4) (v:aQ M):Function.Injective (ap M right v):=by
 cases v with
 | inl i=>
  intro j k eq
  cases right<;>simp only [ap,Bool.false_eq_true,if_false,if_true] at eq<;>
   split at eq<;>split at eq<;>simp_all
 | inr pair=>
  obtain ⟨s,i⟩:=pair
  intro j k eq
  simp only [ap] at eq
  split at eq<;>split at eq<;>simp_all
lemma o2 {n} (G M:az n) (sub:M⊆G) (right:Z4) (v w:aQ M):
  (if right then cU G M w v else cU G M v w)↔
   ∃ j,gl G right v j∧ap M right v j=w:=by
 cases v with
 | inl i=>
  cases w with
  | inl j=>
   cases right<;>simp only [cU,gl,ap,Bool.false_eq_true,if_false,if_true]
   all_goals
    constructor
    ·rintro ⟨edge,off⟩
     exact ⟨j,edge,by simp [off]⟩
    ·rintro ⟨k,edge,eq⟩
     split at eq
     ·contradiction
     ·cases eq;exact ⟨edge,by assumption⟩
  | inr pair=>
   obtain ⟨⟨⟨u,z⟩,mem⟩,k⟩:=pair
   cases right<;>simp only [cU,gl,ap,Bool.false_eq_true,if_false,if_true]
   all_goals
    constructor
    ·rintro ⟨rfl,rfl⟩
     exact ⟨_,sub mem,by simp [mem]⟩
    ·rintro ⟨j,_,eq⟩
     split at eq
     ·cases eq;exact ⟨rfl,rfl⟩
     ·contradiction
 | inr pair=>
  obtain ⟨s,i⟩:=pair
  cases w with
  | inl j=>
   cases right<;>simp only [cU,gl,ap,Bool.false_eq_true,if_false,if_true,true_and]
   all_goals
    constructor
    ·rintro ⟨rfl,rfl⟩
     exact ⟨0,by simp⟩
    ·rintro ⟨k,eq⟩
     split at eq
     ·cases eq;exact ⟨rfl,by tauto⟩
     ·contradiction
  | inr pair=>
   obtain ⟨t,j⟩:=pair
   cases right<;>simp only [cU,gl,ap,Bool.false_eq_true,if_false,if_true,true_and]
   all_goals
    constructor
    ·rintro ⟨rfl,off⟩
     exact ⟨j,by simp_all [and_comm]⟩
    ·rintro ⟨k,eq⟩
     split at eq
     ·contradiction
     ·cases eq;exact ⟨rfl,by tauto⟩
def fY {α:Type} (ok:α→ Prop) (c:α→ Fin 3):=∀ k,∃! x,ok x∧c x=k
lemma oP {α β:Type} (f:α→β) (inj:Function.Injective f) (ok:α→ Prop)
  (ok':β→ Prop) (rel:∀ y,ok' y↔∃ x,ok x∧f x=y) (c:β→ Fin 3):
  fY ok' c↔fY ok (fun i=>c (f i)):=by
 constructor
 ·intro h k
  obtain ⟨y,⟨ii,hy⟩,uq⟩:=h k
  obtain ⟨i,oi,rfl⟩:=(rel y).mp ii
  exact ⟨i,⟨oi,hy⟩,fun j hj=>inj (uq _ ⟨(rel _).mpr ⟨j,hj.1,rfl⟩,hj.2⟩)⟩
 ·intro h k
  obtain ⟨i,⟨oi,ci⟩,uq⟩:=h k
  refine ⟨f i,⟨(rel _).mpr ⟨i,oi,rfl⟩,ci⟩,?_⟩
  rintro y ⟨oy,cy⟩
  obtain ⟨j,oj,rfl⟩:=(rel y).mp oy
  exact congrArg f (uq _ ⟨oj,cy⟩)
def iy {α:Type} (R:α→α→ Prop) (c:α→α→ Fin 3):=
 (∀ v,fY (R v) (c v))∧∀ v,fY (fun w=>R w v) (fun w=>c w v)
lemma pp {n} (G M:az n) (sub:M⊆G) (c:aQ M→ aQ M→ Fin 3):
  iy (cU G M) c↔
   (∀ v,fY (gl G false v) (fun j=>c v (ap M false v j)))∧
   (∀ v,fY (gl G true v) (fun i=>c (ap M true v i) v)):=by
 apply and_congr<;>apply forall_congr'<;>intro v
 ·exact oP _ (o1 M false v) _ _ (o2 G M sub false v) _
 ·exact oP _ (o1 M true v) _ _ (o2 G M sub true v) _
end
end ae
namespace ae
open Finset
noncomputable section
lemma mQ (f:Fin 3→ Fin 3):fY (fun _=>True) f↔fD f:=by
 constructor
 ·intro h
  have inj:Function.Injective f:=fun i j eq=>(h (f j)).unique ⟨trivial,eq⟩ ⟨trivial,rfl⟩
  exact ⟨inj.ne (by decide),inj.ne (by decide),inj.ne (by decide)⟩
 ·intro h
  obtain ⟨s,rfl⟩:=lP f h
  have tab:∀ s:Fin 6,∀ k:Fin 3,∃! i,iE s i=k:=by unfold ExistsUnique;decide+kernel
  simpa [fY] using tab s
def gN {n} {M:az n} (c:aQ M→ aQ M→ Fin 3) (s:M) (e:aF 3):=
 c (.inr (s,e.1)) (ap M false (.inr (s,e.1)) e.2)
def l7 {n} {M:az n} (c:aQ M→ aQ M→ Fin 3) (s:M):=
 c (.inl s.val.1) (.inr (s,0))
lemma qP {n} {M:az n} (c:aQ M→ aQ M→ Fin 3) (s:M) (i j:Fin 3):
  k2 (gN c s) (l7 c s) i j=c (ap M true (.inr (s,j)) i) (.inr (s,j)):=by
 by_cases h:i=0∧j=0
 ·obtain ⟨rfl,rfl⟩:=h
  rfl
 ·have rh:¬(j=0∧i=0):=by tauto
  simp [k2,gN,ap,h,rh]
lemma qQ {n} {G M:az n} (sub:M⊆G) {c:aQ M→ aQ M→ Fin 3}
  (law:iy (cU G M) c) (s:M):kU (gN c s) (l7 c s):=by
 have f7:=(pp G M sub c).mp law
 refine ⟨fun i=>(mQ _).mp (f7.1 (.inr (s,i))),?_⟩
 intro j
 simp only [qP]
 exact (mQ _).mp (f7.2 (.inr (s,j)))
def hE {n} {M:az n} (c:aQ M→ aQ M→ Fin 3) (e:aF n):=
 c (.inl e.1) (ap M false (.inl e.1) e.2)
lemma zU {n} {G M:az n} (sub:M⊆G) {c:aQ M→ aQ M→ Fin 3}
  (law:iy (cU G M) c) (i j:Fin n):
  hE c (i,j)=c (ap M true (.inl j) i) (.inl j):=by
 by_cases h:(i,j)∈M
 ·have eq:=BD _ _ (qQ sub law (⟨(i,j),h⟩:M))
  simpa [hE,ap,h,l7,gN] using eq
 ·simp [hE,ap,h]
lemma nz {n} (G:az n) (c:aF n→ Fin 3):
  dF G c↔iy (fun i j=>(i,j)∈G) (fun i j=>c (i,j)):=by
 constructor
 ·rintro ⟨rowLaw,colLaw⟩
  constructor
  ·intro i k
   obtain ⟨⟨u,j⟩,⟨ok,bI⟩,uq⟩:=rowLaw i k
   obtain ⟨mem,eq⟩:=mem_filter.mp ok
   change u=i at eq
   subst u
   exact ⟨j,⟨mem,bI⟩,fun z hz=>congrArg Prod.snd (uq (i,z) ⟨mem_filter.mpr ⟨hz.1,rfl⟩,hz.2⟩)⟩
  ·intro j k
   obtain ⟨⟨i,v⟩,⟨ok,bI⟩,uq⟩:=colLaw j k
   obtain ⟨mem,eq⟩:=mem_filter.mp ok
   change v=j at eq
   subst v
   exact ⟨i,⟨mem,bI⟩,fun z hz=>congrArg Prod.fst (uq (z,j) ⟨mem_filter.mpr ⟨hz.1,rfl⟩,hz.2⟩)⟩
 ·rintro ⟨rowLaw,colLaw⟩
  constructor
  ·intro i k
   obtain ⟨j,⟨mem,bI⟩,uq⟩:=rowLaw i k
   refine ⟨(i,j),⟨mem_filter.mpr ⟨mem,rfl⟩,bI⟩,?_⟩
   rintro ⟨u,v⟩ ⟨hm,cv⟩
   obtain ⟨edge,iv⟩:=mem_filter.mp hm
   change u=i at iv
   subst u
   exact Prod.ext rfl (uq v ⟨edge,cv⟩)
  ·intro j k
   obtain ⟨i,⟨mem,bI⟩,uq⟩:=colLaw j k
   refine ⟨(i,j),⟨mem_filter.mpr ⟨mem,rfl⟩,bI⟩,?_⟩
   rintro ⟨u,v⟩ ⟨hm,cu⟩
   obtain ⟨edge,iv⟩:=mem_filter.mp hm
   change v=j at iv
   subst v
   exact Prod.ext (uq u ⟨edge,cu⟩) rfl
lemma zS {n} {G M:az n} (sub:M⊆G) {c:aQ M→ aQ M→ Fin 3}
  (law:iy (cU G M) c):dF G (hE c):=by
 have f7:=(pp G M sub c).mp law
 apply (nz ..).mpr
 constructor
 ·intro i;exact f7.1 (.inl i)
 ·intro j
  simp only [zU sub law]
  exact f7.2 (.inl j)
def cq {n} (M:az n) (c:aF n→ Fin 3):aQ M→ aQ M→ Fin 3
 | .inl i,.inl j=>c (i,j)
 | .inl _,.inr (s,_)=>c s.val
 | .inr (s,_),.inl _=>c s.val
 | .inr (s,i),.inr (_,j)=>hR (c s.val) (i,j)
lemma r4 {n} (M:az n) (c:aF n→ Fin 3) (i j:Fin n):
  hE (cq M c) (i,j)=c (i,j)∧cq M c (ap M true (.inl j) i) (.inl j)=c (i,j):=by
 by_cases h:(i,j)∈M<;>simp [hE,cq,ap,h]
lemma oR {n} (M:az n) (c:aF n→ Fin 3) (s:M):
  gN (cq M c) s=hR (c s.val):=by
 funext ⟨i,j⟩
 by_cases h:i=0∧j=0
 ·obtain ⟨rfl,rfl⟩:=h
  simp [hR,gN,cq,ap]
 ·simp [gN,cq,ap,h]
lemma y0 {n} {G M:az n} (sub:M⊆G) {c:aF n→ Fin 3} (hc:dF G c):
  iy (cU G M) (cq M c):=by
 have old:=(nz G c).mp hc
 apply (pp G M sub _).mpr
 constructor
 ·rintro (i | ⟨s,i⟩)
  ·change fY _ (fun j=>hE (cq M c) (i,j))
   simp only [(r4 M c ..).1]
   exact old.1 i
  ·change fY (fun _=>True) (fun j=>gN (cq M c) s (i,j))
   rw [oR,mQ]
   exact (k6 (c s.val)).2.2.1 i
 ·rintro (j | ⟨s,j⟩)
  ·simp only [(r4 M c ..).2]
   exact old.2 j
  ·simp only [←qP,oR]
   exact (mQ _).mpr ((k6 (c s.val)).2.2.2 j)
def sb {n} {M:az n} (c:aQ M→ aQ M→ Fin 3) (s:M) (k:Fin 3):=
 ∀ i,c (.inr (s,(ba (cB k) i).1)) (.inr (s,(ba (cB k) i).2))=i
lemma se {n} {M:az n} (c:aQ M→ aQ M→ Fin 3) (s:M) (k:Fin 3):
  sb c s k↔fC (gN c s) (cB k):=by
 apply forall_congr' fun i=>?_
 have gl:=(k6 k).1.2.2 i
 have off:¬((ba (cB k) i).1=0∧(ba (cB k) i).2=0):=by
  rintro ⟨h1,h2⟩
  exact (mem_erase.mp gl).1 (Prod.ext h1 h2)
 simp [gN,ap,off]
lemma w5 {n} (G M:az n) (sub:M⊆G) (wanted:M→ Fin 3):
  (∃ c,dF G c∧∀ s:M,c s.val=wanted s)↔
  ∃ C,iy (cU G M) C∧∀ s:M,sb C s (wanted s):=by
 constructor
 ·rintro ⟨c,hc,pre⟩
  refine ⟨cq M c,y0 sub hc,fun s=>(se ..).mpr ?_⟩
  rw [oR,pre]
  exact (k6 (wanted s)).2.1
 ·rintro ⟨C,legal,cr⟩
  refine ⟨hE C,zS sub legal,?_⟩
  intro s
  have unique:=zg _ _ _ (qQ sub legal s) ((se ..).mp (cr s))
  obtain ⟨⟨i,j⟩,mem⟩:=s
  simpa [hE,ap,mem,l7] using unique.1
end
end ae
namespace ae
open Finset OMA.S_mo_267038
noncomputable section
def eW {α:Type} {N} (f:α≃ Fin N) (R:α→α→ Prop):az N:=by
 classical exact univ.filter (fun e=>R (f.symm e.1) (f.symm e.2))
@[simp] lemma rk {α:Type} {N} (f:α≃ Fin N) (R:α→α→ Prop) (u v:Fin N):
  (u,v)∈eW f R↔R (f.symm u) (f.symm v):=by classical simp [eW]
lemma mJ {α β:Type} (f:α≃β) (ok:β→ Prop) (c:β→ Fin 3):
  fY ok c↔fY (fun i=>ok (f i)) (fun i=>c (f i)):=
 oP f f.injective _ _ (fun y=>⟨fun h=>⟨f.symm y,by simpa using h,by simp⟩,
  fun ⟨x,h,eq⟩=>eq ▸ h⟩) _
lemma rj {α:Type} {N} (f:α≃ Fin N) (R:α→α→ Prop) (c:aF N→ Fin 3):
  dF (eW f R) c↔iy R (fun i j=>c (f i,f j)):=by
 rw [nz]
 constructor
 ·rintro ⟨left,right⟩
  constructor
  ·intro i
   simpa using (mJ f _ _).mp (left (f i))
  ·intro j
   simpa using (mJ f _ _).mp (right (f j))
 ·rintro ⟨left,right⟩
  constructor
  ·intro i
   apply (mJ f _ _).mpr
   simpa using left (f.symm i)
  ·intro j
   apply (mJ f _ _).mpr
   simpa using right (f.symm j)
def na {n} (G:az n) (right:Z4) (v:Fin n):=if right then bI G v else cV G v
def jX {n} (right:Z4) (v w:Fin n):aF n:=if right then (w,v) else (v,w)
lemma ln {n} (G:az n) (right:Z4) (v:Fin n):
  (na G right v).card=((univ:Z0 (Fin n)).filter (fun w=>jX right v w∈G)).card:=by
 classical
 symm
 apply card_bij (fun w _=>jX right v w)
 ·intro w hw
  cases right<;>exact mem_filter.mpr ⟨(mem_filter.mp hw).2,rfl⟩
 ·intro u _ w _ eq
  cases right
  ·exact congrArg Prod.snd eq
  ·exact congrArg Prod.fst eq
 ·rintro ⟨i,j⟩ h
  cases right with
  | false=>
   obtain ⟨mem,eq⟩:=mem_filter.mp h
   change i=v at eq
   subst i
   exact ⟨j,mem_filter.mpr ⟨mem_univ _,mem⟩,rfl⟩
  | true=>
   obtain ⟨mem,eq⟩:=mem_filter.mp h
   change j=v at eq
   subst j
   exact ⟨i,mem_filter.mpr ⟨mem_univ _,mem⟩,rfl⟩
instance slotFintype {n} {M:az n} (v:aQ M):Z1 (dM v):=
 match v with
 | .inl _=>inferInstanceAs (Z1 (Fin n))
 | .inr _=>inferInstanceAs (Z1 (Fin 3))
lemma rg {n N} (G M:az n) (sub:M⊆G) (hg:cubic G) (f:aQ M≃ Fin N)
  (right:Z4) (v:aQ M):(na (eW f (cU G M)) right (f v)).card=3:=by
 classical
 rw [ln]
 let S:=(univ:Z0 (Fin N)).filter (fun w=>jX right (f v) w∈eW f (cU G M))
 let T:=(univ:Z0 (dM v)).filter (gl G right v)
 have edge (w:Fin N):w∈S↔∃ k,gl G right v k∧f (ap M right v k)=w:=by
  have h:=o2 G M sub right v (f.symm w)
  cases right<;>simpa [S,jX,←f.eq_symm_apply] using h
 have sizes:T.card=S.card:=by
  apply card_bij (fun k _=>f (ap M right v k))
  ·intro k hk
   exact (edge _).mpr ⟨k,(mem_filter.mp hk).2,rfl⟩
  ·exact fun i _ j _ eq=>o1 M right v (f.injective eq)
  ·intro w hw
   obtain ⟨k,hk,eq⟩:=(edge w).mp hw
   exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,eq⟩
 change S.card=3
 rw [←sizes]
 cases v with
 | inl i=>
  cases right
  ·calc
    T.card=((univ:Z0 (Fin n)).filter (fun w=>jX false i w∈G)).card:=by
     congr 1
     ext w
     exact ⟨fun h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
      fun h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
    _=_:=(ln G false i).symm.trans (hg.1 i)
  ·calc
    T.card=((univ:Z0 (Fin n)).filter (fun w=>jX true i w∈G)).card:=by
     congr 1
     ext w
     exact ⟨fun h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
      fun h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
    _=_:=(ln G true i).symm.trans (hg.2 i)
 | inr p=>
  calc
   T.card=(univ:Z0 (Fin 3)).card:=by
    congr 1
    ext w
    exact ⟨fun _=>mem_univ _,fun _=>mem_filter.mpr ⟨mem_univ _,trivial⟩⟩
   _=_:=Fintype.card_fin 3
lemma q9 {n N} (G M:az n) (sub:M⊆G) (hg:cubic G) (f:aQ M≃ Fin N):
  cubic (eW f (cU G M)):=by
 constructor
 ·intro v;simpa [na] using rg G M sub hg f false (f.symm v)
 ·intro v;simpa [na] using rg G M sub hg f true (f.symm v)
def fW {n N} {M:az n} (f:aQ M≃ Fin N) (s:M) (k:Fin 3):bH N:=
 ⟨f (.inr (s,(cB k).left)),f (.inr (s,(cB k).right)),f (.inr (s,(cB k).leftEnd)),f (.inr (s,(cB k).rightEnd))⟩
lemma oG {n N} {M:az n} (f:aQ M≃ Fin N) (s:M) (k i:Fin 3):
  ba (fW f s k) i=(f (.inr (s,(ba (cB k) i).1)),f (.inr (s,(ba (cB k) i).2))):=by fin_cases i<;>rfl
lemma ya {n N} (G M:az n) (f:aQ M≃ Fin N) (s:M) (k:Fin 3):
  bW (eW f (cU G M)) (fW f s k):=by
 obtain ⟨left,right,edges⟩:=(k6 k).1
 refine ⟨fun e=>left (by simpa [fW] using f.injective e),
  fun e=>right (by simpa [fW] using f.injective e),?_⟩
 intro i
 have off:=(mem_erase.mp (edges i)).1
 rw [oG,rk]
 simp only [Equiv.symm_apply_apply,cU,true_and]
 exact fun h=>off (Prod.ext h.1 h.2)
def mZ {n N} {M:az n} (f:aQ M≃ Fin N) (wanted:M→ Fin 3):=
 (univ:Z0 M).toList.map (fun s=>fW f s (wanted s))
lemma w6 {n N m} (G M:az n) (sub:M⊆G) (hg:cubic G) (wanted:M→ Fin 3)
  (f:aQ M≃ Fin N) (d:dq N m):
  (∃ c,dF G c∧∀ s:M,c s.val=wanted s)↔
   Extends (dj d (eW f (cU G M))) ((mZ f wanted).map (cL d)):=by
 rw [w5 G M sub wanted,oQ d _ _ (q9 G M sub hg f)]
 constructor
 ·rintro ⟨C,hc,cr⟩
  let c (e:aF N):=C (f.symm e.1) (f.symm e.2)
  refine ⟨c,(rj f _ c).mpr (by simpa [c] using hc),?_⟩
  intro t ht
  obtain ⟨s,_,rfl⟩:=List.mem_map.mp ht
  refine ⟨ya ..,?_⟩
  intro i
  simpa [c,oG] using cr s i
 ·rintro ⟨c,hc,cr⟩
  refine ⟨_,(rj f _ c).mp hc,?_⟩
  intro s i
  have mem:fW f s (wanted s)∈mZ f wanted:=List.mem_map.mpr ⟨s,by simp,rfl⟩
  simpa only [oG] using (cr _ mem).2 i
end
end ae
namespace ae
open Finset OMA.S_mo_267038
noncomputable section
lemma v8 {n} (G:az n) (hg:cubic G) (l r:Fin n→ℤ):
  3 ∣ ∑ e∈G,(l e.1-r e.2):=by
 have lhs:=sum_fiberwise_of_maps_to' (s:=G) (t:=(univ:Z0 (Fin n))) (g:=Prod.fst) (fun _ _=>mem_univ _) l
 have rhs:=sum_fiberwise_of_maps_to' (s:=G) (t:=(univ:Z0 (Fin n))) (g:=Prod.snd) (fun _ _=>mem_univ _) r
 change (∑ v:Fin n,∑ _e∈cV G v,l v)=_ at lhs
 change (∑ v:Fin n,∑ _e∈bI G v,r v)=_ at rhs
 rw [sum_sub_distrib,←lhs,←rhs]
 simp only [sum_const,hg.1,hg.2,nsmul_eq_mul,Nat.cast_ofNat,←mul_sum,←mul_sub]
 exact dvd_mul_right _ _
lemma yC {n m} (d:dq n m) (G:az n) (hg:cubic G):
  ∀ e∈(dj d G).edgeSet,¬(dj d G).IsBridge e:=by
 classical
 intro e he bridge
 obtain ⟨⟨i,j⟩,ij,rfl⟩:=qL d e he
 let deleted:=(dj d G).deleteEdges {aU d (i,j)}
 let dl (v:Fin m):ℤ:=if deleted.Reachable (d.L i) v then 1 else 0
 have left:dl (d.L i)=1:=if_pos (SimpleGraph.Reachable.refl _)
 have right:dl (d.R j)=0:=if_neg bridge
 have equal (e:aF n) (edge:e∈G) (ne:e≠(i,j)):dl (d.L e.1)=dl (d.R e.2):=by
  have ok:deleted.Adj (d.L e.1) (d.R e.2):=SimpleGraph.deleteEdges_adj.mpr
   ⟨(j4 d _ _).mpr ⟨_,edge,rfl⟩,fun eq=>ne (pI d (Set.mem_singleton_iff.mp eq))⟩
  have iff:deleted.Reachable (d.L i) (d.L e.1)↔deleted.Reachable (d.L i) (d.R e.2):=
   ⟨fun h=>h.trans ok.reachable,fun h=>h.trans ok.symm.reachable⟩
  simp only [dl,iff]
 have div:=v8 G hg (fun u=>dl (d.L u)) (fun v=>dl (d.R v))
 rw [sum_eq_single (i,j) (fun e edge ne=>sub_eq_zero.mpr (equal e edge ne)) (fun off=>(off ij).elim)] at div
 change 3 ∣ dl (d.L i)-dl (d.R j) at div
 rw [left,right] at div
 norm_num at div
def fE (n:ℕ):dq n (n+n) where
 L:=Fin.castAdd n
 R:=Fin.natAdd n
 li:=by intro i j h;have v:=congrArg Fin.val h;exact Fin.ext v
 ri:=by intro i j h;have v:=congrArg Fin.val h;apply Fin.ext;simpa using v
 apart:=by intro i j h;have v:=congrArg Fin.val h;change i.val=n+j.val at v;omega
lemma xL (n:ℕ) (v:Fin (n+n)):
  (∃ i,(fE n).L i=v)∨(∃ j,(fE n).R j=v):=
 Fin.addCases (fun i=>Or.inl ⟨i,rfl⟩) (fun j=>Or.inr ⟨j,rfl⟩) v
lemma w7 {n m} (d:dq n m) (G:az n) (hg:cubic G)
  (cover:∀v,(∃ i,d.L i=v)∨(∃ j,d.R j=v)):
  ∀ v,((dj d G).neighborSet v).ncard=3:=by
 classical
 intro v
 rcases cover v with ⟨i,rfl⟩ | ⟨j,rfl⟩
 ·let S:=(univ:Z0 (Fin n)).filter (fun j=>(i,j)∈G)
  have eq:(dj d G).neighborSet (d.L i)=d.R '' (S:Set (Fin n)):=by
   ext v
   simpa [S,eq_comm] using (j4 d (G:=G) i v)
  rw [eq,Set.ncard_image_of_injective _ d.ri,Set.ncard_coe_finset]
  exact (ln G false i).symm.trans (hg.1 i)
 ·let S:=(univ:Z0 (Fin n)).filter (fun i=>(i,j)∈G)
  have eq:(dj d G).neighborSet (d.R j)=d.L '' (S:Set (Fin n)):=by
   ext v
   simpa [S,eq_comm] using (kQ d (G:=G) j v)
  rw [eq,Set.ncard_image_of_injective _ d.li,Set.ncard_coe_finset]
  exact (ln G true j).symm.trans (hg.2 j)
end
end ae
namespace ae
open Finset OMA.S_mo_267038
noncomputable section
lemma yT {n N} (G M:az n) (sub:M⊆G) (hg:cubic G)
  (wanted:M→ Fin 3) (f:aQ M≃ Fin N) (ms:Z9 M) (allMarks:∀ s,s∈ms):
  let E:=eW f (cU G M)
  let ts:=ms.map (fun s=>fW f s (wanted s))
  Recognition (encode (dj (fE N) E) (ts.map (cL (fE N))))↔
   ∃ c,dF G c∧∀ s:M,c s.val=wanted s:=by
 dsimp only
 have reg:=q9 G M sub hg f
 rw [zV,and_iff_right (w7 _ _ reg (xL N)),
  and_iff_right (yC _ _ reg),w6 G M sub hg wanted f (fE N),
  oQ _ _ _ reg,oQ _ _ _ reg]
 apply exists_congr fun c=>and_congr_right fun _=>?_
 apply forall_congr' fun t=>?_
 have eq:t∈ms.map (fun s=>fW f s (wanted s))↔t∈mZ f wanted:=by
  simp [mZ,allMarks]
 simp only [eq]
end
end ae
namespace ae
open Finset OMA.S_mo_267038
def mx {n} (xs:Z9 (aF n)) (nd:xs.Nodup):(↥xs.toFinset)≃ Fin xs.length where
 toFun s:=⟨xs.idxOf s.val,List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp s.prop)⟩
 invFun i:=⟨xs.get i,List.mem_toFinset.mpr (List.get_mem _ _)⟩
 left_inv _:=Subtype.ext (List.idxOf_get _)
 right_inv i:=Fin.ext (List.get_idxOf nd i)
def nN {n} (xs:Z9 (aF n)) (nd:xs.Nodup):
  aQ xs.toFinset≃ Fin (n+xs.length*3):=
 (Equiv.sumCongr (Equiv.refl _) (((mx xs nd).prodCongr (Equiv.refl (Fin 3))).trans finProdFinEquiv)).trans finSumFinEquiv
def kX {n} (xs:Z9 (aF n)) (nd:xs.Nodup):Z9 (↥xs.toFinset):=
 (List.finRange xs.length).map (mx xs nd).symm
lemma tU {n} (xs:Z9 (aF n)) (nd:xs.Nodup) (s:↥xs.toFinset):s∈kX xs nd:=by
 exact List.mem_map.mpr ⟨mx xs nd s,by simp,Equiv.symm_apply_apply _ _⟩
instance {n} (G M:az n):DecidableRel (cU G M):=by
 intro u v
 cases u<;>cases v<;>simp only [cU]<;>infer_instance
def kL {N} (edge:Fin N→ Fin N→ Z4) (u v:Fin (N+N)):Z4:=
 match finSumFinEquiv.symm u,finSumFinEquiv.symm v with
 | .inl i,.inr j | .inr j,.inl i=>edge i j
 | _,_=>false
lemma v3 {N} (E:az N) (edge:Fin N→ Fin N→ Z4)
  (he:∀ i j,edge i j=true↔(i,j)∈E) (u v:Fin (N+N)):
  kL edge u v=true↔(dj (fE N) E).Adj u v:=by
 obtain ⟨i,rfl⟩:=finSumFinEquiv.surjective u
 obtain ⟨j,rfl⟩:=finSumFinEquiv.surjective v
 have le (i:Fin N):(fE N).L i=finSumFinEquiv (Sum.inl i):=rfl
 have ri (i:Fin N):(fE N).R i=finSumFinEquiv (Sum.inr i):=rfl
 cases i<;>cases j<;>simp only [kL,Equiv.symm_apply_apply,dj,le,ri,Equiv.apply_eq_iff_eq]
 all_goals simp [he]
def kJ {n} (G:az n) (xs:Z9 (aF n)) (nd:xs.Nodup) (cq:aF n→ Fin 3):Z9 Z4:=
 let N:=n+xs.length*3
 let f:=nN xs nd
 let edge:=fun i j=>decide (cU G xs.toFinset (f.symm i) (f.symm j))
 let iu:=(kX xs nd).map (fun s=>cL (fE N) (fW f s (cq s.val)))
 List.replicate (N+N) true++false::((List.finRange (N+N)).flatMap (fun u=>
  (List.finRange (N+N)).map (fun v=>kL edge u v))++iu.flatMap gn)
lemma vj {n} (G:az n) (xs:Z9 (aF n)) (nd:xs.Nodup) (cq:aF n→ Fin 3):
  let f:=nN xs nd
  let N:=n+xs.length*3
  let E:=eW f (cU G xs.toFinset)
  let ts:=(kX xs nd).map (fun s=>fW f s (cq s.val))
  kJ G xs nd cq=encode (dj (fE N) E) (ts.map (cL (fE N))):=by
 classical
 dsimp only
 rw [gE]
 unfold kJ ft
 dsimp only
 rw [List.map_map]
 congr 3
 congr 1
 funext u
 apply List.map_congr_left
 intro v _
 apply Bool.eq_iff_iff.mpr
 rw [decide_eq_true_eq]
 exact v3 _ _ (fun i j=>by simp [rk]) u v
lemma vb {n} (G:az n) (xs:Z9 (aF n)) (nd:xs.Nodup) (cq:aF n→ Fin 3)
  (sub:xs.toFinset⊆G) (hg:cubic G):Recognition (kJ G xs nd cq)↔
  ∃ c,dF G c∧∀ s:↥xs.toFinset,c s.val=cq s.val:=by
 rw [vj]
 exact yT G xs.toFinset sub hg _ _ _ (tU xs nd)
end ae
namespace ae
open Finset OMA.S_mo_267038
abbrev b0:=Z5 (Z5 (Fin 3))
def fL:b0→ Z9 Z4
 | none=>[false,false,false]
 | some none=>[true,false,false]
 | some (some c)=>[true,c≠0,c≠1]
lemma Bd (s:b0):(fL s).length=3:=by rcases s with _ | (_ | c)<;>rfl
def gw (n:ℕ):Z9 (aF n):=(List.finRange (n*n)).map finProdFinEquiv.symm
lemma y4 {n} (e:aF n):e∈gw n:=
 List.mem_map.mpr ⟨finProdFinEquiv e,by simp,Equiv.symm_apply_apply _ _⟩
def pu {n} (aM:aF n→ b0):Z9 Z4:=
 List.replicate n true++false::((gw n).flatMap fun e=>fL (aM e))
def eN {n} (aM:aF n→ b0):az n:=
 univ.filter (fun e=>(aM e).isSome)
def fF {n} (aM:aF n→ b0):Z9 (aF n):=
 (gw n).filter (fun e=>(aM e).join.isSome)
lemma mC {n} (t:aF n→ b0):(fF t).Nodup:=
 ((List.nodup_finRange _).map (Equiv.injective _)).filter _
lemma mn {n} (t:aF n→ b0) (e:aF n):
  e∈(fF t).toFinset↔(t e).join.isSome:=by simp [fF,y4]
lemma ye {n} (t:aF n→ b0):(fF t).toFinset⊆eN t:=by
 intro e h
 have:=(mn t e).mp h
 simp only [eN,mem_filter,mem_univ,true_and]
 cases q:t e<;>simp_all
def gI {n} (t:aF n→ b0) (e:aF n):=(t e).join.getD 0
def nI {n} (aM:aF n→ b0):=
 ∃ c,dF (eN aM) c∧∀ e k,aM e=some (some k)→ c e=k
lemma yc {n} (t:aF n→ b0):
  (∃ c,dF (eN t) c∧∀ s:↥(fF t).toFinset,c s.val=gI t s.val)↔nI t:=by
 apply exists_congr fun c=>and_congr_right fun _=>?_
 constructor
 ·intro h e k hk
  have m:e∈(fF t).toFinset:=(mn t e).mpr (by simp [hk])
  simpa [gI,hk] using h ⟨e,m⟩
 ·intro h ⟨e,hm⟩
  have:=(mn t e).mp hm
  rcases eq:t e with _ | (_ | k)<;>simp_all [gI]
def i8 {n} (t:aF n→ b0):=
 kJ (eN t) (fF t) (mC t) (gI t)
lemma Bf {n} (t:aF n→ b0) (h:cubic (eN t)):
  Recognition (i8 t)↔nI t:=
 (vb _ _ _ _ (ye t) h).trans (yc t)
end ae
namespace ae
open Finset SimpleGraph OMA.S_mo_267038
noncomputable section
def kl {n} (G:az n) (c:aF n→ Fin 3):=
 ∀ e∈G,∀ f∈G,e≠f→ e.1=f.1∨e.2=f.2→ c e≠c f
lemma rn {α:Type} [Z7 α] (s:Z0 α) (c:α→ Fin 3) (size:s.card=3)
  (inj:∀ e∈s,∀ f∈s,c e=c f→ e=f) (k:Fin 3):∃! e,e∈s∧c e=k:=by
 let color:s→ Fin 3:=fun e=>c e.val
 have h:Function.Injective color:=fun a b eq=>Subtype.ext (inj _ a.prop _ b.prop eq)
 have bij:=(Fintype.bijective_iff_injective_and_card color).mpr ⟨h,by simpa using size⟩
 obtain ⟨a,ha⟩:=bij.surjective k
 exact ⟨a.val,⟨a.prop,ha⟩,fun b hb=>inj b hb.1 a.val a.prop (hb.2.trans ha.symm)⟩
lemma ss {n} (G:az n) (c:aF n→ Fin 3) (hg:cubic G):kl G c↔dF G c:=by
 constructor
 ·intro h
  have inject (f:aF n→ Fin n) (cg:f=Prod.fst∨f=Prod.snd) (i:Fin n):
    ∀ e∈G.filter (fun e=>f e=i),∀ z∈G.filter (fun e=>f e=i),c e=c z→ e=z:=by
   intro e he z hz eq
   obtain ⟨he,le⟩:=mem_filter.mp he
   obtain ⟨hz,lz⟩:=mem_filter.mp hz
   by_contra ne
   exact h e he z hz ne (by rcases cg with rfl | rfl;exact Or.inl (le.trans lz.symm);exact Or.inr (le.trans lz.symm)) eq
  exact ⟨fun i=>rn _ c (hg.1 i) (inject _ (Or.inl rfl) i),
   fun j=>rn _ c (hg.2 j) (inject _ (Or.inr rfl) j)⟩
 ·intro h e he z hz ne share eq
  rcases share with left | right
  ·exact ne ((h.1 e.1 (c e)).unique ⟨mem_filter.mpr ⟨he,rfl⟩,rfl⟩ ⟨mem_filter.mpr ⟨hz,left.symm⟩,eq.symm⟩)
  ·exact ne ((h.2 e.2 (c e)).unique ⟨mem_filter.mpr ⟨he,rfl⟩,rfl⟩ ⟨mem_filter.mpr ⟨hz,right.symm⟩,eq.symm⟩)
end
end ae
namespace ae
open SimpleGraph Finset OMA.S_mo_267038
noncomputable section
end
end ae

/- 将子三次的矩形表补成三正则方表，同时保留可行性。 -/
namespace ae.a0
open Finset
abbrev bg:=Z5 (Z5 (Fin 3))
abbrev aB (A B:Type):=A→ B→ bg
def ck {I:Type} [Z1 I] (r:I→ bg):Z0 I:=univ.filter fun i=>(r i).isSome
def aE {I:Type} [Z1 I] (r:I→ bg):=(ck r).card
def cN {I:Type} (r:I→ bg) (c:I→ Fin 3):Prop:=
 (∀ i j,(r i).isSome→(r j).isSome→ c i=c j→ i=j)∧
  ∀ i k,r i=some (some k)→ c i=k
def dc {A B:Type} (t:aB A B):Prop:=
 ∃ c:A→ B→ Fin 3,(∀ a,cN (t a) (c a))∧∀ b,cN (fun a=>t a b) (fun a=>c a b)
section
variable {I J:Type} [Z1 I] [Z1 J] [Z7 I] [Z7 J]
def dm {X:Type} [Z7 X] (an:X) (d:ℕ) (p:X):bg:=
 if p=an∧d<3 then some none else none
def dd (t:aB I J):aB (I⊕ J) (J⊕ I)
 | .inl a,.inl b=>t a b
 | .inr b,.inr a=>t a b
 | .inl a,.inr a'=>dm a (aE (t a)) a'
 | .inr b,.inl b'=>dm b (aE fun a=>t a b) b'
lemma mA {X:Type} [Z7 X] (a b:X) (d:ℕ):
  (dm a d b).isSome=true↔b=a∧d<3:=by
 by_cases h:b=a∧d<3<;>simp [dm,h]
lemma mB {X:Type} [Z7 X] (a b:X) (d:X→ℕ):
  dm a (d a) b=dm b (d b) a:=by
 by_cases h:a=b
 ·subst b;rfl
 ·simp [dm,h,Ne.symm h]
omit [Z7 I] [Z7 J] in
lemma k0 (r:I→ bg) (s:J→ bg):aE (Sum.elim r s)=aE r+aE s:=by
 have e:ck (Sum.elim r s)=(ck r).disjSum (ck s):=by
  ext x;cases x<;>simp [ck]
 rw [aE,e,card_disjSum];rfl
lemma mz {X:Type} [Z1 X] [Z7 X] (a:X) (d:ℕ):
  aE (dm a d)=if d<3 then 1 else 0:=by
 have e:ck (dm a d)=if d<3 then {a} else ∅:=by
  ext b
  by_cases h:d<3<;>simp [ck,mA,h]
 rw [aE,e];split<;>simp
def fU (d:ℕ):=if d<3 then d+1 else d
lemma mh (d:ℕ):d+(if d<3 then 1 else 0)=fU d:=by
 by_cases h:d<3<;>simp [fU,h]
lemma Aj (t:aB I J) (v:I⊕ J):
  aE (dd t v)=fU (Sum.elim (fun a=>aE (t a)) (fun b=>aE (fun a=>t a b)) v):=by
 cases v with
 | inl a=>
  have e:dd t (.inl a)=Sum.elim (t a) (dm a (aE (t a))):=by funext b;cases b<;>rfl
  rw [e,k0,mz]
  exact mh _
 | inr b=>
  have e:dd t (.inr b)=Sum.elim (dm b (aE fun a=>t a b)) (fun a=>t a b):=by funext a;cases a<;>rfl
  rw [e,k0,mz]
  exact (Nat.add_comm _ _).trans (mh _)
lemma uU (t:aB I J) (v:J⊕ I):
  aE (fun x=>dd t x v)=fU (Sum.elim (fun b=>aE (fun a=>t a b)) (fun a=>aE (t a)) v):=by
 cases v with
 | inl b=>
  have e:(fun x=>dd t x (.inl b))=Sum.elim (fun a=>t a b) (dm b (aE fun a=>t a b)):=by
   funext x;cases x with
   | inl=>rfl
   | inr j=>exact mB j b (fun z=>aE fun a=>t a z)
  rw [e,k0,mz]
  exact mh _
 | inr a=>
  have e:(fun x=>dd t x (.inr a))=Sum.elim (dm a (aE (t a))) (t a):=by
   funext x;cases x with
   | inl j=>exact mB j a (fun z=>aE (t z))
   | inr=>rfl
  rw [e,k0,mz]
  exact (Nat.add_comm _ _).trans (mh _)
end
section
variable {I J:Type}
lemma oK (r:I→ bg) (s:J→ bg) (f:I→ Fin 3) (g:J→ Fin 3)
  (hr:cN r f) (hs:cN s g) (disjoint:∀ i j,(r i).isSome→(s j).isSome→ f i≠g j):
  cN (Sum.elim r s) (Sum.elim f g):=by
 constructor
 ·rintro (i | j) (k | l) hi hk e
  ·exact congrArg Sum.inl (hr.1 i k hi hk e)
  ·exact (disjoint i l hi hk e).elim
  ·exact (disjoint k j hk hi e.symm).elim
  ·exact congrArg Sum.inr (hs.1 j l hi hk e)
 ·rintro (i | j) k h
  ·exact hr.2 i k h
  ·exact hs.2 j k h
lemma rD [Z7 J] (a:J) (d:ℕ) (g:J→ Fin 3):cN (dm a d) g:=by
 constructor
 ·intro j l hj hl _
  exact ((mA a j d).mp hj).1.trans ((mA a l d).mp hl).1.symm
 ·intro i k h
  by_cases e:i=a∧d<3<;>simp [dm,e] at h
variable [Z1 I]
def hM (r:I→ bg) (c:I→ Fin 3):Fin 3:=
 Classical.epsilon fun k=>∀ i,(r i).isSome→ c i≠k
lemma AY (r:I→ bg) (c:I→ Fin 3) (d:aE r<3):
  ∀ i,(r i).isSome→ c i≠hM r c:=by
 classical
 unfold hM
 apply Classical.epsilon_spec (p:=fun k:Fin 3=>∀ i,(r i).isSome→ c i≠k)
 by_contra! h
 have sub:univ ⊆ (ck r).image c:=by
  intro k _
  obtain ⟨i,hi,eq⟩:=h k
  exact mem_image.mpr ⟨i,by simpa [ck] using hi,eq⟩
 have bound:=(card_le_card sub).trans card_image_le
 change (ck r).card<3 at d
 exact (Nat.not_le_of_gt d) (by simpa using bound)
lemma qT [Z7 J] (r:I→ bg) (c:I→ Fin 3) (a:J) (g:J→ Fin 3)
  (c4:g a=hM r c):∀ i j,(r i).isSome→(dm a (aE r) j).isSome→ c i≠g j:=by
 intro i j hi hj
 obtain ⟨rfl,h⟩:=(mA a j _).mp hj
 rw [c4]
 exact AY r c h i hi
end
end ae.a0
namespace ae.a0
open Finset
def flip {A B C:Type} (t:A→ B→ C) (b:B) (a:A):=t a b
section
variable {I J:Type} [Z1 I] [Z1 J] [Z7 I] [Z7 J]
def dQ {X:Type} [Z7 X] (f:X→ Fin 3) (a b:X):=if a=b then f a else 0
lemma qH {X:Type} [Z7 X] (f:X→ Fin 3) (a b:X):
  dQ f a b=dQ f b a:=by
 by_cases h:a=b
 ·subst b;rfl
 ·simp [dQ,h,Ne.symm h]
def jf (t:aB I J) (c:I→ J→ Fin 3):I⊕ J→ J⊕ I→ Fin 3
 | .inl a,.inl b=>c a b
 | .inr b,.inr a=>c a b
 | .inl a,.inr j=>dQ (fun z=>hM (t z) (c z)) a j
 | .inr b,.inl j=>dQ (fun z=>hM (flip t z) (flip c z)) b j
lemma wR (t:aB I J):flip (dd t)=dd (flip t):=by
 funext x y
 rcases x with b | a<;>rcases y with i | j
 ·rfl
 ·exact mB j b (fun z=>aE (flip t z))
 ·exact mB i a (fun z=>aE (t z))
 ·rfl
omit [Z1 I] [Z1 J] in
lemma wT (t:aB I J) (c:I→ J→ Fin 3):
  flip (jf t c)=jf (flip t) (flip c):=by
 funext x y
 rcases x with b | a<;>rcases y with i | j
 ·rfl
 ·exact qH (fun z=>hM (flip t z) (flip c z)) j b
 ·exact qH (fun z=>hM (t z) (c z)) i a
 ·rfl
lemma ry (t:aB I J) (c:I→ J→ Fin 3)
  (bA:∀ a,cN (t a) (c a)) (cols:∀ b,cN (flip t b) (flip c b)) (z:I⊕ J):
  cN (dd t z) (jf t c z):=by
 cases z with
 | inl a=>
  let g:=dQ (fun z=>hM (t z) (c z)) a
  have eq:dd t (.inl a)=Sum.elim (t a) (dm a (aE (t a))):=by funext j;cases j<;>rfl
  have e:jf t c (.inl a)=Sum.elim (c a) g:=by funext j;cases j<;>rfl
  rw [eq,e]
  exact oK _ _ _ _ (bA a) (rD _ _ _)
   (qT _ _ a g (by simp [g,dQ]))
 | inr b=>
  let g:=dQ (fun z=>hM (flip t z) (flip c z)) b
  have eq:dd t (.inr b)=Sum.elim (dm b (aE (flip t b))) (flip t b):=by funext j;cases j<;>rfl
  have e:jf t c (.inr b)=Sum.elim g (flip c b):=by funext j;cases j<;>rfl
  rw [eq,e]
  exact oK _ _ _ _ (rD _ _ _) (cols b)
   (fun j i hj hi=>(qT (flip t b) (flip c b) b g (by simp [g,dQ]) i j hi hj).symm)
lemma w9 (t:aB I J):dc (dd t)↔dc t:=by
 constructor
 ·rintro ⟨c,bA,cols⟩
  have restrict {A B:Type} (p:A⊕ B→ bg) (f:A⊕ B→ Fin 3) (h:cN p f):
    cN (fun i:A=>p (.inl i)) (fun i:A=>f (.inl i)):=
   ⟨fun i j hi hj e=>Sum.inl.inj (h.1 _ _ hi hj e),fun i k hk=>h.2 _ k hk⟩
  exact ⟨fun a b=>c (.inl a) (.inl b),
   fun a=>restrict _ _ (bA (.inl a)),fun b=>restrict _ _ (cols (.inl b))⟩
 ·rintro ⟨c,bA,cols⟩
  refine ⟨jf t c,ry t c bA cols,?_⟩
  intro v
  change cN (flip (dd t) v) (flip (jf t c) v)
  rw [wR,wT]
  exact ry (flip t) (flip c) cols bA v
end
def cI {A B:Type} [Z1 A] [Z1 B] (t:aB A B) (n:ℕ):Prop:=
 (∀ a,n≤ aE (t a)∧aE (t a)≤3)∧∀ b,n≤ aE (flip t b)∧aE (flip t b)≤3
lemma mi (n d:ℕ) (h:n≤ d∧d≤3):min 3 (n+1)≤ fU d∧fU d≤3:=by
 unfold fU
 split<;>omega
lemma xa {A B:Type} [Z1 A] [Z1 B] [Z7 A] [Z7 B]
  (t:aB A B) (n:ℕ) (h:cI t n):cI (dd t) (min 3 (n+1)):=by
 constructor
 ·intro v
  rw [Aj]
  cases v with
  | inl a=>exact mi _ _ (h.1 a)
  | inr b=>exact mi _ _ (h.2 b)
 ·intro v
  change _≤ aE (fun x=>dd t x v)∧aE (fun x=>dd t x v)≤_
  rw [uU]
  cases v with
  | inl b=>exact mi _ _ (h.2 b)
  | inr a=>exact mi _ _ (h.1 a)
abbrev jQ {A B:Type} [Z1 A] [Z1 B] [Z7 A] [Z7 B] (t:aB A B):=
 dd (dd (dd t))
end ae.a0
namespace ae.a0
open Finset
def f3 {I J A B:Type} (e:A≃ I) (f:B≃ J) (t:aB I J):aB A B:=
 fun a b=>t (e a) (f b)
lemma qE {I A:Type} [Z1 I] [Z1 A] (e:A≃ I) (r:I→ bg):
  aE (fun a=>r (e a))=aE r:=by
 classical
 have s:(ck (fun a=>r (e a))).map e.toEmbedding=ck r:=by
  ext i;simp [ck]
 rw [aE,aE,←s,card_map]
lemma qV {I A:Type} (e:A≃ I) (r:I→ bg) (c:I→ Fin 3) (h:cN r c):
  cN (fun a=>r (e a)) (fun a=>c (e a)):=
 ⟨fun _ _ ha hb eq=>e.injective (h.1 _ _ ha hb eq),fun a=>h.2 (e a)⟩
lemma qS {I J A B:Type} (e:A≃ I) (f:B≃ J) (t:aB I J) (h:dc t):
  dc (f3 e f t):=by
 obtain ⟨c,r,s⟩:=h
 exact ⟨fun a b=>c (e a) (f b),fun a=>qV f _ _ (r (e a)),fun b=>qV e _ _ (s (f b))⟩
lemma o5 {I J A B:Type} (e:A≃ I) (f:B≃ J) (t:aB I J):
  dc (f3 e f t)↔dc t:=by
 refine ⟨fun h=>?_,qS e f t⟩
 have q:=qS e.symm f.symm _ h
 have eq:f3 e.symm f.symm (f3 e f t)=t:=by funext i j;simp [f3]
 rwa [eq] at q
lemma o6 {I J A B:Type} [Z1 I] [Z1 J] [Z1 A] [Z1 B]
  (e:A≃ I) (f:B≃ J) (t:aB I J) (k:ℕ) (h:cI t k):cI (f3 e f t) k:=by
 constructor
 ·intro a
  change k≤ aE (fun b=>t (e a) (f b))∧aE (fun b=>t (e a) (f b))≤3
  rw [qE f (t (e a))]
  exact h.1 (e a)
 ·intro b
  change k≤ aE (fun a=>t (e a) (f b))∧aE (fun a=>t (e a) (f b))≤3
  rw [qE e (fun i=>t i (f b))]
  exact h.2 (f b)
def hO {m n:ℕ} (t:aB (Fin m) (Fin n)):aB (Fin (m+n)) (Fin (m+n)):=
 f3 finSumFinEquiv.symm ((finCongr (Nat.add_comm m n)).trans finSumFinEquiv.symm) (dd t)
lemma pz {m n} (t:aB (Fin m) (Fin n)):dc (hO t)↔dc t:=
 (o5 _ _ _).trans (w9 t)
lemma pA {m n} (t:aB (Fin m) (Fin n)) (k:ℕ) (h:cI t k):
  cI (hO t) (min 3 (k+1)):=o6 _ _ _ _ (xa t k h)
def cK {m n} (t:aB (Fin m) (Fin n)):=hO (hO (hO t))
lemma yM {m n} (t:aB (Fin m) (Fin n)) (h:cI t 0):
  cI (cK t) 3:=pA _ 2 (pA _ 1 (pA _ 0 h))
lemma yN {m n} (t:aB (Fin m) (Fin n)):dc (cK t)↔dc t:=
 (pz _).trans ((pz _).trans (pz _))
end ae.a0
namespace ae.a0
open Finset OMA.S_mo_267038
def gX {n} (t:aB (Fin n) (Fin n)):aF n→ b0:=fun e=>t e.1 e.2
lemma fR {n} (t:aB (Fin n) (Fin n)) (i j:Fin n):
  (i,j)∈eN (gX t)↔(t i j).isSome:=by
 constructor
 ·exact fun h=>(Finset.mem_filter.mp h).2
 ·exact fun h=>Finset.mem_filter.mpr ⟨mem_univ _,h⟩
lemma Am {n} (t:aB (Fin n) (Fin n)) (i:Fin n):
  (cV (eN (gX t)) i).card=aE (t i):=by
 classical
 let emb:Fin n ↪ aF n:=⟨fun j=>(i,j),fun _ _ h=>congrArg Prod.snd h⟩
 have e:(ck (t i)).map emb=cV (eN (gX t)) i:=by
  ext ⟨a,b⟩
  constructor
  ·intro h
   obtain ⟨j,hj,eq⟩:=mem_map.mp h
   change (i,j)=(a,b) at eq
   cases eq
   exact mem_filter.mpr ⟨(fR t _ _).mpr (mem_filter.mp hj).2,rfl⟩
  ·intro h
   obtain ⟨he,ei⟩:=mem_filter.mp h
   change a=i at ei
   subst a
   exact mem_map.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,(fR t _ _).mp he⟩,rfl⟩
 rw [←e,card_map];rfl
lemma uV {n} (t:aB (Fin n) (Fin n)) (j:Fin n):
  (bI (eN (gX t)) j).card=aE (flip t j):=by
 classical
 let emb:Fin n ↪ aF n:=⟨fun i=>(i,j),fun _ _ h=>congrArg Prod.fst h⟩
 have e:(ck (flip t j)).map emb=bI (eN (gX t)) j:=by
  ext ⟨a,b⟩
  constructor
  ·intro h
   obtain ⟨i,hi,eq⟩:=mem_map.mp h
   change (i,j)=(a,b) at eq
   cases eq
   exact mem_filter.mpr ⟨(fR t _ _).mpr (mem_filter.mp hi).2,rfl⟩
  ·intro h
   obtain ⟨he,ej⟩:=mem_filter.mp h
   change b=j at ej
   subst b
   exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(fR t _ _).mp he⟩,rfl⟩
 rw [←e,card_map];rfl
lemma sR {n} (t:aB (Fin n) (Fin n)) (r:cI t 3):
  cubic (eN (gX t)):=
 ⟨fun i=>(Am t i).trans (Nat.le_antisymm (r.1 i).2 (r.1 i).1),
  fun j=>(uV t j).trans (Nat.le_antisymm (r.2 j).2 (r.2 j).1)⟩
lemma u6 {n} (t:aB (Fin n) (Fin n)) (r:cI t 3):
  nI (gX t)↔dc t:=by
 have reg:=sR t r
 constructor
 ·rintro ⟨c,hc,cr⟩
  have ii:=(ss _ c reg).mpr hc
  refine ⟨fun i j=>c (i,j),fun i=>⟨?_,?_⟩,fun j=>⟨?_,?_⟩⟩
  ·intro j k hj hk e
   by_contra ne
   exact ii (i,j) ((fR t i j).mpr hj) (i,k) ((fR t i k).mpr hk)
    (fun p=>ne (congrArg Prod.snd p)) (Or.inl rfl) e
  ·exact fun j k hk=>cr (i,j) k hk
  ·intro a b ha hb e
   by_contra ne
   exact ii (a,j) ((fR t a j).mpr ha) (b,j) ((fR t b j).mpr hb)
    (fun p=>ne (congrArg Prod.fst p)) (Or.inr rfl) e
  ·exact fun i k hk=>cr (i,j) k hk
 ·rintro ⟨c,bA,cols⟩
  refine ⟨fun e=>c e.1 e.2,(ss _ _ reg).mp ?_,fun e k hk=>(bA e.1).2 e.2 k hk⟩
  rintro ⟨i,j⟩ he ⟨k,l⟩ hf diff (aP | aP) e
  ·change i=k at aP
   subst k
   have jl:=(bA i).1 j l ((fR t _ _).mp he) ((fR t _ _).mp hf) e
   exact diff (jl ▸ rfl)
  ·change j=l at aP
   subst l
   have ik:=(cols j).1 i k ((fR t _ _).mp he) ((fR t _ _).mp hf) e
   exact diff (ik ▸ rfl)
def kM {m n} (t:aB (Fin m) (Fin n)):=i8 (gX (cK t))
lemma Bp {m n} (t:aB (Fin m) (Fin n)) (h:cI t 0):
  Recognition (kM t)↔dc t:=by
 have r:=yM t h
 rw [kM,Bf _ (sR _ r)]
 exact (u6 _ r).trans (yN t)
end ae.a0
namespace ae.jD
open ae.a0
abbrev dM (I J:Type):=(I×J)×Z5 (Fin 3)
abbrev et (I J:Type):=(I×J)×Fin 3
def mR (p:Z5 (Fin 3)) (k:Fin 3):Z4:=p.elim true (fun a=>a==k)
section
variable {I J:Type} [Z7 I] [Z7 J]
def ez (a b:et I J):Z4:=
 if a.1=b.1 then a.2==b.2 else (a.1.1!=b.1.1 && a.1.2!=b.1.2)||a.2!=b.2
lemma pS (a:et I J):ez a a=true:=by simp [ez]
lemma tR (a b:et I J):ez a b=ez b a:=by
 unfold ez
 by_cases h:a.1=b.1
 ·rw [if_pos h,if_pos h.symm]
  exact Bool.beq_comm
 ·rw [if_neg h,if_neg (Ne.symm h)]
  rw [bne_comm (a:=a.1.1) (b:=b.1.1),bne_comm (a:=a.1.2) (b:=b.1.2),bne_comm (a:=a.2) (b:=b.2)]
def gg (vals:Z9 (et I J)):Prop:=∀ x∈vals,∀ y∈vals,ez x y=true
lemma q8 {a b:Z9 (et I J)} (s:a⊆b) (g:gg b):gg a:=
 fun x hx y hy=>g x (s hx) y (s hy)
lemma q6 {x:et I J} {xs:Z9 (et I J)}:
  gg (x::xs)↔gg xs∧xs.all (ez x)=true:=by
 constructor
 ·intro h
  exact ⟨q8 (List.subset_cons_self x xs) h,List.all_eq_true.mpr fun y hy=>
   h x (by simp) y (by simp [hy])⟩
 ·rintro ⟨g,ok⟩ a ha b hb
  rcases List.mem_cons.mp ha with eq | ina
  ·subst a
   rcases List.mem_cons.mp hb with eq | inb
   ·subst b;exact pS _
   ·exact List.all_eq_true.mp ok _ inb
  ·rcases List.mem_cons.mp hb with eq | inb
   ·subst b
    rw [tR]
    exact List.all_eq_true.mp ok _ ina
   ·exact g _ ina _ inb
def m2 (p:dM I J) (a:et I J):=p.1=a.1∧mR p.2 a.2=true
def hK:Z9 (dM I J)→ Z9 (et I J)→ Z4
 | [],_=>true
 | (e,p)::ps,seen=>(List.finRange 3).any fun k=>
   mR p k && seen.all (ez (e,k)) && hK ps ((e,k)::seen)
lemma s8 (ps:Z9 (dM I J)) (seen:Z9 (et I J)) (g:gg seen):
  hK ps seen=true↔∃ vals,List.Forall₂ m2 ps vals∧gg (vals.reverse++seen):=by
 induction ps generalizing seen with
 | nil=>
  constructor
  ·intro _;exact ⟨[],.nil,g⟩
  ·intro _;rfl
 | cons p ps ih=>
  obtain ⟨e,p⟩:=p
  simp only [hK,List.any_eq_true,Bool.and_eq_true,List.mem_finRange,true_and]
  constructor
  ·rintro ⟨k,⟨allow,ok⟩,rest⟩
   obtain ⟨out,rel,full⟩:=(ih _ (q6.mpr ⟨g,ok⟩)).mp rest
   exact ⟨(e,k)::out,.cons ⟨rfl,allow⟩ rel,by simpa [List.append_assoc] using full⟩
  ·rintro ⟨out,rel,full⟩
   cases rel with
   | cons matchHead rel=>
    rename_i v vs
    obtain ⟨e',k⟩:=v
    obtain ⟨eq,allow⟩:=matchHead
    change e=e' at eq
    subst e'
    have all:gg (vs.reverse++(e,k)::seen):=by simpa [List.append_assoc] using full
    have g':gg ((e,k)::seen):=q8 (by intro z hz;exact List.mem_append_right _ hz) all
    exact ⟨k,⟨allow,(q6.mp g').2⟩,(ih _ g').mpr ⟨vs,rel,all⟩⟩
omit [Z7 I] [Z7 J] in
lemma zZ {ps:Z9 (dM I J)} {vals:Z9 (et I J)} (h:List.Forall₂ m2 ps vals)
  (p:dM I J) (hp:p∈ps):∃ z∈vals,m2 p z:=by
 induction h with
 | nil=>simp at hp
 | cons hr _ ih=>
  rcases List.mem_cons.mp hp with rfl | hp
  ·exact ⟨_,by simp,hr⟩
  ·obtain ⟨v,hv,m⟩:=ih hp
   exact ⟨v,by simp [hv],m⟩
def g7 (v:Z9 (et I J)) (e:I×J):Fin 3:=
 ((v.find? fun z=>z.1==e).map Prod.snd).getD 0
lemma x5 (v:Z9 (et I J)) (g:gg v) (z:et I J) (hz:z∈v):
  g7 v z.1=z.2:=by
 have someH:(v.find? fun a=>a.1==z.1).isSome:=
  List.find?_isSome.mpr ⟨z,hz,by simp⟩
 cases h:v.find? (fun a=>a.1==z.1) with
 | none=>simp [h] at someH
 | some b=>
  have pred:(b.1==z.1)=true:=List.find?_some (p:=fun a:et I J=>a.1==z.1) h
  have eq:=beq_iff_eq.mp pred
  have ez:=g b (List.mem_of_find?_eq_some h) z hz
  simpa [g7,h,ae.jD.ez,eq] using ez
def h9 (t:aB I J) (ps:Z9 (dM I J)):Prop:=
 ∀ i j p,((i,j),p)∈ps↔t i j=some p
lemma wD (t:aB I J) (ps:Z9 (dM I J)) (cov:h9 t ps)
  (accepted:hK ps []=true):dc t:=by
 obtain ⟨v,rel,revGood⟩:=(s8 ps [] (by intro x hx;simp at hx)).mp accepted
 have g:gg v:=fun x hx y hy=>revGood x (by simpa using hx) y (by simpa using hy)
 let c (i:I) (j:J):=g7 v (i,j)
 have gJ (i:I) (j:J) (p:Z5 (Fin 3)) (h:t i j=some p):
   ((i,j),c i j)∈v∧mR p (c i j)=true:=by
  obtain ⟨⟨⟨a,b⟩,k⟩,mem,eq,allow⟩:=zZ rel _ ((cov i j p).mpr h)
  change (i,j)=(a,b) at eq
  cases eq
  have c4:c i j=k:=x5 v g _ mem
  exact c4.symm ▸ ⟨mem,allow⟩
 have eZ (i:I) (j:J) (h:(t i j).isSome):((i,j),c i j)∈v:=by
  obtain ⟨p,h⟩:=Option.isSome_iff_exists.mp h
  exact (gJ i j p h).1
 have mb (i:I) (j:J) (k:Fin 3) (h:t i j=some (some k)):c i j=k:=
  (beq_iff_eq.mp (gJ i j _ h).2).symm
 refine ⟨c,fun i=>⟨?_,mb i⟩,fun j=>⟨?_,fun i=>mb i j⟩⟩
 ·intro a b ha hb eq
  by_contra ne
  have yes:=g _ (eZ i a ha) _ (eZ i b hb)
  simp [ez,ne,eq] at yes
 ·intro a b ha hb eq
  by_contra ne
  have yes:=g _ (eZ a j ha) _ (eZ b j hb)
  simp [ez,ne,eq] at yes
lemma AI (t:aB I J) (ps:Z9 (dM I J)) (cov:h9 t ps)
  (ok:dc t):hK ps []=true:=by
 obtain ⟨c,bA,cols⟩:=ok
 let color (p:dM I J):et I J:=(p.1,c p.1.1 p.1.2)
 have rel (q:Z9 (dM I J)) (hq:q⊆ps):List.Forall₂ m2 q (q.map color):=by
  induction q with
  | nil=>exact .nil
  | cons p q ih=>
   obtain ⟨⟨i,j⟩,_ | k⟩:=p
   ·exact .cons ⟨rfl,rfl⟩ (ih (fun _ h=>hq (by simp [h])))
   ·have cB:=(bA i).2 j k ((cov i j (some k)).mp (hq (by simp)))
    exact .cons ⟨rfl,by simp [mR,color,cB]⟩ (ih (fun _ h=>hq (by simp [h])))
 have g:gg (ps.map color):=by
  rintro _ a _ b
  obtain ⟨⟨⟨i,j⟩,p⟩,ha,rfl⟩:=List.mem_map.mp a
  obtain ⟨⟨⟨i',j'⟩,q⟩,hb,rfl⟩:=List.mem_map.mp b
  have ha':(t i j).isSome:=by simp [(cov i j p).mp ha]
  have hb':(t i' j').isSome:=by simp [(cov i' j' q).mp hb]
  by_cases r:i=i'<;>by_cases s:j=j'
  ·subst i';subst j';exact pS _
  ·subst i'
   have ne:c i j≠c i j':=fun e=>s ((bA i).1 _ _ ha' hb' e)
   simp [ez,color,s,ne]
  ·subst j'
   have ne:c i j≠c i' j:=fun e=>r ((cols j).1 _ _ ha' hb' e)
   simp [ez,color,r,ne]
  ·simp [ez,color,r,s]
 apply (s8 ps [] (by intro x hx;simp at hx)).mpr
 exact ⟨_,rel ps (fun _ h=>h),fun x hx y hy=>g x (by simpa using hx) y (by simpa using hy)⟩
lemma AH (t:aB I J) (ps:Z9 (dM I J)) (cov:h9 t ps):
  hK ps []=true↔dc t:=⟨wD t ps cov,AI t ps cov⟩
end
end ae.jD

/- 用有限枚举验证子句构造的端口条件，再把每次出现的文字接到对应变量的环上。 -/
namespace ae.dg
open a0 jD
def aM {I J:Type} [Z7 I] [Z7 J] (ps:Z9 (jD.dM I J)) (i:I) (j:J):bg:=
 ps.lookup (i,j)
lemma x0 {K V:Type} [BEq K] [LawfulBEq K] (s:Z9 (K×V)) (h:(s.map Prod.fst).Nodup)
  (k:K) (v:V):(k,v)∈s↔s.lookup k=some v:=by
 classical
 induction s with
 | nil=>simp
 | cons kv s ih=>
  obtain ⟨a,b⟩:=kv
  obtain ⟨fresh,nd⟩:=List.nodup_cons.mp h
  by_cases e:k=a
  ·subst a
   have no:(k,v)∉s:=fun hv=>fresh (List.mem_map.mpr ⟨(k,v),hv,rfl⟩)
   simp [no,eq_comm]
  ·simpa [List.lookup_cons,e,show (k==a)=false by simpa using e] using ih nd
lemma xZ {I J:Type} [Z7 I] [Z7 J] (s:Z9 (jD.dM I J))
  (d:(s.map Prod.fst).Nodup):h9 (aM s) s:=fun i j p=>x0 s d (i,j) p
def f7 (x y z:Fin 3):Z9 (jD.dM (Fin 9) (Fin 9)):=[
 ((7,4),some 0),((8,5),some 1),
 ((1,6),some x),((2,7),some y),((3,8),some z),
 ((5,4),none),((6,4),none),((5,5),none),((6,5),none),((5,2),none),((6,1),none),
 ((1,0),none),((1,2),none),((2,0),none),((2,3),none),((3,1),none),((3,3),none),
 ((0,0),none),((0,1),none),((4,2),none),((4,3),none)]
lemma AW (x y z:Fin 3):((f7 x y z).map Prod.fst).Nodup:=by
 change ((f7 0 0 0).map Prod.fst).Nodup
 decide
def cC (b:Z4):Fin 3:=if b then 1 else 0
def cw (x y z:Z4):Z4:=hK (f7 (cC x) (cC y) (cC z)) []
def iB (x y z:Z4):Z4:=!((x==y) && (y==z))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma Bs (x y z:Z4):cw x y z=iB x y z:=by
 cases x<;>cases y<;>cases z<;>decide
lemma uQ (x y z:Z4):
  dc (aM (f7 (cC x) (cC y) (cC z)))↔iB x y z=true:=by
 rw [←Bs]
 exact (AH _ _ (xZ _ (AW _ _ _))).symm
end ae.dg
namespace ae.cE
open ae.dg
def kt (a b c:Fin 3):Prop:=a≠b∧b≠c∧a≠c
instance (a b c:Fin 3):Decidable (kt a b c):=inferInstanceAs (Decidable (_∧_∧_))
def d4 (a b c d nextA pos aY:Fin 3):Prop:=
 kt a b 0∧kt c d 1∧kt b c aY∧kt d nextA pos
instance (a b c d nextA pos aY:Fin 3):Decidable (d4 a b c d nextA pos aY):=
 inferInstanceAs (Decidable (_∧_∧_∧_))
lemma x3:∀ a b c d nextA pos aY:Fin 3,
  d4 a b c d nextA pos aY→(nextA=2→ c=2)∧(c=2→ a=2):=by decide
lemma x4:∀ (a b c d nextA pos aY:Fin 3) (v:Z4),
  d4 a b c d nextA pos aY→ nextA≠0→
  decide (a=2)=v→ decide (nextA=2)=v→ decide (c=2)=v→ pos=cC v∧aY=cC (!v):=by decide
open Fin.NatCast in
lemma v9 {k:ℕ} (p:Fin (k+1)→ Prop) (step:∀ i,p (i+1)→ p i) (i j:Fin (k+1)):
  p i↔p j:=by
 have kh (u:Fin (k+1)) (n:ℕ):p (u+(n:Fin (k+1)))→ p u:=by
  induction n with
  | zero=>simp
  | succ n ih=>
   exact fun h=>ih (step (u+(n:Fin (k+1))) (by simpa [Nat.cast_succ,add_assoc] using h))
 have once (a b:Fin (k+1)):p a→ p b:=by
  have e:b+((a-b).val:Fin (k+1))=a:=by simp
  simpa only [e] using kh b (a-b).val
 exact ⟨once i j,once j i⟩
def pU {k:ℕ} (pos aY:Fin (k+1)→ Fin 3):Prop:=
 ∃ a b c d:Fin (k+1)→ Fin 3,∀ i,d4 (a i) (b i) (c i) (d i) (a (i+1)) (pos (i+1)) (aY i)
lemma AT {k:ℕ} (pos aY:Fin (k+1)→ Fin 3):
  pU pos aY↔∃ v:Z4,∀ i,pos i=cC v∧aY i=cC (!v):=by
 constructor
 ·rintro ⟨a,b,c,d,h⟩
  have dn (i):=x3 _ _ _ _ _ _ _ (h i)
  have eq (i j):=v9 (fun t=>a t=2) (fun t=>(dn t).2 ∘ (dn t).1) i j
  let v:=decide (a 0=2)
  have av (i):decide (a i=2)=v:=by
   apply Bool.eq_iff_iff.mpr
   simpa [v] using eq i 0
  have cv (i):decide (c i=2)=v:=by
   apply Bool.eq_iff_iff.mpr
   simp only [v,decide_eq_true_eq]
   exact ⟨(eq i 0).mp ∘ (dn i).2,(dn i).1 ∘ (eq 0 (i+1)).mp⟩
  have out (i):=x4 _ _ _ _ _ _ _ v (h i) (h (i+1)).1.2.2 (av i) (av (i+1)) (cv i)
  exact ⟨v,fun i=>⟨by simpa using (out (i-1)).1,(out i).2⟩⟩
 ·rintro ⟨v,h⟩
  refine ⟨fun _=>if v then 2 else 1,fun _=>if v then 1 else 2,
   fun _=>if v then 2 else 0,fun _=>if v then 0 else 2,fun i=>?_⟩
  rw [(h (i+1)).1,(h i).2]
  cases v<;>dsimp only<;>decide
end ae.cE
namespace ae.cE
open a0
variable {I:Type} [Z7 I]
def bS (a:I) (k:Fin 3) (i:I):bg:=if i=a then some (some k) else none
def el (a b c:I) (k:Fin 3) (i:I):bg:=
 if i=a∨i=b then some none else bS c k i
lemma nb (a:I) (k:Fin 3) (f:I→ Fin 3):cN (bS a k) f↔f a=k:=by
 constructor
 ·intro h;exact h.2 a k (by simp [bS])
 ·intro e
  constructor
  ·intro i j hi hj _
   have mem (x:I):(bS a k x).isSome=true↔x=a:=by by_cases h:x=a<;>simp [bS,h]
   exact ((mem i).mp hi).trans ((mem j).mp hj).symm
  ·intro i l h
   by_cases eq:i=a
   ·subst i;simpa [bS,e] using h
   ·simp [bS,eq] at h
lemma ig (a b c:I) (ab:a≠b) (bc:b≠c) (ac:a≠c) (k:Fin 3) (f:I→ Fin 3):
  cN (el a b c k) f↔kt (f a) (f b) (f c)∧f c=k:=by
 have mem (i:I):(el a b c k i).isSome=true↔i=a∨i=b∨i=c:=by
  by_cases x:i=a∨i=b<;>by_cases y:i=c<;>simp_all [el,bS]
 have cB (i:I) (l:Fin 3):el a b c k i=some (some l)↔i=c∧k=l:=by
  by_cases y:i=c
  ·subst i;simp [el,bS,Ne.symm ac,Ne.symm bc]
  ·by_cases x:i=a∨i=b<;>simp [el,bS,y,x]
 constructor
 ·intro h
  have fD (i j:I) (hi:i=a∨i=b∨i=c) (hj:j=a∨j=b∨j=c) (ne:i≠j):f i≠f j:=
   fun e=>ne (h.1 _ _ ((mem _).mpr hi) ((mem _).mpr hj) e)
  exact ⟨⟨fD a b (by simp) (by simp) ab,fD b c (by simp) (by simp) bc,
   fD a c (by simp) (by simp) ac⟩,h.2 _ _ ((cB c k).mpr ⟨rfl,rfl⟩)⟩
 ·rintro ⟨⟨dab,dbc,dac⟩,hk⟩
  constructor
  ·intro i j hi hj eq
   rcases (mem i).mp hi with rfl | rfl | rfl<;>rcases (mem _).mp hj with rfl | rfl | rfl<;>simp_all
  ·intro i l h
   obtain ⟨rfl,rfl⟩:=(cB _ _).mp h
   exact hk
end ae.cE
namespace ae.cE
open a0 dg
inductive Tag | red | green | pos | aY deriving DecidableEq
instance:Z1 Tag:=⟨{.red,.green,.pos,.aY},by intro t;cases t<;>decide⟩
open Tag
abbrev aQ (k:ℕ):=Tag×Fin (k+1)
def cm {k} (p n:Fin (k+1)→ Fin 3):aB (aQ k) (aQ k)
 | (red,i),(pos,j) | (red,i),(aY,j) | (green,i),(aY,j)=>if j=i then some none else none
 | (green,i),(pos,j)=>if j=i+1 then some none else none
 | (red,i),(red,j)=>bS i 0 j
 | (green,i),(green,j)=>bS i 1 j
 | (pos,i),(pos,j)=>bS i (p i) j
 | (aY,i),(aY,j)=>bS i (n i) j
 | _,_=>none
lemma AO {k} (i j:Fin (k+1)):j=i+1↔i=j-1:=by
 constructor
 ·intro h;rw [h,add_sub_cancel_right]
 ·intro h;rw [h,sub_add_cancel]
section
variable {k:ℕ} (p n:Fin (k+1)→ Fin 3) (i:Fin (k+1))
lemma pd:cm p n (red,i)=el (pos,i) (aY,i) (red,i) 0:=by
 funext ⟨t,j⟩
 cases t<;>simp [cm,el,bS]
lemma od:cm p n (green,i)=el (aY,i) (pos,i+1) (green,i) 1:=by
 funext ⟨t,j⟩
 cases t<;>simp [cm,el,bS]
lemma o4:cm p n (pos,i)=bS (pos,i) (p i):=by
 funext ⟨t,j⟩
 cases t<;>simp [cm,bS]
lemma oM:cm p n (aY,i)=bS (aY,i) (n i):=by
 funext ⟨t,j⟩
 cases t<;>simp [cm,bS]
lemma sQ:_root_.flip (cm p n) (red,i)=bS (red,i) 0:=by
 funext ⟨t,j⟩
 cases t<;>simp [_root_.flip,cm,bS,eq_comm]
lemma ra:_root_.flip (cm p n) (green,i)=bS (green,i) 1:=by
 funext ⟨t,j⟩
 cases t<;>simp [_root_.flip,cm,bS,eq_comm]
lemma o3:_root_.flip (cm p n) (pos,i)=el (green,i-1) (red,i) (pos,i) (p i):=by
 funext ⟨t,j⟩
 cases t<;>simp [_root_.flip,cm,el,bS,AO,eq_comm]
 split<;>rename_i h<;>simp_all
lemma oL:_root_.flip (cm p n) (aY,i)=el (red,i) (green,i) (aY,i) (n i):=by
 funext ⟨t,j⟩
 cases t<;>simp [_root_.flip,cm,el,bS,eq_comm]
 split<;>rename_i h<;>simp_all
end
def qJ {k} (p n a b c d:Fin (k+1)→ Fin 3):aQ k→ aQ k→ Fin 3
 | (red,i),(pos,_)=>a i
 | (red,i),(aY,_)=>b i
 | (green,i),(aY,_)=>c i
 | (green,i),(pos,_)=>d i
 | (pos,i),_=>p i
 | (aY,i),_=>n i
 | (green,_),_=>1
 | _,_=>0
lemma BS {k} (p n:Fin (k+1)→ Fin 3):
  dc (cm p n)↔pU p n:=by
 constructor
 ·rintro ⟨f,bA,cols⟩
  have poles (i:Fin (k+1)):=bA (red,i)
  have greens (i:Fin (k+1)):=bA (green,i)
  have positives (i:Fin (k+1)):cN (_root_.flip (cm p n) (pos,i)) (_root_.flip f (pos,i)):=cols (pos,i)
  have negatives (i:Fin (k+1)):cN (_root_.flip (cm p n) (aY,i)) (_root_.flip f (aY,i)):=cols (aY,i)
  refine ⟨fun i=>f (red,i) (pos,i),fun i=>f (red,i) (aY,i),fun i=>f (green,i) (aY,i),
   fun i=>f (green,i) (pos,i+1),fun i=>?_⟩
  have r:=poles i
  have g:=greens i
  have ps:=positives (i+1)
  have ns:=negatives i
  rw [pd,ig _ _ _ (by simp) (by simp) (by simp)] at r
  rw [od,ig _ _ _ (by simp) (by simp) (by simp)] at g
  rw [o3,ig _ _ _ (by simp) (by simp) (by simp),add_sub_cancel_right] at ps
  rw [oL,ig _ _ _ (by simp) (by simp) (by simp)] at ns
  exact ⟨r.2 ▸ r.1,g.2 ▸ g.1,ns.2 ▸ ns.1,ps.2 ▸ ps.1⟩
 ·rintro ⟨a,b,c,d,h⟩
  let f:=qJ p n a b c d
  refine ⟨f,?_,?_⟩
  ·rintro ⟨t,i⟩
   cases t with
   | red=>
    rw [pd,ig _ _ _ (by simp) (by simp) (by simp)]
    exact ⟨(h i).1,rfl⟩
   | green=>
    rw [od,ig _ _ _ (by simp) (by simp) (by simp)]
    exact ⟨(h i).2.1,rfl⟩
   | pos=>rw [o4,nb];rfl
   | aY=>rw [oM,nb];rfl
  ·rintro ⟨t,i⟩
   change cN (_root_.flip (cm p n) (t,i)) (_root_.flip f (t,i))
   cases t with
   | red=>rw [sQ,nb];rfl
   | green=>rw [ra,nb];rfl
   | pos=>
    rw [o3,ig _ _ _ (by simp) (by simp) (by simp)]
    refine ⟨?_,rfl⟩
    simpa [_root_.flip,f,qJ] using (h (i-1)).2.2.2
   | aY=>
    rw [oL,ig _ _ _ (by simp) (by simp) (by simp)]
    exact ⟨(h i).2.2.1,rfl⟩
lemma BT {k} (p n:Fin (k+1)→ Fin 3):
  dc (cm p n)↔∃ v:Z4,∀ i,p i=cC v∧n i=cC (!v):=
 (BS p n).trans (AT p n)
end ae.cE
namespace ae
open a0 cE dg OMA.S_mo_267038
lemma tc {I:Type} [Z1 I] [Z7 I] (a:I) (k:Fin 3):
  aE (bS a k)=1:=by
 have eq:ck (bS a k)={a}:=by
  ext i;by_cases h:i=a<;>simp [ck,bS,h]
 rw [aE,eq,Finset.card_singleton]
lemma qX {I:Type} [Z1 I] [Z7 I] (a b c:I) (ab:a≠b) (bc:b≠c) (ac:a≠c) (k:Fin 3):
  aE (el a b c k)=3:=by
 have eq:ck (el a b c k)={a,b,c}:=by
  ext i
  simp only [ck,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  by_cases x:i=a∨i=b<;>by_cases y:i=c<;>simp_all [el,bS]
 rw [aE,eq]
 simp [ab,bc,ac]
lemma BU {k} (p n:Fin (k+1)→ Fin 3):cI (cm p n) 0:=by
 constructor
 ·rintro ⟨t,i⟩
  cases t<;>simp [pd,od,o4,oM,tc,qX]
 ·rintro ⟨t,i⟩
  change 0≤ aE (_root_.flip (cm p n) (t,i))∧aE (_root_.flip (cm p n) (t,i))≤3
  cases t<;>simp [sQ,ra,o3,oL,tc,qX]
def jy:Tag≃ Fin 4 where
 toFun
  | .red=>0
  | .green=>1
  | .pos=>2
  | .aY=>3
 invFun:=![.red,.green,.pos,.aY]
 left_inv t:=by cases t<;>rfl
 right_inv i:=by fin_cases i<;>rfl
def oN (k:ℕ):cE.aQ k≃ Fin (4*(k+1)):=(Equiv.prodCongr jy (Equiv.refl _)).trans finProdFinEquiv
end ae
namespace ae.cD
open a0
def b8 {R A:Type} (t:aB R A) (f:R→ A→ Fin 3):=(∀ r,cN (t r) (f r))∧
 ∀ a,cN (a0.flip t a) (a0.flip f a)
def join {R A B C:Type} (t:R→ A→ C) (u:R→ B→ C):R→ A⊕ B→ C:=
 fun r=>Sum.elim (t r) (u r)
def tb {R A B:Type} (t:aB R A) (u:aB R B) (f:R→ A→ Fin 3) (g:R→ B→ Fin 3):Prop:=
 ∀ r a b,(t r a).isSome→(u r b).isSome→ f r a≠g r b
lemma qb {R A B:Type} (t:aB R A) (u:aB R B) (f:R→ A→ Fin 3) (g:R→ B→ Fin 3):
  b8 (join t u) (join f g)↔b8 t f∧b8 u g∧tb t u f g:=by
 constructor
 ·rintro ⟨bA,cols⟩
  have lr (r):cN (t r) (f r):=
   ⟨fun a b ha hb e=>Sum.inl.inj ((bA r).1 (.inl a) (.inl b) ha hb e),fun a=>(bA r).2 (.inl a)⟩
  have rr (r):cN (u r) (g r):=
   ⟨fun a b ha hb e=>Sum.inr.inj ((bA r).1 (.inr a) (.inr b) ha hb e),fun a=>(bA r).2 (.inr a)⟩
  exact ⟨⟨lr,fun a=>cols (.inl a)⟩,⟨rr,fun b=>cols (.inr b)⟩,
   fun r a b ha hb e=>by cases (bA r).1 (.inl a) (.inr b) ha hb e⟩
 ·rintro ⟨ht,hu,dis⟩
  exact ⟨fun r=>oK _ _ _ _ (ht.1 r) (hu.1 r) (dis r),
   fun b=>Sum.rec (fun a=>ht.2 a) (fun j=>hu.2 j) b⟩
lemma rp {R A B:Type} (t:aB R A) (u:aB R B):
  dc (join t u)↔∃ f g,b8 t f∧b8 u g∧tb t u f g:=by
 constructor
 ·rintro ⟨c,h⟩
  let f (r:R) (a:A):=c r (.inl a)
  let g (r:R) (b:B):=c r (.inr b)
  have eq:join f g=c:=by funext r j;cases j<;>rfl
  exact ⟨f,g,(qb t u f g).mp (by rwa [eq])⟩
 ·rintro ⟨f,g,h⟩
  exact ⟨_,(qb t u f g).mpr h⟩
def sk {R A B:Type} (t:aB R A) (u:aB R B) (ap:R→ Z5 A):Prop:=
 (∀ r a,ap r=some a→∀ j,(t r j).isSome=true↔j=a)∧
 ∀ r,ap r=none→(∀ a,(t r a).isSome=false)∨(∀ b,(u r b).isSome=false)
lemma xI {R A B:Type} (t:aB R A) (u:aB R B) (ap:R→ Z5 A)
  (hp:sk t u ap):dc (join t u)↔∃ s:R→ Fin 3,
   (∃ f,b8 t f∧∀ r a,ap r=some a→ f r a=s r)∧
   (∃ g,b8 u g∧∀ r a,ap r=some a→∀ b,(u r b).isSome→ g r b≠s r):=by
 rw [rp]
 constructor
 ·rintro ⟨f,g,ht,hu,dis⟩
  let s (r:R):=(ap r).elim 0 (f r)
  have val (r a) (h:ap r=some a):f r a=s r:=by simp [s,h]
  refine ⟨s,⟨f,ht,val⟩,g,hu,?_⟩
  intro r a h b hb
  rw [←val r a h]
  exact (dis r a b ((hp.1 r a h a).mpr rfl) hb).symm
 ·rintro ⟨s,⟨f,ht,left⟩,g,hu,right⟩
  refine ⟨f,g,ht,hu,?_⟩
  intro r a b ha hb e
  cases dl:ap r with
  | none=>
   rcases hp.2 r dl with h | h
   ·exact Bool.noConfusion (ha.symm.trans (h a))
   ·exact Bool.noConfusion (hb.symm.trans (h b))
  | some j=>
   have eq:=(hp.1 r j dl a).mp ha
   subst j
   exact right r a dl b hb (e.symm.trans (left r a dl))
lemma xH {R A B:Type} [Z1 R] [Z1 A] [Z1 B]
  (t:aB R A) (u:aB R B) (ht:cI t 0) (hu:cI u 0)
  (bA:∀ r,aE (t r)+aE (u r)≤3):cI (join t u) 0:=by
 constructor
 ·intro r;exact ⟨Nat.zero_le _,(k0 (t r) (u r)).trans_le (bA r)⟩
 ·rintro (a | b)
  ·exact ht.2 a
  ·exact hu.2 b
end ae.cD
namespace ae.cD
open a0
structure bT (A R:Type) where
 bZ:A→ R
 get:R→ Z5 A
 get_put:∀ a,get (bZ a)=some a
 put_get:∀ r a,get r=some a→ bZ a=r
namespace bT
variable {A R:Type} (p:bT A R)
lemma injective:Function.Injective p.bZ:=fun a b h=>
 Option.some.inj ((p.get_put a).symm.trans ((congrArg p.get h).trans (p.get_put b)))
def dG (r:A→ bg) (v:R):bg:=(p.get v).bind r
lemma iz (r:A→ bg) (a:A):p.dG r (p.bZ a)=r a:=by simp [dG,p.get_put]
lemma kc (r:A→ bg) (color:R→ Fin 3):
  cN (p.dG r) color↔cN r (color ∘ p.bZ):=by
 constructor
 ·intro h
  constructor
  ·intro a b ha hb eq
   apply p.injective
   exact h.1 _ _ (by simpa [iz] using ha) (by simpa [iz] using hb) eq
  ·intro a k hpin
   exact h.2 _ _ (by simpa [iz] using hpin)
 ·rintro ⟨inj,cB⟩
  constructor
  ·intro x y hx hy eq
   cases ax:p.get x with
   | none=>simp [dG,ax] at hx
   | some a=>
    cases by':p.get y with
    | none=>simp [dG,by'] at hy
    | some b=>
     have ex:=p.put_get _ _ ax
     have ey:=p.put_get _ _ by'
     subst x;subst y
     exact congrArg p.bZ (inj _ _ (by simpa [iz] using hx) (by simpa [iz] using hy) eq)
  ·intro v k h
   cases e:p.get v with
   | none=>simp [dG,e] at h
   | some a=>
    have q:=p.put_get _ _ e
    subst v
    exact cB a k (by simpa [iz] using h)
lemma kW [Z1 A] [Z1 R] (r:A→ bg):aE (p.dG r)=aE r:=by
 classical
 let e:A ↪ R:=⟨p.bZ,p.injective⟩
 have h:ck (p.dG r)=(ck r).map e:=by
  ext v
  constructor
  ·intro mem
   have ok:=(Finset.mem_filter.mp mem).2
   cases q:p.get v with
   | none=>simp [dG,q] at ok
   | some a=>exact Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [dG,q] using ok⟩,p.put_get v a q⟩
  ·intro mem
   obtain ⟨a,ha,eq⟩:=Finset.mem_map.mp mem
   subst v
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change (p.dG r (p.bZ a)).isSome=true;rw [iz];exact (Finset.mem_filter.mp ha).2⟩
 rw [aE,h,Finset.card_map];rfl
def bA {B:Type} (t:aB A B):aB R B:=fun r b=>p.dG (fun a=>t a b) r
lemma ll {B:Type} (t:aB A B) (a:A):p.bA t (p.bZ a)=t a:=by
 funext b;exact p.iz _ _
lemma qd {B:Type} (t:aB A B) (f:R→ B→ Fin 3):
  b8 (p.bA t) f↔b8 t (fun a=>f (p.bZ a)):=by
 constructor
 ·rintro ⟨r,c⟩
  exact ⟨fun a=>(p.ll t a) ▸ r (p.bZ a),fun b=>(p.kc _ _).mp (c b)⟩
 ·rintro ⟨r,c⟩
  refine ⟨?_,fun b=>(p.kc _ _).mpr (c b)⟩
  intro v
  cases h:p.get v with
  | none=>simp [cN,bA,dG,h]
  | some a=>
   have eq:=p.put_get _ _ h
   subst v
   rw [ll]
   exact r a
def l8 {D B:Type} [Z7 D] (i:D):bT B (D×B) where
 bZ b:=(i,b)
 get q:=if q.1=i then some q.2 else none
 get_put _:=by simp
 put_get:=by
  rintro ⟨j,b⟩ a h
  by_cases x:j=i
  ·subst j;simpa using h.symm
  ·simp [x] at h
end bT
def dD {D A B:Type} [Z7 D] (t:D→ aB A B):aB (D×A) (D×B):=
 fun r c=>if r.1=c.1 then t r.1 r.2 c.2 else none
lemma kC {D A B:Type} [Z7 D] (t:D→ aB A B) (i:D) (a:A):
  dD t (i,a)=(bT.l8 i).dG (t i a):=by
 funext ⟨j,b⟩;by_cases e:i=j<;>simp [dD,bT.l8,bT.dG,e,eq_comm]
lemma nB {D A B:Type} [Z7 D] (t:D→ aB A B) (i:D) (b:B):
  a0.flip (dD t) (i,b)=(bT.l8 i).dG (a0.flip (t i) b):=by
 funext ⟨j,a⟩;by_cases e:j=i<;>simp [dD,a0.flip,bT.l8,bT.dG,e]
lemma qa {D A B:Type} [Z7 D] (t:D→ aB A B) (F:D×A→ D×B→ Fin 3):
  b8 (dD t) F↔∀ i,b8 (t i) (fun a b=>F (i,a) (i,b)):=by
 constructor
 ·rintro ⟨r,c⟩ i
  constructor
  ·intro a
   have h:=r (i,a)
   rw [kC,bT.kc] at h
   exact h
  ·intro b
   have h:=c (i,b)
   rw [nB,bT.kc] at h
   exact h
 ·intro h
  constructor
  ·rintro ⟨i,a⟩;rw [kC,bT.kc];exact (h i).1 a
  ·rintro ⟨i,b⟩;rw [nB,bT.kc];exact (h i).2 b
lemma pX {D A B:Type} [Z1 D] [Z1 A] [Z1 B] [Z7 D]
  (t:D→ aB A B) (k:ℕ) (h:∀ i,cI (t i) k):cI (dD t) k:=by
 constructor
 ·rintro ⟨i,a⟩;rw [kC,bT.kW];exact (h i).1 a
 ·rintro ⟨i,b⟩;rw [nB,bT.kW];exact (h i).2 b
end ae.cD
namespace ae.cD
open a0
def kl {R A:Type} (t:aB R A) (f:R→ A→ Fin 3):Prop:=
 (∀ r i j,(t r i).isSome→(t r j).isSome→ f r i=f r j→ i=j)∧
 ∀ a i j,(t i a).isSome→(t j a).isSome→ f i a=f j a→ i=j
def mb {R A:Type} (t:aB R A) (f:R→ A→ Fin 3):Prop:=
 ∀ r a k,t r a=some (some k)→ f r a=k
lemma nE {R A:Type} (t:aB R A) (f:R→ A→ Fin 3):
  b8 t f↔kl t f∧mb t f:=
 ⟨fun h=>⟨⟨fun r=>(h.1 r).1,fun a=>(h.2 a).1⟩,fun r=>(h.1 r).2⟩,
  fun h=>⟨fun r=>⟨h.1.1 r,h.2 r⟩,fun a=>⟨h.1.2 a,fun r=>h.2 r a⟩⟩⟩
def cq {R A:Type} [Z7 A] (t:aB R A) (ap:R→ Z5 A) (s:R→ Fin 3):
  aB R A:=fun r a=>if ap r=some a then some (some (s r)) else t r a
lemma uB {R A:Type} [Z7 A] (t:aB R A) (ap:R→ Z5 A)
  (s:R→ Fin 3) (free:∀ r a,ap r=some a→ t r a=some none) (f:R→ A→ Fin 3):
  b8 (cq t ap s) f↔b8 t f∧∀ r a,ap r=some a→ f r a=s r:=by
 have aP (r a):((cq t ap s) r a).isSome=(t r a).isSome:=by
  by_cases h:ap r=some a<;>simp [cq,h,free]
 have pr:kl (cq t ap s) f↔kl t f:=by simp only [kl,aP]
 rw [nE,nE,pr]
 constructor
 ·rintro ⟨h,fix⟩
  refine ⟨⟨h,?_⟩,fun r a eq=>fix r a _ (by simp [cq,eq])⟩
  intro r a k eq
  by_cases e:ap r=some a
  ·rw [free _ _ e] at eq
   cases eq
  ·exact fix r a k (by simpa [cq,e] using eq)
 ·rintro ⟨⟨h,fix⟩,c4⟩
  refine ⟨h,?_⟩
  intro r a k eq
  by_cases e:ap r=some a
  ·exact (c4 _ _ e).trans (by simpa [cq,e] using eq)
  ·exact fix r a k (by simpa [cq,e] using eq)
def ix {R A:Type} [Z7 A] (ap:R→ Z5 A) (s:R→ Fin 3):aB R A:=
 fun r a=>if ap r=some a then some (some (s r)) else none
lemma kb {R A:Type} [Z7 A] (ap:R→ Z5 A) (s:R→ Fin 3) (r a):
  ((ix ap s) r a).isSome=true↔ap r=some a:=by by_cases h:ap r=some a<;>simp [ix,h]
lemma qc {R A:Type} [Z7 A] (ap:R→ Z5 A) (s:R→ Fin 3)
  (unique:∀ i j a,ap i=some a→ ap j=some a→ i=j) (f:R→ A→ Fin 3):
  b8 (ix ap s) f↔∀ r a,ap r=some a→ f r a=s r:=by
 rw [nE]
 constructor
 ·rintro ⟨_,h⟩ r a eq
  exact h r a _ (by simp [ix,eq])
 ·intro h
  refine ⟨⟨?_,?_⟩,?_⟩
  ·intro r i j hi hj _
   exact Option.some.inj (((kb ap s r i).mp hi).symm.trans ((kb ap s r j).mp hj))
  ·intro a i j hi hj _
   exact unique i j a ((kb ap s i a).mp hi) ((kb ap s j a).mp hj)
  ·intro r a k eq
   by_cases e:ap r=some a
   ·exact (h _ _ e).trans (by simpa [ix,e] using eq)
   ·simp [ix,e] at eq
def lL {R A B:Type} (t:aB R B) (ap:R→ Z5 A) (s:R→ Fin 3) (g:R→ B→ Fin 3):=
 ∀ r a,ap r=some a→∀ b,(t r b).isSome→ g r b≠s r
lemma xR {R A B:Type} [Z7 A] (t:aB R B) (ap:R→ Z5 A) (s:R→ Fin 3)
  (uniq:∀ i j a,ap i=some a→ ap j=some a→ i=j):
  dc (join t (ix ap s))↔∃ g,b8 t g∧lL t ap s g:=by
 rw [rp]
 constructor
 ·rintro ⟨g,f,ht,hl,dis⟩
  refine ⟨g,ht,?_⟩
  intro r a h b hb
  rw [←(qc ap s uniq f).mp hl r a h]
  exact dis r b a hb ((kb ap s r a).mpr h)
 ·rintro ⟨g,ht,av⟩
  refine ⟨g,fun r _=>s r,ht,(qc ap s uniq _).mpr (fun _ _ _=>rfl),?_⟩
  intro r b a hb ha
  exact av r a ((kb ap s r a).mp ha) b hb
end ae.cD
namespace ae
open a0 cD cE dg
namespace dg
def er:Fin 9→ Z5 (Fin 3):=![none,some 0,some 1,some 2,none,none,none,none,none]
def lj:Fin 3→ Fin 9:=![1,2,3]
lemma jz (i:Fin 9) (j:Fin 3):er i=some j↔i=lj j:=by
 fin_cases i<;>fin_cases j<;>decide
def dP:aB (Fin 9) (Fin 6):=fun r c=>aM (f7 0 0 0) r (c.castAdd 3)
lemma qy:cI dP 0:=by unfold cI a0.flip aE;decide
lemma vR (j:Fin 3):aE (dP (lj j))=2:=by fin_cases j<;>decide
lemma z8 (s:Fin 9→ Fin 3):
  join dP (ix er s)=
  f3 (Equiv.refl _) finSumFinEquiv (aM (f7 (s 1) (s 2) (s 3))):=by
 funext i j
 rcases j with z | z
 ·fin_cases i<;>fin_cases z<;>rfl
 ·fin_cases i<;>fin_cases z<;>rfl
lemma vS (s:Fin 9→ Fin 3) (x y z:Z4)
  (h₁:s 1=cC x) (h₂:s 2=cC y) (h₃:s 3=cC z):
  (∃ g,b8 dP g∧lL dP er s g)↔iB x y z=true:=by
 have uniq (i j:Fin 9) (a:Fin 3) (hi:er i=some a) (hj:er j=some a):i=j:=
  ((jz _ _).mp hi).trans ((jz _ _).mp hj).symm
 rw [←xR dP er s uniq,z8,o5,h₁,h₂,h₃,uQ]
end dg
namespace cE
open Tag
def d7 {k}:aQ k→ Z5 (aQ k)
 | (pos,i)=>some (pos,i)
 | (aY,i)=>some (aY,i)
 | _=>none
def aO {k}:aB (aQ k) (aQ k):=fun r a=>
 if d7 r=some a then some none else cm (fun _=>0) (fun _=>0) r a
lemma zO {k} (r a:aQ k) (h:d7 r=some a):aO r a=some none:=by simp [aO,h]
lemma sy {k} (r a:aQ k) (h:d7 r=some a) (j:aQ k):(aO r j).isSome=true↔j=a:=by
 obtain ⟨t,i⟩:=r
 cases t with
 | red | green=>cases h
 | pos=>
  change some (pos,i)=some a at h
  cases h
  simp only [aO,d7,o4,bS,Option.some.injEq]
  by_cases e:j=(pos,i)<;>simp [e,eq_comm]
 | aY=>
  change some (aY,i)=some a at h
  cases h
  simp only [aO,d7,oM,bS,Option.some.injEq]
  by_cases e:j=(aY,i)<;>simp [e,eq_comm]
lemma zP {k} (s:aQ k→ Fin 3):
  cD.cq aO d7 s=cm (fun i=>s (pos,i)) (fun i=>s (aY,i)):=by
 funext ⟨t,i⟩ ⟨u,j⟩
 cases t<;>cases u<;>simp [cD.cq,aO,d7,cm,bS,eq_comm]<;>
  split<;>simp_all
lemma sA {k} (s:aQ k→ Fin 3):
  (∃ f,b8 aO f∧∀ r a,d7 r=some a→ f r a=s r)↔
   ∃ v:Z4,∀ i,s (pos,i)=cC v∧s (aY,i)=cC (!v):=by
 rw [←BT,←zP s]
 exact exists_congr (fun f=>(uB aO d7 s zO f).symm)
lemma sB {k} (r a:aQ k):
  (aO r a).isSome=(cm (fun _=>0) (fun _=>0) r a).isSome:=by
 obtain ⟨t,i⟩:=r
 obtain ⟨u,j⟩:=a
 cases t<;>cases u<;>simp [aO,d7,cm,bS,eq_comm]<;>split<;>simp_all
lemma zR (k:ℕ):cI (@aO k) 0:=by
 have h:=@BU k (fun _=>0) (fun _=>0)
 have equal {D:Type} [Z1 D] (r u:D→ bg) (aP:∀ i,(r i).isSome=(u i).isSome):aE r=aE u:=by
  apply congrArg Finset.card
  ext i;simp only [ck,Finset.mem_filter,Finset.mem_univ,true_and,aP]
 exact ⟨fun r=>(equal _ _ (sB r)).symm ▸ h.1 r,
  fun a=>(equal _ _ (fun r=>sB r a)).symm ▸ h.2 a⟩
lemma zQ {k} (r a:aQ k) (h:d7 r=some a):aE (aO r)=1:=by
 have eq:ck (aO r)={a}:=by
  ext j
  simpa only [ck,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using sy r a h j
 rw [aE,eq,Finset.card_singleton]
end cE
end ae
namespace ae.cD.bT
open a0
def wu {A R:Type} [Z7 R] (bZ:A→ R) (inj:Function.Injective bZ)
  (xs:Z9 A) (all:∀ a,a∈xs):bT A R where
 bZ:=bZ
 get r:=xs.find? (fun a=>decide (bZ a=r))
 get_put a:=by
  have ok:(xs.find? (fun b=>decide (bZ b=bZ a))).isSome:=List.find?_isSome.mpr ⟨a,all a,by simp⟩
  cases e:xs.find? (fun b=>decide (bZ b=bZ a)) with
  | none=>simp [e] at ok
  | some b=>
   have eq:bZ b=bZ a:=by simpa using List.find?_some e
   rw [inj eq]
 put_get:=by intro r a e;simpa using List.find?_some e
def left {A B:Type}:bT A (A⊕ B) where
 bZ:=Sum.inl
 get:=Sum.elim some (fun _=>none)
 get_put _:=rfl
 put_get:=by
  rintro (a | b) c h
  ·cases h;rfl
  ·cases h
def cA {A R B:Type} (p:bT A R) (f:A→ B→ Fin 3) (r:R) (b:B):Fin 3:=
 (p.get r).elim 0 (fun a=>f a b)
lemma wB {A R B:Type} (p:bT A R) (f:A→ B→ Fin 3) (a:A):
  p.cA f (p.bZ a)=f a:=by funext b;simp [cA,p.get_put]
lemma kq {A R B:Type} (p:bT A R) (t:aB A B) (r:R) (h:p.get r=none):
  p.bA t r=fun _=>none:=by funext b;simp [bA,dG,h]
lemma sx {A R B:Type} [Z1 A] [Z1 R] [Z1 B] (p:bT A R)
  (t:aB A B) (h:cI t 0):cI (p.bA t) 0:=by
 constructor
 ·intro r
  cases q:p.get r with
  | none=>rw [p.kq t r q];simp [aE,ck]
  | some a=>rw [←p.put_get _ _ q,p.ll];exact h.1 a
 ·intro b
  change 0≤ aE (p.dG (a0.flip t b))∧aE (p.dG (a0.flip t b))≤3
  rw [kW];exact h.2 b
end ae.cD.bT
namespace ae.bF
open a0 cD cE dg
open cE.Tag
abbrev cY (v m:ℕ):=Fin m→ Fin 3→ Fin v×Z4
abbrev eR (v m:ℕ):=Fin v×cE.aQ (m*3)
abbrev hW (m:ℕ):=Fin m×Fin 9
abbrev dt (v m:ℕ):=eR v m⊕ hW m
def d5 {m:ℕ} (c:Fin m) (j:Fin 3):Fin (m*3+1):=(finProdFinEquiv (c,j)).castSucc
lemma AV {m:ℕ} {c d:Fin m} {i j:Fin 3} (h:d5 c i=d5 d j):(c,i)=(d,j):=
 finProdFinEquiv.injective (Fin.castSucc_injective _ h)
def kr (b:Z4):Tag:=if b then pos else aY
def eG {v m} (φ:cY v m) (c:Fin m) (j:Fin 3):eR v m:=
 ((φ c j).1,kr (φ c j).2,d5 c j)
lemma yO {v m} (φ:cY v m) {c d:Fin m} {i j:Fin 3}
  (eq:eG φ c i=eG φ d j):(c,i)=(d,j):=
 AV (congrArg (fun r:eR v m=>r.2.2) eq)
def cQ {v m} (φ:cY v m) (r:hW m):dt v m:=
 match er r.2 with
 | some j=>.inl (eG φ r.1 j)
 | none=>.inr r
lemma oX {v m} (φ:cY v m) (c:Fin m) (j:Fin 3):
  cQ φ (c,lj j)=.inl (eG φ c j):=by
 simp [cQ,(jz (lj j) j).mpr rfl]
lemma oW {v m} (φ:cY v m):Function.Injective (cQ φ):=by
 rintro ⟨c,r⟩ ⟨d,s⟩ h
 cases e:er r with
 | none=>
  cases q:er s with
  | none=>simpa [cQ,e,q] using h
  | some j=>simp [cQ,e,q] at h
 | some i=>
  cases q:er s with
  | none=>simp [cQ,e,q] at h
  | some j=>
   have eq:eG φ c i=eG φ d j:=Sum.inl.inj (by simpa only [cQ,e,q] using h)
   have aP:=yO φ eq
   cases (Prod.mk.inj aP).1
   cases (Prod.mk.inj aP).2
   exact Prod.ext rfl (((jz _ _).mp e).trans ((jz _ _).mp q).symm)
def eA {v m} (φ:cY v m):bT (hW m) (dt v m):=
 bT.wu (cQ φ) (oW φ) ((List.finRange m).product (List.finRange 9))
  (fun a=>by obtain ⟨i,j⟩:=a;simp)
def gL (v m:ℕ):aB (dt v m) (eR v m):=
 bT.left.bA (cD.dD (fun _:Fin v=>@cE.aO (m*3)))
def fu {v m} (φ:cY v m):aB (dt v m) (Fin m×Fin 6):=
 (eA φ).bA (cD.dD (fun _:Fin m=>dP))
def iZ {v m} (φ:cY v m):=join (gL v m) (fu φ)
def ap {v m}:dt v m→ Z5 (eR v m)
 | .inl (i,a)=>(d7 a).map (fun b=>(i,b))
 | .inr _=>none
def c4 (assignment:Fin v→ Z4) (literal:Fin v×Z4):Z4:=
 if literal.2 then assignment literal.1 else !(assignment literal.1)
def m6 {v m} (φ:cY v m) (α:Fin v→ Z4):Prop:=
 ∀ c,iB (c4 α (φ c 0)) (c4 α (φ c 1)) (c4 α (φ c 2))=true
end ae.bF
namespace ae.bF
open a0 cD cE dg
open cE.Tag
lemma ov {v m} (a:eR v m):gL v m (.inl a)=cD.dD (fun _=>@cE.aO (m*3)) a:=
 bT.left.ll _ a
lemma ow {v m} (a:hW m):gL v m (.inr a)=fun _=>none:=
 bT.left.kq _ _ rfl
lemma m4 {v m} (φ:cY v m) (a:hW m):
  fu φ (cQ φ a)=cD.dD (fun _=>dP) a:=(eA φ).ll _ a
lemma rC {v m} (φ:cY v m) (c:Fin m) (j:Fin 3):
  ap (.inl (eG φ c j))=some (eG φ c j):=by
 rcases e:φ c j with ⟨i,b⟩
 cases b<;>simp [eG,e,ap,kr,d7]
lemma yD {v m} (φ:cY v m) (a:eR v m) (h:ap (.inl a)=none):
  (eA φ).get (.inl a)=none:=by
 cases q:(eA φ).get (.inl a) with
 | none=>rfl
 | some z=>
  have eq:cQ φ z=.inl a:=(eA φ).put_get _ _ q
  cases e:er z.2 with
  | none=>simp [cQ,e] at eq
  | some j=>
   have aP:eG φ z.1 j=a:=by simpa [cQ,e] using eq
   rw [←aP,rC] at h
   cases h
lemma BQ {v m} (φ:cY v m):sk (gL v m) (fu φ) ap:=by
 constructor
 ·rintro (⟨i,r⟩ | r) a hr ⟨l,j⟩
  ·cases e:d7 r with
   | none=>simp [ap,e] at hr
   | some b=>
    have eq:(i,b)=a:=Option.some.inj (by simpa [ap,e] using hr)
    subst a
    rw [ov]
    by_cases il:i=l
    ·subst l;simpa [cD.dD] using sy r b e j
    ·simp [cD.dD,il,Ne.symm il]
  ·cases hr
 ·rintro (r | r) hr
  ·right
   have h:=(eA φ).kq (cD.dD (fun _:Fin m=>dP)) _ (yD φ r hr)
   intro b;rw [show fu φ (.inl r)=_ from h]
   rfl
  ·left;intro a;rw [ow];rfl
def qx {v m} (s:dt v m→ Fin 3):Prop:=
 ∀ i:Fin v,∃ b:Z4,∀ j:Fin (m*3+1),s (.inl (i,pos,j))=cC b∧s (.inl (i,aY,j))=cC (!b)
lemma ru {v m} (f:dt v m→ eR v m→ Fin 3):
  b8 (gL v m) f↔∀ i:Fin v,b8 (@cE.aO (m*3)) (fun a b=>f (.inl (i,a)) (i,b)):=by
 rw [gL,bT.qd,qa];rfl
lemma xT {v m} (s:dt v m→ Fin 3):
  (∃ f,b8 (gL v m) f∧∀ r a,ap r=some a→ f r a=s r)↔qx s:=by
 constructor
 ·rintro ⟨f,cf,eq⟩ i
  apply (sA (fun a=>s (.inl (i,a)))).mp
  exact ⟨_,(ru f).mp cf i,fun r a h=>eq (.inl (i,r)) (i,a) (by simp [ap,h])⟩
 ·intro h
  have c9 (i:Fin v):=(sA (fun a=>s (.inl (i,a)))).mpr (h i)
  choose f cf eq using c9
  let F:dt v m→ eR v m→ Fin 3:=Sum.elim (fun r c=>f r.1 r.2 c.2) (fun _ _=>0)
  refine ⟨F,(ru F).mpr cf,?_⟩
  rintro (⟨i,r⟩ | r) a hr
  ·cases e:d7 r with
   | none=>simp [ap,e] at hr
   | some b=>
    have aP:(i,b)=a:=Option.some.inj (by simpa [ap,e] using hr)
    subst a;exact eq i r b e
  ·cases hr
def oT {v m} (φ:cY v m) (s:dt v m→ Fin 3):Prop:=
 ∀ c,∃ g,b8 dP g∧lL dP er (fun r=>s (cQ φ (c,r))) g
lemma sX {v m} (φ:cY v m) (f:dt v m→ Fin m×Fin 6→ Fin 3):
  b8 (fu φ) f↔∀ c:Fin m,b8 dP (fun r a=>f (cQ φ (c,r)) (c,a)):=by
 rw [fu,bT.qd,qa];rfl
lemma Ag {v m} (φ:cY v m) (s:dt v m→ Fin 3):
  (∃ g,b8 (fu φ) g∧lL (fu φ) ap s g)↔oT φ s:=by
 constructor
 ·rintro ⟨f,cf,av⟩ c
  refine ⟨_,(sX φ f).mp cf c,?_⟩
  intro r j h b hb
  have eq:=(jz r j).mp h
  subst r
  apply av _ (eG φ c j) (by rw [oX,rC]) (c,b)
  rw [m4];simpa [cD.dD] using hb
 ·intro h
  choose f cf av using h
  let F:=(eA φ).cA (fun (r:hW m) (a:Fin m×Fin 6)=>f r.1 r.2 a.2)
  have atRow (z:hW m):F (cQ φ z)=fun a=>f z.1 z.2 a.2:=(eA φ).wB _ z
  refine ⟨F,(sX φ F).mpr (fun c=>by simpa only [atRow] using cf c),?_⟩
  intro r a hp ⟨d,b⟩ hb
  cases q:(eA φ).get r with
  | none=>
   have empty:=(eA φ).kq (cD.dD (fun _:Fin m=>dP)) r q
   change ((fu φ r) (d,b)).isSome=true at hb
   rw [show fu φ r=_ from empty] at hb
   cases hb
  | some z=>
   obtain ⟨c,i⟩:=z
   have eq:cQ φ (c,i)=r:=(eA φ).put_get _ _ q
   subst r
   rw [m4] at hb
   by_cases cd:c=d
   ·subst d
    have iG:(dP i b).isSome:=by simpa [cD.dD] using hb
    cases e:er i with
    | none=>simp [cQ,e,ap] at hp
    | some j=>
     rw [atRow]
     exact av c i j e b iG
   ·simp [cD.dD,cd] at hb
lemma uj {v m} (φ:cY v m):
  dc (iZ φ)↔∃ s,qx s∧oT φ s:=by
 rw [iZ,xI _ _ _ (BQ φ)]
 exact exists_congr (fun s=>and_congr (xT s) (Ag φ s))
end ae.bF
namespace ae.bF
open a0 cD cE dg OMA.S_mo_267038
open cE.Tag
lemma nx {v m} (φ:cY v m) (s:dt v m→ Fin 3) (α:Fin v→ Z4)
  (h:∀ i j,s (.inl (i,pos,j))=cC (α i)∧s (.inl (i,aY,j))=cC (!(α i)))
  (c:Fin m) (j:Fin 3):s (cQ φ (c,lj j))=cC (c4 α (φ c j)):=by
 rw [oX]
 rcases e:φ c j with ⟨i,b⟩
 cases b
 ·simpa [eG,e,kr,c4] using (h i (d5 c j)).2
 ·simpa [eG,e,kr,c4] using (h i (d5 c j)).1
lemma qi {v m} (φ:cY v m) (s:dt v m→ Fin 3) (α:Fin v→ Z4)
  (h:∀ i j,s (.inl (i,pos,j))=cC (α i)∧s (.inl (i,aY,j))=cC (!(α i))):
  oT φ s↔m6 φ α:=by
 apply forall_congr'
 intro c
 exact vS _ _ _ _ (nx φ s α h c 0) (nx φ s α h c 1) (nx φ s α h c 2)
def tZ {v m} (α:Fin v→ Z4):dt v m→ Fin 3
 | .inl (i,pos,_)=>cC (α i)
 | .inl (i,aY,_)=>cC (!(α i))
 | _=>0
lemma ui {v m} (φ:cY v m):dc (iZ φ)↔∃ α,m6 φ α:=by
 rw [uj]
 constructor
 ·rintro ⟨s,control,ak⟩
  choose α vals using control
  exact ⟨α,(qi φ s α vals).mp ak⟩
 ·rintro ⟨α,h⟩
  let s:dt v m→ Fin 3:=tZ α
  have vals (i:Fin v) (j:Fin (m*3+1)):s (.inl (i,pos,j))=cC (α i)∧s (.inl (i,aY,j))=cC (!(α i)):=⟨rfl,rfl⟩
  exact ⟨s,fun i=>⟨α i,vals i⟩,(qi φ s α vals).mpr h⟩
lemma pY {v m} (φ:cY v m):cI (iZ φ) 0:=by
 have hl:cI (gL v m) 0:=
  bT.left.sx _ (pX _ 0 (fun _=>zR _))
 have hr:cI (fu φ) 0:=
  (eA φ).sx _ (pX _ 0 (fun _=>qy))
 apply xH _ _ hl hr
 intro r
 cases q:(eA φ).get r with
 | none=>
  have empty:fu φ r=fun _=>none:=(eA φ).kq _ _ q
  simpa [empty,aE,ck] using (hl.1 r).2
 | some z=>
  obtain ⟨c,i⟩:=z
  have eq:cQ φ (c,i)=r:=(eA φ).put_get _ _ q
  subst r
  rw [m4,kC,bT.kW]
  cases e:er i with
  | none=>
   have p:cQ φ (c,i)=.inr (c,i):=by simp [cQ,e]
   rw [p,ow]
   simpa [aE,ck] using (qy.1 i).2
  | some j=>
   have aP:=(jz _ _).mp e
   subst i
   rw [oX,ov,kC,bT.kW,vR]
   have dl:d7 (eG φ c j).2=some (eG φ c j).2:=by
    rcases e:φ c j with ⟨a,b⟩
    cases b<;>simp [eG,e,kr,d7]
   rw [zQ _ _ dl]
def es (v m:ℕ):eR v m≃ Fin (v*(4*(m*3+1))):=
 ((Equiv.refl (Fin v)).prodCongr (oN (m*3))).trans finProdFinEquiv
def gR (v m:ℕ):dt v m≃ Fin (v*(4*(m*3+1))+m*9):=
 ((es v m).sumCongr finProdFinEquiv).trans finSumFinEquiv
def kH (v m:ℕ):(eR v m⊕ (Fin m×Fin 6))≃ Fin (v*(4*(m*3+1))+m*6):=
 ((es v m).sumCongr finProdFinEquiv).trans finSumFinEquiv
def oc {v m} (φ:cY v m):=
 (kM (f3 (gR v m).symm (kH v m).symm (iZ φ)))
lemma w8 {v m} (φ:cY v m):Recognition (oc φ)↔∃ α,m6 φ α:=by
 rw [oc,Bp _ (o6 _ _ _ _ (pY φ)),o5,ui]
end ae.bF
namespace ae.bF
open OMA.S_mo_267038
abbrev fe:=ℕ×Z4
abbrev a6:=fe×fe×fe
def gA (σ:ℕ→ Z4) (l:fe):Z4:=if l.2 then σ l.1 else !(σ l.1)
def gK (ts:Z9 a6):ℕ:=ts.foldr (fun t n=>max t.1.1 (max t.2.1.1 (max t.2.2.1 n))) 0
lemma p0 {ts:Z9 a6} {t:a6} (h:t∈ts):
  t.1.1≤ gK ts∧t.2.1.1≤ gK ts∧t.2.2.1≤ gK ts:=by
 induction ts with
 | nil=>cases h
 | cons a ts ih=>
  change _≤ max _ (max _ (max _ _))∧_≤ max _ (max _ (max _ _))∧_≤ max _ (max _ (max _ _))
  rcases List.mem_cons.mp h with rfl | mem
  ·omega
  ·obtain ⟨h₁,h₂,h₃⟩:=ih mem
   unfold gK at h₁ h₂ h₃
   omega
def j3 (ts:Z9 a6):cY (gK ts+1) ts.length:=fun c=>
 let q:=ts.get c
 let make (l:fe):Fin (gK ts+1)×Z4:=(Fin.ofNat _ l.1,l.2)
 ![make q.1,make q.2.1,make q.2.2]
lemma oa (σ:ℕ→ Z4) (n:ℕ) (l:fe) (h:l.1≤ n):
  c4 (fun i:Fin (n+1)=>σ i.val) (Fin.ofNat (n+1) l.1,l.2)=gA σ l:=by
 simp [c4,gA,Fin.ofNat,Nat.mod_eq_of_lt (by omega:l.1< n+1)]
end ae.bF
namespace ae.bF
open OMA.S_mo_267038
def kd (σ:ℕ→ Z4) (u:a6):=
 dg.iB (gA σ u.1) (gA σ u.2.1) (gA σ u.2.2)=true
def mF (us:Z9 a6):=oc (j3 us)
lemma tz (us:Z9 a6) (σ:ℕ→ Z4):
  m6 (j3 us) (fun i=>σ i.val)↔∀ u∈us,kd σ u:=by
 have h6 (c:Fin us.length):
   dg.iB (c4 (fun i=>σ i.val) (j3 us c 0))
    (c4 (fun i=>σ i.val) (j3 us c 1))
    (c4 (fun i=>σ i.val) (j3 us c 2))=true↔kd σ (us.get c):=by
  obtain ⟨h₁,h₂,h₃⟩:=p0 (us.get_mem c)
  let u:=us.get c
  let v (l:fe):=c4 (fun i:Fin (gK us+1)=>σ i.val) (Fin.ofNat _ l.1,l.2)
  change dg.iB (v u.1) (v u.2.1) (v u.2.2)=true↔_
  rw [show v u.1=gA σ u.1 from oa _ _ _ h₁,
   show v u.2.1=gA σ u.2.1 from oa _ _ _ h₂,
   show v u.2.2=gA σ u.2.2 from oa _ _ _ h₃]
  rfl
 constructor
 ·intro h u hu
  obtain ⟨c,rfl⟩:=List.mem_iff_get.mp hu
  exact (h6 c).mp (h c)
 ·exact fun h c=>(h6 c).mpr (h _ (us.get_mem c))
lemma yy (us:Z9 a6):
  Recognition (mF us)↔∃ σ,∀ u∈us,kd σ u:=by
 rw [mF,w8]
 constructor
 ·rintro ⟨α,h⟩
  let σ (i:ℕ):=α (Fin.ofNat _ i)
  have e:(fun i:Fin (gK us+1)=>σ i.val)=α:=by
   funext i
   apply congrArg α
   exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact ⟨σ,(tz us σ).mp (e ▸ h)⟩
 ·rintro ⟨σ,h⟩
  exact ⟨_,(tz us σ).mpr h⟩
end ae.bF
namespace ae.bh
open a0 (aB hO)
structure c5 (D:Type) where
 height:D→ℕ
 cW:D→ℕ
 bP:D→ℕ→ℕ→ b0
def c5.aM {D:Type} (g:c5 D) (d:D):aB (Fin (g.height d)) (Fin (g.cW d)):=
 fun i j=>g.bP d i.val j.val
def m5 {D} (g:c5 D) (d:D) (i:ℕ):=
 (List.finRange (g.cW d)).countP (fun j=>(g.bP d i j.val).isSome)
def lT {D} (g:c5 D) (d:D) (j:ℕ):=
 (List.finRange (g.height d)).countP (fun i=>(g.bP d i.val j).isSome)
lemma qA {n:ℕ} (r:Fin n→ b0):
  (List.finRange n).countP (fun i=>(r i).isSome)=a0.aE r:=by
 classical
 rw [List.countP_eq_length_filter]
 let xs:=(List.finRange n).filter fun i=>(r i).isSome
 have nd:xs.Nodup:=(List.nodup_finRange n).filter _
 have seen:xs.toFinset=a0.ck r:=by ext i;simp [xs,a0.ck]
 change xs.length=(a0.ck r).card
 rw [←seen,List.toFinset_card_of_nodup nd]
def dQ (a b aE:ℕ):b0:=if b=a∧aE<3 then some none else none
def j5 {D:Type} (g:c5 D):c5 D where
 height d:=g.height d+g.cW d
 cW d:=g.height d+g.cW d
 bP d u v:=
  if u< g.height d then
   if v< g.cW d then g.bP d u v else dQ u (v-g.cW d) (m5 g d u)
  else if v< g.cW d then dQ (u-g.height d) v (lT g d (u-g.height d))
   else g.bP d (v-g.cW d) (u-g.height d)
lemma qF {n:ℕ} (a b:Fin n) (k:ℕ):dQ a.val b.val k=a0.dm a k b:=by
 simp only [dQ,a0.dm,Fin.ext_iff]
lemma og {D:Type} (g:c5 D) (d:D):
  (j5 g).aM d=hO (g.aM d):=by
 let m:=g.height d
 let n:=g.cW d
 let bI:(Fin n⊕ Fin m)≃ Fin (m+n):=finSumFinEquiv.trans (finCongr (Nat.add_comm m n)).symm
 have atPair (a:Fin m⊕ Fin n) (b:Fin n⊕ Fin m):
   hO (g.aM d) (finSumFinEquiv a) (bI b)=a0.dd (g.aM d) a b:=by
  simp only [hO,a0.f3,Equiv.symm_apply_apply,bI,Equiv.trans_apply,Equiv.apply_symm_apply]
 funext i j
 obtain ⟨a,rfl⟩:=(finSumFinEquiv:(Fin m⊕ Fin n)≃_).surjective i
 obtain ⟨b,rfl⟩:=bI.surjective j
 rw [atPair]
 cases a with
 | inl a=>cases b with
  | inl b=>
   change (if a.val< m then (if b.val< n then _ else _) else _)=_
   rw [if_pos a.isLt,if_pos b.isLt]
   rfl
  | inr b=>
   change (if a.val< m then (if n+b.val< n then _ else _) else _)=_
   rw [if_pos a.isLt,if_neg (by omega:¬n+b.val< n)]
   change dQ a.val (n+b.val-n) (m5 g d a.val)=a0.dm a (a0.aE (g.aM d a)) b
   rw [Nat.add_sub_cancel_left,show m5 g d a.val=a0.aE (g.aM d a) from qA _,qF]
 | inr a=>cases b with
  | inl b=>
   change (if m+a.val< m then _ else (if b.val< n then _ else _))=_
   rw [if_neg (by omega:¬m+a.val< m),if_pos b.isLt]
   change dQ (m+a.val-m) b.val (lT g d (m+a.val-m))=a0.dm a (a0.aE fun i=>g.aM d i a) b
   rw [Nat.add_sub_cancel_left,show lT g d a.val=a0.aE (fun i=>g.aM d i a) from qA _,qF]
  | inr b=>
   change (if m+a.val< m then _ else (if n+b.val< n then _ else _))=_
   rw [if_neg (by omega:¬m+a.val< m),if_neg (by omega:¬n+b.val< n)]
   change g.bP d (n+b.val-n) (m+a.val-m)=g.bP d b.val a.val
   simp
def jQ {D:Type} (g:c5 D):=j5 (j5 (j5 g))
lemma vk {D:Type} (g:c5 D) (d:D):
  (jQ g).aM d=a0.cK (g.aM d):=by
 unfold jQ
 rw [og,og,og]
 rfl
end ae.bh
end
section
namespace ae.ca
open Turing
open aA bj aT
open aX (aq bE)
structure a3 where
 n:ℕ
 aM:aF n→ b0
def input (d:a3):=pu d.aM
def pR (d:a3) (i k:ℕ):=d.n+1+3*i+k
def field (d:a3) (i k:ℕ):=(input d)[pR d i k]?.getD false
def ce (d:a3) (i:ℕ):=field d i 1||field d i 2
lemma zw (n:ℕ) (xs:Z9 Z4):
  aC.runFrom k9 true (List.replicate n true++false::xs)=cR n:=by
 induction n with
 | zero=>exact sp xs
 | succ n ih=>rw [List.replicate_succ,List.cons_append];exact congrArg (()::·) ih
def eh:aj input a3.n:=by
 apply gb
 refine aq (dh.dB input (aC.c2 k9)) (fun d=>?_)
 exact zw _ _
def gD {C A:Type} {e:C→ Z9 A} {s:C→ a3} (S:Z2 e input s):
  aj e (fun c=>(s c).n):=by
 let bD:=aX.fS S eh
 exact Classical.choice bD
def kN {C A:Type} [Z1 A] {e:C→ Z9 A} {s:C→ a3} {i:C→ℕ}
  (S:Z2 e input s) (I:aj e i) (k:ℕ):bC e (fun c=>field (s c) (i c) k):=by
 let W:Z2 e id (fun c=>input (s c)):={S with outputsFun:=S.outputsFun}
 let index:=add (add (succ (gD S)) (mul (bq e 3) I)) (bq e k)
 exact fz.cT W index
def kZ:cc.kA input ce where
 cw S I:=d3 (kN S I 1) (kN S I 2)
lemma w4 {A:Type} (xs:Z9 A) (cG:A→ Z9 Z4) (len:∀ a,(cG a).length=3)
  (i:Fin xs.length) (k:Fin 3):(xs.flatMap cG)[3*i.val+k.val]?=(cG (xs.get i))[k.val]?:=by
 induction xs with
 | nil=>exact Fin.elim0 i
 | cons x xs ih=>
  refine Fin.cases ?_ (fun j=>?_) i
  ·change (cG x++xs.flatMap cG)[3*0+k.val]?=_
   simp only [Nat.mul_zero,Nat.zero_add]
   exact List.getElem?_append_left (by rw [len];exact k.isLt)
  ·change (cG x++xs.flatMap cG)[3*(j.val+1)+k.val]?=_
   rw [List.getElem?_append_right (by rw [len];omega),len]
   rw [show 3*(j.val+1)+k.val-3=3*j.val+k.val by omega]
   exact ih j
def fo (d:a3) (i:Fin (d.n*d.n)):aF d.n:=finProdFinEquiv.symm i
lemma y2 (n:ℕ):(gw n).length=n*n:=by simp [gw]
lemma n6 (d:a3) (i:Fin (d.n*d.n)) (k:Fin 3):
  field d i.val k.val=((fL (d.aM (fo d i)))[k.val]?).getD false:=by
 unfold field input pu pR
 have cz:(List.replicate d.n true).length≤ d.n+1+3*i.val+k.val:=by simp;omega
 rw [List.getElem?_append_right cz,List.length_replicate]
 rw [show d.n+1+3*i.val+k.val-d.n=(3*i.val+k.val)+1 by omega]
 change (((gw d.n).flatMap (fun e=>fL (d.aM e)))[3*i.val+k.val]?).getD false=_
 let j:Fin (gw d.n).length:=⟨i.val,by rw [y2];exact i.isLt⟩
 have eq:=w4 (gw d.n) (fun e=>fL (d.aM e)) (fun e=>Bd _) j k
 have data:(gw d.n).get j=fo d i:=by simp [gw,List.get_eq_getElem,j,fo]
 rw [data] at eq
 exact congrArg (fun a:Z5 Z4=>a.getD false) eq
def iG (d:a3) (i:ℕ):=field d i 0
def i7 (d:a3) (i:ℕ):=if field d i 1 then (if field d i 2 then 2 else 1) else 0
lemma n3 (d:a3) (i:Fin (d.n*d.n)):
  iG d i.val=(d.aM (fo d i)).isSome∧ce d i.val=(d.aM (fo d i)).join.isSome∧
   i7 d i.val=(gI d.aM (fo d i)).val:=by
 unfold iG ce i7 gI
 have zero:=n6 d i 0
 have one:=n6 d i 1
 have two:=n6 d i 2
 change field d i.val 0=((fL (d.aM (fo d i)))[0]?).getD false at zero
 change field d i.val 1=((fL (d.aM (fo d i)))[1]?).getD false at one
 change field d i.val 2=((fL (d.aM (fo d i)))[2]?).getD false at two
 rw [zero,one,two]
 rcases d.aM (fo d i) with _ | (_ | c)
 ·decide
 ·decide
 ·fin_cases c<;>decide
end ae.ca
namespace ae.ca
open Turing aA bj aT
def cr (d:a3):=fF d.aM
def dn (d:a3):=mx (cr d) (mC d.aM)
def cK (d:a3):=nN (cr d) (mC d.aM)
def cg (d:a3):=d.n+(cr d).length*3
def fX (d:a3):=(cr d).length
def fv (d:a3):=cg d+cg d
def hD (d:a3) (k:ℕ):=cc.nth (ce d) (d.n*d.n) k
lemma rB (d:a3):(cr d).map (fun e=>(finProdFinEquiv e).val)=
  cc.cO (ce d) (d.n*d.n):=by
 have aux (js:Z9 (Fin (d.n*d.n))):
   ((js.map (fo d)).filter (fun e=>(d.aM e).join.isSome)).map (fun e=>(finProdFinEquiv e).val)=
   (js.map Fin.val).filter (ce d):=by
  induction js with
  | nil=>rfl
  | cons i js ih=>
   have ev:finProdFinEquiv (fo d i)=i:=Equiv.apply_symm_apply _ _
   have eq:=(n3 d i).2.1
   cases h:ce d i<;>simp only [List.map_cons,List.filter_cons,←eq,h,Bool.false_eq_true,if_false,if_true,ev,ih]
 have vals:(List.finRange (d.n*d.n)).map Fin.val=List.range (d.n*d.n):=by
  apply List.ext_getElem
  ·simp
  ·intro i hi hj;simp
 rw [cc.cO,←vals]
 exact aux _
lemma y8 (d:a3):cc.count (ce d) (d.n*d.n)=fX d:=by
 simpa only [cc.count,fX,List.length_map] using (congrArg List.length (rB d)).symm
lemma zf (d:a3) (i:Fin (cr d).length):
  hD d i.val=(finProdFinEquiv ((cr d).get i)).val:=by
 rw [hD,cc.nth,←rB,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
 rfl
lemma qK (d:a3) (s:↥(cr d).toFinset):
  hD d (dn d s).val=(finProdFinEquiv s.val).val:=by
 rw [zf]
 have eq:=(dn d).symm_apply_apply s
 exact congrArg (fun v:↥(cr d).toFinset=>(finProdFinEquiv v.val).val) eq
def r5 {C A:Type} [Z1 A] {e:C→ Z9 A} {s:C→ a3}
  (S:Z2 e input s):aj e (fun c=>fX (s c)):=by
 let b:=mul (gD S) (gD S)
 let M:=cc.mY kZ S b
 have eq:(fun c=>cc.count (ce (s c)) ((s c).n*(s c).n))=(fun c=>fX (s c)):=
  funext fun c=>y8 (s c)
 exact eq ▸ M
def m9 {C A:Type} [Z1 A] {e:C→ Z9 A} {s:C→ a3}
  (S:Z2 e input s):aj e (fun c=>cg (s c)):=
 add (gD S) (mul (r5 S) (bq e 3))
def BA {C A:Type} [Z1 A] {e:C→ Z9 A} {s:C→ a3}
  (S:Z2 e input s):aj e (fun c=>fv (s c)):=
 add (m9 S) (m9 S)
def oU {C A:Type} [Z1 A] {e:C→ Z9 A} {s:C→ a3} {k:C→ℕ}
  (S:Z2 e input s) (K:aj e k):aj e (fun c=>hD (s c) (k c)):=
 cc.s9 kZ S (mul (gD S) (gD S)) K
lemma l0 (d:a3) (i:Fin d.n):(cK d (.inl i)).val=i.val:=rfl
lemma jp (d:a3) (s:↥(cr d).toFinset) (k:Fin 3):
  (cK d (.inr (s,k))).val=d.n+(k.val+3*(dn d s).val):=rfl
def iF (d:a3) (u:ℕ):=(u-d.n)/3
def ap (d:a3) (u:ℕ):=(u-d.n)%3
def ja (d:a3) (u:ℕ):=hD d (iF d u)
lemma oV (d:a3) (s:↥(cr d).toFinset) (k:Fin 3):
  iF d (cK d (.inr (s,k))).val=(dn d s).val:=by
 rw [iF,jp];omega
lemma mT (d:a3) (s:↥(cr d).toFinset) (k:Fin 3):
  ap d (cK d (.inr (s,k))).val=k.val:=by
 rw [ap,jp];omega
lemma sd (d:a3) (s:↥(cr d).toFinset) (k:Fin 3):
  ja d (cK d (.inr (s,k))).val/d.n=s.val.1.val∧
  ja d (cK d (.inr (s,k))).val%d.n=s.val.2.val:=by
 rw [ja,oV,qK]
 have h:=finProdFinEquiv.symm_apply_apply s.val
 exact ⟨congrArg (fun p:aF d.n=>p.1.val) h,congrArg (fun p:aF d.n=>p.2.val) h⟩
end ae.ca
namespace ae.ca
def fZ (d:a3) (u v:ℕ):Z4:=
 if u< d.n then
  if v< d.n then iG d (v+d.n*u) && !ce d (v+d.n*u)
  else decide (u=ja d v/d.n∧ap d v=0)
 else if v< d.n then decide (v=ja d u%d.n∧ap d u=0)
  else decide (iF d u=iF d v∧¬(ap d u=0∧ap d v=0))
def fI (d:a3) (u v:ℕ):Z4:=
 if u< cg d then
  if v< cg d then false else fZ d u (v-cg d)
 else if v< cg d then fZ d v (u-cg d) else false
lemma wZ (d:a3) (i j:Fin d.n):
  (iG d (j.val+d.n*i.val) && !ce d (j.val+d.n*i.val))=true↔
   (i,j)∈eN d.aM∧(i,j)∉(cr d).toFinset:=by
 have h:=n3 d (finProdFinEquiv (i,j))
 simp only [fo,Equiv.symm_apply_apply] at h
 have pres:iG d (j.val+d.n*i.val)=(d.aM (i,j)).isSome:=h.1
 have dl:ce d (j.val+d.n*i.val)=(d.aM (i,j)).join.isSome:=h.2.1
 rw [pres,dl]
 rw [cr,mn]
 simp [eN]
lemma yU (d:a3) (u v:aQ (cr d).toFinset):
  fZ d (cK d u).val (cK d v).val=true↔cU (eN d.aM) (cr d).toFinset u v:=by
 have outside (s:↥(cr d).toFinset) (k:Fin 3):¬ (cK d (.inr (s,k))).val< d.n:=by rw [jp];omega
 cases u with
 | inl i=>cases v with
  | inl j=>
   rw [fZ,l0,l0,if_pos i.isLt,if_pos j.isLt]
   exact wZ d i j
  | inr p=>
   obtain ⟨s,k⟩:=p
   rw [fZ,l0,if_pos i.isLt,if_neg (outside _ _),(sd d s k).1,mT,decide_eq_true_eq]
   change (i.val=s.val.1.val∧k.val=0)↔i=s.val.1∧k=0
   simp only [Fin.ext_iff]
   rfl
 | inr p=>
  obtain ⟨s,k⟩:=p
  cases v with
  | inl j=>
   rw [fZ,l0,if_neg (outside _ _),if_pos j.isLt,(sd d s k).2,mT,decide_eq_true_eq]
   change (j.val=s.val.2.val∧k.val=0)↔j=s.val.2∧k=0
   simp only [Fin.ext_iff]
   rfl
  | inr q=>
   obtain ⟨t,l⟩:=q
   rw [fZ,if_neg (outside _ _),if_neg (outside _ _),oV,oV,mT,mT,decide_eq_true_eq]
   change ((dn d s).val=(dn d t).val∧¬(k.val=0∧l.val=0))↔s=t∧¬(k=0∧l=0)
   have st:(dn d s).val=(dn d t).val↔s=t:=Fin.ext_iff.symm.trans (dn d).apply_eq_iff_eq
   rw [st]
   simp only [Fin.ext_iff]
   rfl
def om (d:a3) (i j:Fin (cg d)):=
 decide (cU (eN d.aM) (cr d).toFinset ((cK d).symm i) ((cK d).symm j))
lemma rA (d:a3) (a b:Fin (cg d)):fZ d a.val b.val=om d a b:=by
 obtain ⟨u,rfl⟩:=(cK d).surjective a
 obtain ⟨v,rfl⟩:=(cK d).surjective b
 apply Bool.eq_iff_iff.mpr
 simp only [om,Equiv.symm_apply_apply,decide_eq_true_eq]
 exact yU _ _ _
lemma zN (d:a3) (u v:Fin (fv d)):
  fI d u.val v.val=kL (om d) u v:=by
 obtain ⟨a,rfl⟩:=finSumFinEquiv.surjective u
 obtain ⟨b,rfl⟩:=finSumFinEquiv.surjective v
 unfold kL
 rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
 cases a with
 | inl i=>cases b with
  | inl j=>
   change fI d i.val j.val=_
   simp [fI,i.isLt,j.isLt]
  | inr j=>
   change fI d i.val (cg d+j.val)=_
   simp [fI,i.isLt,rA]
 | inr i=>cases b with
  | inl j=>
   change fI d (cg d+i.val) j.val=_
   simp [fI,j.isLt,rA]
  | inr j=>
   change fI d (cg d+i.val) (cg d+j.val)=_
   simp [fI]
end ae.ca
namespace ae.ca
open Turing bj aA aT
open aX (aq)
def jL {C A:Type} [Z1 A] {e:C→ Z9 A} {p q r:C→ Z4}
  (P:bC e p) (Q:bC e q) (R:bC e r):bC e (fun c=>if p c then q c else r c):=by
 refine aq (d3 (bU P Q) (bU (e5 P) R)) (fun c=>?_)
 change [(p c && q c)||(!p c && r c)]=[if p c then q c else r c]
 cases p c<;>simp
section
variable {C A:Type} [Z1 A] {e:C→ Z9 A} {s:C→ a3} {i j:C→ℕ}
def mX (S:Z2 e input s) (I:aj e i):
  aj e (fun c=>iF (s c) (i c)):=
 div (sub I (gD S)) (bq e 3)
def si (S:Z2 e input s) (I:aj e i):
  aj e (fun c=>ap (s c) (i c)):=
 mod (sub I (gD S)) (bq e 3)
def u0 (S:Z2 e input s) (I:aj e i):
  aj e (fun c=>i7 (s c) (i c)):=
 branch (kN S I 1) (branch (kN S I 2) (bq e 2) (bq e 1)) (bq e 0)
def rZ (S:Z2 e input s) (I:aj e i) (J:aj e j):
  bC e (fun c=>fZ (s c) (i c) (j c)):=by
 let n:=gD S
 let loc:=add J (mul n I)
 let free:=bU (kN S loc 0) (e5 (kZ.cw S loc))
 let cV:=div (oU S (mX S J)) n
 let bI:=mod (oU S (mX S I)) n
 let zero:=bq e 0
 let zI:=bu (si S I) zero
 let zJ:=bu (si S J) zero
 let aP:=bu (mX S I) (mX S J)
 let left:=bU (bu I cV) zJ
 let right:=bU (bu J bI) zI
 let internal:=bU aP (e5 (bU zI zJ))
 let pcb:=jL (lt I n) (jL (lt J n) free left) (jL (lt J n) right internal)
 refine aq pcb (fun c=>?_)
 change [if decide (i c<(s c).n) then (if decide (j c<(s c).n) then iG (s c) (j c+(s c).n*i c) && !ce (s c) (j c+(s c).n*i c)
  else decide (i c=ja (s c) (j c)/(s c).n) && decide (ap (s c) (j c)=0)) else
  (if decide (j c<(s c).n) then decide (j c=ja (s c) (i c)%(s c).n) && decide (ap (s c) (i c)=0)
  else decide (iF (s c) (i c)=iF (s c) (j c)) && !(decide (ap (s c) (i c)=0) && decide (ap (s c) (j c)=0)))]=_
 simp [fZ]
def tL (S:Z2 e input s) (I:aj e i) (J:aj e j):
  bC e (fun c=>fI (s c) (i c) (j c)):=by
 let n:=m9 S
 let off:bC e (fun _=>false):=constant e [false]
 let lr:=rZ S I (sub J n)
 let rl:=rZ S J (sub I n)
 let M:=jL (lt I n) (jL (lt J n) off lr) (jL (lt J n) rl off)
 refine aq M (fun c=>?_)
 change [if decide (i c< cg (s c)) then (if decide (j c< cg (s c)) then false else fZ (s c) (i c) (j c-cg (s c)))
  else (if decide (j c< cg (s c)) then fZ (s c) (j c) (i c-cg (s c)) else false)]=_
 simp [fI]
end
end ae.ca
namespace ae.ca
open Turing bj aA aT
open aX (aq)
def m3 (d:a3) (i:Fin (fX d)):Fin 4→ Fin (fv d):=
 let s:=(dn d).symm i
 cL (fE (cg d)) (fW (cK d) s (gI d.aM s.val))
def hH (d:a3) (i:ℕ) (j:Fin 4):=
 let c:=i7 d (hD d i)
 if j=1 then (c+1)%3 else if j=2 then (c+2)%3 else c
def ka (d:a3) (i:ℕ) (j:Fin 4):=
 (if j=0∨j=2 then cg d else 0)+(d.n+(hH d i j+3*i))
lemma u2 (d:a3) (i:Fin (fX d)):
  i7 d (hD d i.val)=(gI d.aM ((dn d).symm i).val).val:=by
 let s:=(dn d).symm i
 have eq:dn d s=i:=(dn d).apply_symm_apply _
 have h:=(n3 d (finProdFinEquiv s.val)).2.2
 change i7 d (hD d i.val)=_
 rw [←eq,qK]
 simpa only [fo,Equiv.symm_apply_apply] using h
lemma z3 (d:a3) (i:Fin (fX d)) (j:Fin 4):
  (m3 d i j).val=ka d i.val j:=by
 let s:=(dn d).symm i
 let c:=gI d.aM s.val
 have eq:dn d s=i:=(dn d).apply_symm_apply _
 have bI:i7 d (hD d i.val)=c.val:=u2 d i
 fin_cases j
 ·change cg d+(cK d (.inr (s,c))).val=_
  rw [jp,eq]
  simp [ka,hH,bI]
 ·change (cK d (.inr (s,c+1))).val=_
  rw [jp,eq]
  simp [ka,hH,bI,Fin.add_def]
 ·change cg d+(cK d (.inr (s,c+2))).val=_
  rw [jp,eq]
  simp [ka,hH,bI,Fin.add_def]
 ·change (cK d (.inr (s,c))).val=_
  rw [jp,eq]
  simp [ka,hH,bI]
def oq {C A:Type} [Z1 A] {e:C→ Z9 A} {s:C→ a3} {k:C→ℕ}
  (S:Z2 e input s) (K:aj e k) (j:Fin 4):
  aj e (fun q=>ka (s q) (k q) j):=by
 let z:=bq e 0
 let three:=bq e 3
 let c:=u0 S (oU S K)
 let ap:aj e (fun q=>hH (s q) (k q) j):=by
  by_cases h:j=1
  ·simpa only [hH,if_pos h] using mod (succ c) three
  ·by_cases h':j=2
   ·simpa only [hH,if_neg h,if_pos h'] using mod (add c (bq e 2)) three
   ·simpa only [hH,if_neg h,if_neg h'] using c
 let g9:aj e (fun q=>if j=0∨j=2 then cg (s q) else 0):=by
  by_cases h:j=0∨j=2
  ·simpa only [if_pos h] using m9 S
  ·simpa only [if_neg h] using z
 exact add g9 (add (gD S) (add ap (mul three K)))
end ae.ca
namespace ae.ca
open Turing aA bj aT hX
open aX (aq)
def dk:gh a3 where
 n:=fv
 vbound:=fv
 pbound:=fX
 vertex _ i:=some i
 vertex_order _:=by simp
 dI d i:=some (m3 d i)
 edge d u v:=fI d u.val v.val
lemma x1 (d:a3):
  dk.ep d=(kX (cr d) (mC d.aM)).map (fun s=>
   cL (fE (cg d)) (fW (cK d) s (gI d.aM s.val))):=by
 change (List.finRange (fX d)).filterMap (fun i=>some (m3 d i))=_
 simp only [List.filterMap_eq_map',kX,List.map_map]
 rfl
lemma xQ (d:a3):dk.cn d=i8 d.aM:=by
 rw [dk.tI,x1]
 change List.replicate (fv d) true++[false]++
  ((List.finRange (fv d)).flatMap (fun u=>(List.finRange (fv d)).map (fun v=>fI d u.val v.val)))++_=_
 simp_rw [zN]
 unfold i8 kJ
 change _=List.replicate (fv d) true++false::((_++_))
 simp only [List.append_assoc,List.singleton_append]
 rfl
def o8:dk.lH input where
 cL:=BA (g6 input)
 eL:=r5 (g6 input)
 g5:=constant (aA.aH input fv) [true]
 edge:=by
  let first:=cP input fv
  let an:=aw dk.gk first
  let u:=aw dk.gk (bV input fv)
  let v:=bV (aA.aH input fv) dk.gk
  exact tL an u v
 vertexLabel j:=by
  let first:=cP input fX
  let an:=aw dk.gj first
  let k:=aw dk.gj (bV input fX)
  let v:=bV (aA.aH input fX) dk.gj
  let cw:=bu v (oq an k j)
  refine aq cw (fun q=>?_)
  simp only [hX.gh.cJ,dk,Option.elim_some]
  have h:=gB.rq (n:=fv q.1.1) q.2 (m3 q.1.1 q.1.2 j)
  erw [z3] at h
  exact congrArg List.singleton h
def Be:Z2 input id (fun d=>i8 d.aM):=
 aq (dk.lB input o8) xQ
def tM {C A:Type} {e:C→ Z9 A} {f:C→ a3}
  (M:Z2 e input f):Z2 e id (fun c=>i8 (f c).aM):=by
 let bD:=aX.fS M Be
 exact Classical.choice bD
end ae.ca
namespace ae.bh
open Turing aA bj aT
open aX (aq bE)
open a0 (aB)
structure c5.fy {D X:Type} (g:c5 D) (e:D→ Z9 X) where
 height:aj e g.height
 cW:aj e g.cW
 bP:∀ {C A:Type} [Z1 A] {enc:C→ Z9 A} {an:C→ D} {i j:C→ℕ},
  Z2 enc e an→ aj enc i→ aj enc j→
   Z2 enc id (fun c=>[g.bP (an c) (i c) (j c)])
def p8 {C X:Type} {e:C→ Z9 X} {f:C→ b0}
  (M:Z2 e id (fun c=>[f c])):bC e (fun c=>(f c).isSome):=
 aq (bE M (dy (fun s:b0=>s.isSome))) (fun _=>rfl)
def Ai {D X C A:Type} [Z1 A] {g:c5 D} {e:D→ Z9 X} (G:g.fy e)
  {enc:C→ Z9 A} {s:C→ D} {i:C→ℕ} (S:Z2 enc e s) (I:aj enc i):
  aj enc (fun c=>m5 g (s c) (i c)):=by
 let b:=fun c=>g.cW (s c)
 exact aT.count (bQ S G.cW) (p8 (G.bP (aw b S) (aw b I) (bV enc b)))
def uT {D X C A:Type} [Z1 A] {g:c5 D} {e:D→ Z9 X} (G:g.fy e)
  {enc:C→ Z9 A} {s:C→ D} {j:C→ℕ} (S:Z2 enc e s) (J:aj enc j):
  aj enc (fun c=>lT g (s c) (j c)):=by
 let b:=fun c=>g.height (s c)
 exact aT.count (bQ S G.height) (p8 (G.bP (aw b S) (bV enc b) (aw b J)))
def qG {C A:Type} [Z1 A] {enc:C→ Z9 A} {a b n:C→ℕ}
  (A₁:aj enc a) (B:aj enc b) (N:aj enc n):
  Z2 enc id (fun c=>[dQ (a c) (b c) (n c)]):=by
 let P:=bU (bu B A₁) (lt N (bq enc 3))
 let M:=fj P (constant enc ([some none]:Z9 b0)) (constant enc [none])
 refine aq M (fun c=>?_)
 change (if decide (b c=a c) && decide (n c<3) then [some none] else [none])=[dQ (a c) (b c) (n c)]
 by_cases h:b c=a c∧n c<3<;>simp [dQ,h]
def oe {D X:Type} [Z1 X] {g:c5 D} {e:D→ Z9 X} (G:g.fy e):(j5 g).fy e where
 height:=add G.height G.cW
 cW:=add G.height G.cW
 bP {C A} _ {enc s i j} S I J:=by
  let h:=bQ S G.height
  let w:=bQ S G.cW
  let u:=sub I h
  let v:=sub J w
  let r:=qG I v (Ai G S I)
  let c:=qG u J (uT G S u)
  let M:=fj (lt I h) (fj (lt J w) (G.bP S I J) r) (fj (lt J w) c (G.bP S v u))
  refine aq M (fun z=>?_)
  by_cases hi:i z< g.height (s z)<;>by_cases hj:j z< g.cW (s z)<;>simp [j5,hi,hj]
end ae.bh
namespace ae.bh
open Turing aA bj aT
open aX (aq bE dC)
def jJ {D:Type} (g:c5 D) (d:D):ca.a3:=
 ⟨g.height d,fun e=>g.bP d e.1.val e.2.val⟩
def pD {D:Type} (g:c5 D) (d:D):=
 let n:=g.height d
 (List.finRange (n*n)).flatMap fun k=>fL (g.bP d (k.val/n) (k.val%n))
lemma tX {D:Type} (g:c5 D) (d:D):
  ca.input (jJ g d)=List.replicate (g.height d) true++[false]++pD g d:=by
 unfold ca.input pu gw pD
 rw [List.flatMap_map,List.append_assoc]
 rfl
def AM {D X:Type} [Z1 X] {g:c5 D} {e:D→ Z9 X} (G:g.fy e):
  Z2 e ca.input (jJ g):=by
 let b:=fun d=>g.height d*g.height d
 let B:=mul G.height G.height
 let s:=cP e b
 let h:=aw b G.height
 let k:=bV e b
 let bP:=G.bP s (div k h) (mod k h)
 let codes:=bE bP (dC fL)
 let dE:=aq codes (g:=fun q:Ix b=>fL (g.bP q.1 (q.2.val/g.height q.1) (q.2.val%g.height q.1)))
  (fun q=>by change fL _++[]=fL _;rw [List.append_nil])
 let data:Z2 e id (pD g):=fs B dE
 let ones:=aq (bE (aO G.height) (dy (fun _:Unit=>true)))
  (g:=fun d=>List.replicate (g.height d) true) (fun d=>by change (List.replicate _ ()).map _=_;simp)
 let M:=aq (append (append ones (constant e [false])) data) (g:=fun d=>ca.input (jJ g d))
  (fun d=>(tX g d).symm)
 exact {M with outputsFun:=M.outputsFun}
def vl {D X:Type} [Z1 X] {g:c5 D} {e:D→ Z9 X} (G:g.fy e):
  Z2 e ca.input (jJ (jQ g)):=AM (oe (oe (oe G)))
def dI {D:Type} (g:c5 D) (d:D):=i8 (jJ (jQ g) d).aM
def ob {D X:Type} [Z1 X] {g:c5 D} {e:D→ Z9 X} (G:g.fy e):
  Z2 e id (dI g):=ca.tM (vl G)
lemma y6 {D:Type} (g:c5 D) (d:D) (_ok:a0.cI (g.aM d) 0):
  dI g d=(a0.kM (g.aM d)):=by
 have eq:(jJ (jQ g) d).aM=a0.gX (a0.cK (g.aM d)):=by
  funext q
  exact congrFun (congrFun (vk g d) q.1) q.2
 rw [dI,eq,a0.kM]
 rfl
end ae.bh
namespace ae.nu
open Turing aA aT bj
open aX (aq bE)
def jv {Y:Type} (w:Z9 (Z5 Y)) (i:ℕ):Z4:=(w[i]?).any Option.isNone
def g9 {Y:Type} (w:Z9 (Z5 Y)) (i:ℕ):=cc.count (jv w) i
def kS {Y:Type} (a:Z5 Y):ℕ:=if a.isNone then 1 else 0
lemma yP {Y:Type} (a:Z5 Y) (w:Z9 (Z5 Y)) (i:ℕ):
  g9 (a::w) (i+1)=kS a+g9 w i:=by
 simp only [g9,cc.count,cc.cO,List.range_succ_eq_map,List.filter_cons]
 have tail:((List.range i).map Nat.succ).filter (jv (a::w))=
   ((List.range i).filter (jv w)).map Nat.succ:=by
  rw [List.filter_map]
  rfl
 cases a<;>simp [jv,kS,tail,Nat.add_comm]
def bd {Y:Type}:Z9 (Z5 Y)→ℕ→ℕ→ Z9 Y
 | [],_,_=>[]
 | none::w,n,k=>bd w (n+1) k
 | some x::w,n,k=>(if n=k then [x] else [])++bd w n k
def e9 {Y:Type} (w:Z9 (Z5 Y)) (n k i:ℕ):Z9 Y:=
 if n+g9 w i=k then (w[i]?).elim [] Option.toList else []
lemma AK {Y:Type} (a:Z5 Y) (w:Z9 (Z5 Y)) (n k i:ℕ):
  e9 (a::w) n k (i+1)=e9 w (n+kS a) k i:=by
 simp [e9,yP,Nat.add_assoc]
lemma xo {Y:Type} (w:Z9 (Z5 Y)) (n k:ℕ):
  (List.range w.length).flatMap (e9 w n k)=bd w n k:=by
 induction w generalizing n with
 | nil=>rfl
 | cons a w ih=>
  rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
  have step:(fun i:ℕ=>e9 (a::w) n k i.succ)=e9 w (n+kS a) k:=by
   funext i;exact AK .. 
  rw [step,ih]
  cases a<;>simp [e9,g9,cc.count,cc.cO,kS,bd]
lemma Ay {Y:Type} (w:Z9 (Z5 Y)) (n k:ℕ) (lt:k< n):bd w n k=[]:=by
 induction w generalizing n with
 | nil=>rfl
 | cons a w ih=>
  cases a with
  | none=>exact ih _ (by omega)
  | some x=>simp [bd,Nat.ne_of_gt lt,ih _ lt]
lemma AF {Y:Type} (r:Z9 Y) (w:Z9 (Z5 Y)) (n k:ℕ):
  bd (r.map some++none::w) n k=(if n=k then r else [])++bd w (n+1) k:=by
 induction r with
 | nil=>simp [bd]
 | cons a r ih=>
  simp only [List.map_cons,List.cons_append,bd,ih]
  by_cases h:n=k<;>simp [h]
lemma AC {D Y:Type} (e:D→ Z9 Y) (ds:Z9 D) (n k:ℕ):
  bd (aD.a9 e ds) n (n+k)=ds[k]?.elim [] e:=by
 induction ds generalizing n k with
 | nil=>rfl
 | cons a ds ih=>
  rw [aD.j1,AF]
  cases k with
  | zero=>simp [Ay _ (n+1) n (by omega)]
  | succ k=>
   rw [show n+(k+1)=n+1+k by omega,if_neg (by omega:n≠n+1+k),List.nil_append,ih]
   rfl
def AL (Y:Type) [Z1 Y]:cc.kA id (@jv Y) where
 cw {C A} _ {enc s i} S I:=by
  let read:=fz.g7 S I (fun x=>[x.isNone])
  let any:=bE read (aC.c2 h5)
  refine aq any (fun c=>?_)
  change aC.runFrom h5 false
   (((s c)[i c]?).elim [] (fun x=>[x.isNone]))=[jv (s c) (i c)]
  unfold jv
  cases (s c)[i c]? with
  | none=>rfl
  | some x=>cases x<;>rfl
def q5 {C D X Y:Type} [Z1 X] [Z1 Y] {enc:C→ Z9 X}
  {e:D→ Z9 Y} {ds:C→ Z9 D} {k:C→ℕ}
  (S:Z2 enc (aD.a9 e) ds) (K:aj enc k):
  Z2 enc id (fun c=>(ds c)[k c]?.elim [] e):=by
 let w:=fun c=>aD.a9 e (ds c)
 let W:Z2 enc id w:={S with outputsFun:=S.outputsFun}
 let b:=fun c=>(w c).length
 let B:aj enc b:=Classical.choice (aX.fS W (size id))
 let an:=aw b W
 let i:=bV enc b
 let cw:=bu (cc.mY (AL Y) an i) (aw b K)
 let c4:=fz.g7 an i Option.toList
 let output:=fs B (g4 cw c4)
 refine aq output (fun c=>?_)
 change (List.finRange (w c).length).flatMap
  (fun j=>if decide (g9 (w c) j.val=k c) then ((w c)[j.val]?).elim [] Option.toList else [])=_
 have h6 (j:Fin (w c).length):(if decide (g9 (w c) j.val=k c) then
   ((w c)[j.val]?).elim [] Option.toList else [])=e9 (w c) 0 (k c) j.val:=by simp [e9]
 simp_rw [h6]
 rw [mc,xo]
 simpa only [Nat.zero_add] using AC e (ds c) 0 (k c)
end ae.nu
namespace ae.lE
open Turing aA bj aT cE aX
open cE.Tag
def rU (r c:ℕ):Z4:=
 (decide (r=0) && (decide (c=2)||decide (c=3)))||
 (decide (r=1) && decide (c=3))||(decide (r=c) && (decide (r=2)||decide (r=3)))
def bP (n r c i j:ℕ):b0:=
 if decide (r=0) && (decide (c=0) && decide (i=j)) then some (some 0)
 else if decide (r=1) && (decide (c=1) && decide (i=j)) then some (some 1)
 else if (rU r c && decide (i=j))||(decide (r=1) && (decide (c=2) && decide (j=(i+1)%n)))
  then some none else none
lemma ux {k:ℕ} (r c:Tag) (i j:Fin (k+1)):
  bP (k+1) (jy r).val (jy c).val i.val j.val=cE.aO (r,i) (c,j):=by
 have aP:i.val=j.val↔j=i:=by rw [Fin.ext_iff,eq_comm]
 have next:j.val=(i.val+1)%(k+1)↔j=i+1:=by
  rw [Fin.ext_iff,Fin.val_add]
  simp [Nat.add_mod_mod]
 cases r<;>cases c<;>
  simp [bP,rU,jy,cE.aO,d7,cm,cE.bS,aP,next]
 all_goals by_cases h:j=i<;>simp_all [eq_comm]
def o9 {D X:Type} [Z1 X] {e:D→ Z9 X} {n r c i j:D→ℕ}
  (N:aj e n) (R:aj e r) (C:aj e c) (I:aj e i) (J:aj e j):
  Z2 e id (fun d=>[bP (n d) (r d) (c d) (i d) (j d)]):=by
 let ri (v:ℕ):=bu R (bq e v)
 let cj (v:ℕ):=bu C (bq e v)
 let aP:=bu I J
 let next:=bu J (mod (succ I) N)
 let red:=bU (ri 0) (bU (cj 0) aP)
 let green:=bU (ri 1) (bU (cj 1) aP)
 let close:=d3 (d3 (bU (ri 0) (d3 (cj 2) (cj 3))) (bU (ri 1) (cj 3)))
  (bU (bu R C) (d3 (ri 2) (ri 3)))
 let free:=d3 (bU close aP) (bU (ri 1) (bU (cj 2) next))
 let output:=bh.fj red (constant e ([some (some 0)]:Z9 b0))
  (bh.fj green (constant e ([some (some 1)]:Z9 b0))
  (bh.fj free (constant e ([some none]:Z9 b0)) (constant e [none])))
 refine aq output (fun d=>?_)
 have boxed (a b c:Z4):(if a then [some (some 0)] else if b then [some (some 1)]
   else if c then [some none] else [none])=([if a then some (some 0) else if b then some (some 1)
   else if c then some none else none]:Z9 b0):=by
  cases a<;>cases b<;>cases c<;>rfl
 exact boxed _ _ _
end ae.lE
namespace ae.np
open Turing aA bj aT bF cE
open aX (aq)
def gu (m:ℕ):=m*3+1
def gy (m:ℕ):=4*gu m
def pw (v m:ℕ):=v*gy m
def jn (m u:ℕ):=u/gy m
def tag (m u:ℕ):=(u%gy m)/gu m
def kV (m u:ℕ):=(u%gy m)%gu m
lemma j0 {v m:ℕ} (a:eR v m):
  jn m (es v m a).val=a.1.val∧tag m (es v m a).val=(jy a.2.1).val∧
  kV m (es v m a).val=a.2.2.val:=by
 have high:=finProdFinEquiv.symm_apply_apply (a.1,oN (m*3) a.2)
 have low:=finProdFinEquiv.symm_apply_apply (jy a.2.1,a.2.2)
 have cP:jn m (es v m a).val=a.1.val:=
  congrArg (fun p:Fin v×Fin (gy m)=>p.1.val) high
 have aH:(es v m a).val%gy m=(oN (m*3) a.2).val:=
  congrArg (fun p:Fin v×Fin (gy m)=>p.2.val) high
 refine ⟨cP,?_,?_⟩
 ·rw [tag,aH]
  exact congrArg (fun p:Fin 4×Fin (gu m)=>p.1.val) low
 ·rw [kV,aH]
  exact congrArg (fun p:Fin 4×Fin (gu m)=>p.2.val) low
def lh (m u v:ℕ):b0:=
 if jn m u=jn m v then lE.bP (gu m) (tag m u) (tag m v) (kV m u) (kV m v) else none
lemma Ah {v m:ℕ} (x y:eR v m):
  lh m (es v m x).val (es v m y).val=
   cD.dD (fun _:Fin v=>@cE.aO (m*3)) x y:=by
 simp only [lh,(j0 x).1,(j0 y).1,(j0 x).2.1,(j0 y).2.1,(j0 x).2.2,(j0 y).2.2,
  ←Fin.ext_iff,cD.dD,gu,lE.ux]
def ot {C X:Type} [Z1 X] {e:C→ Z9 X} {m:C→ℕ} (M:aj e m):
  aj e (fun d=>gu (m d)):=succ (mul M (bq e 3))
def pv {C X:Type} [Z1 X] {e:C→ Z9 X} {m:C→ℕ} (M:aj e m):
  aj e (fun d=>gy (m d)):=mul (bq e 4) (ot M)
def uh {C X:Type} [Z1 X] {e:C→ Z9 X} {m u v:C→ℕ}
  (M:aj e m) (U:aj e u) (V:aj e v):
  Z2 e id (fun d=>[lh (m d) (u d) (v d)]):=by
 let size:=pv M
 let n:=ot M
 let a:=mod U size
 let b:=mod V size
 let aH:=lE.o9 n (div a n) (div b n) (mod a n) (mod b n)
 let mach:=bh.fj (bu (div U size) (div V size)) aH (constant e ([none]:Z9 b0))
 refine aq mach (fun d=>?_)
 by_cases h:jn (m d) (u d)=jn (m d) (v d)<;>simp [lh,jn] at h ⊢<;>simp [h,tag,kV]
end ae.np
namespace ae.gS
open Turing aA bj aT aX
def choose {A Y:Type} (xs:Z9 A) (d9:A→ Z4) (bz:A→ Y) (fallback:Y):=
 (xs.find? d9).elim fallback bz
lemma rS {A Y:Type} (xs:Z9 A) (d9:A→ Z4) (bz:A→ Y) (fallback:Y)
  (no:∀ a∈xs,d9 a=false):choose xs d9 bz fallback=fallback:=by
 have h:xs.find? d9=none:=List.find?_eq_none.mpr (fun a ha=>by simp [no a ha])
 simp [choose,h]
lemma gJ {A Y:Type} (xs:Z9 A) (d9:A→ Z4) (bz:A→ Y) (fallback:Y)
  (a:A) (ha:a∈xs) (only:∀ x,d9 x=true↔x=a):choose xs d9 bz fallback=bz a:=by
 have found:=List.find?_isSome.mpr ⟨a,ha,(only a).mpr rfl⟩
 cases h:xs.find? d9 with
 | none=>simp [h] at found
 | some x=>
  obtain rfl:=(only x).mp (List.find?_some h)
  simp [choose,h]
def ai {D X A Y:Type} [Z1 X] [Z1 Y] {e:D→ Z9 X}
  {d9:A→ D→ Z4} {bz:A→ D→ Y} {fallback:D→ Y}
  (P:∀ a,bC e (d9 a)) (M:∀ a,Z2 e id (fun d=>[bz a d]))
  (F:Z2 e id (fun d=>[fallback d])) (xs:Z9 A):
  Z2 e id (fun d=>[choose xs (fun a=>d9 a d) (fun a=>bz a d) (fallback d)]):=by
 induction xs with
 | nil=>exact F
 | cons a xs ih=>
  refine aq (bh.fj (P a) (M a) ih) (fun d=>?_)
  cases h:d9 a d<;>simp [choose,h]
end ae.gS
end
section
namespace ae.dX
abbrev fe:=bF.fe
abbrev a6:=bF.a6
def eY (l:fe):Z9 Z4:=l.2::(List.replicate l.1 true++[false])
def gM (t:a6):Z9 fe:=[t.1,t.2.1,t.2.2]
def d5 (t:a6) (j:Fin 3):fe:=![t.1,t.2.1,t.2.2] j
def dE (t:a6):Z9 Z4:=(gM t).flatMap eY
def encode (ts:Z9 a6):Z9 Z4:=ts.flatMap dE
abbrev fh:=Z4×Fin 3
def start:fh:=(true,0)
def nw (j:Fin 3):Fin 3:=j+1
def next (q:fh) (b:Z4):fh:=
 if q.1 then (false,q.2) else if b then q else (true,nw q.2)
end ae.dX
end
section
namespace ae.dX
def Au (ts:Z9 a6):=∃ σ,∀ t∈ts,bF.kd σ t
end ae.dX
end
section
namespace ae.dX
open Turing aA bj aX bF
def fq (c9:Z4):aC.dY fh Z4 (Z5 Z4) where
 b6:=start
 action q b:=([some b]++(if !q.1 && !b && (c9||decide (q.2=2)) then [none] else []),next q b)
 dw _:=[]
def dl (c9:Z4) (j:Fin 3):Z9 (Z5 Z4):=if c9||decide (j=2) then [none] else []
lemma AU (c9:Z4) (j:Fin 3) (n:ℕ) (xs:Z9 Z4):
  aC.runFrom (fq c9) (false,j) (List.replicate n true++xs)=
   (List.replicate n true).map some++aC.runFrom (fq c9) (false,j) xs:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  rw [List.replicate_succ,List.cons_append,List.map_cons,List.cons_append]
  exact congrArg (some true::·) ih
lemma pb (c9:Z4) (j:Fin 3) (l:fe) (xs:Z9 Z4):
  aC.runFrom (fq c9) (true,j) (eY l++xs)=
   (eY l).map some++dl c9 j++aC.runFrom (fq c9) (true,nw j) xs:=by
 change some l.2::aC.runFrom (fq c9) (false,j) ((List.replicate l.1 true++[false])++xs)=_
 rw [List.append_assoc,AU]
 change some l.2::((List.replicate l.1 true).map some++(([some false]++dl c9 j)++_))=_
 simp [eY,List.append_assoc]
 rfl
lemma tx (c9:Z4) (t:a6) (xs:Z9 Z4):
  aC.runFrom (fq c9) start (dE t++xs)=
   (if c9 then aD.a9 eY (gM t) else (dE t).map some++[none])++
   aC.runFrom (fq c9) start xs:=by
 change aC.runFrom (fq c9) (true,0) ((gM t).flatMap eY++xs)=_
 simp only [gM,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
 rw [pb,pb,pb]
 cases c9<;>simp [start,nw,dl,dE,gM,aD.a9,aD.bR,List.append_assoc]
lemma tT (ts:Z9 a6):aC.run (fq false) (encode ts)=aD.a9 dE ts:=by
 change aC.runFrom (fq false) start (encode ts)=_
 induction ts with
 | nil=>rfl
 | cons t ts ih=>
  change aC.runFrom _ start (dE t++encode ts)=_
  rw [tx,aD.j1,ih]
  simp [List.append_assoc]
lemma xw (ls:Z9 a6) (i:ℕ):aC.run (fq true) (ls[i]?.elim [] dE)=
  aD.a9 eY (ls[i]?.elim [] gM):=by
 cases h:ls[i]? with
 | none=>rfl
 | some t=>
  have r:=tx true t []
  simpa [aC.run,fq,aC.runFrom] using r
def pH:Z2 encode (aD.a9 dE) id:=by
 let M:=aq (dh.dB encode (aC.c2 (fq false))) tT
 exact {M with outputsFun:=M.outputsFun}
def pC {Y:Type}:Z5 Y→ Z9 Unit
 | none=>[()]
 | some _=>[]
lemma yb {D Y:Type} (bY:D→ Z9 Y) (ds:Z9 D):
  (aD.a9 bY ds).flatMap pC=cR ds.length:=by
 induction ds with
 | nil=>rfl
 | cons d ds ih=>
  rw [aD.j1,List.flatMap_append,List.flatMap_map]
  have empty:(bY d).flatMap (fun a=>pC (some a))=[]:=List.flatMap_eq_nil_iff.mpr (by intros;rfl)
  rw [empty,List.nil_append]
  exact congrArg (()::·) ih
def ak:aj encode List.length:=by
 let aO:Z2 encode id (aD.a9 dE):={pH with outputsFun:=pH.outputsFun}
 exact aT.gb (aq (bE aO (dC pC)) (yb dE))
def ku (ts:Z9 a6) (i:ℕ) (j:Fin 3):=ts[i]?.elim [] (fun t=>eY (d5 t j))
def oB {C X:Type} [Z1 X] {e:C→ Z9 X} {s:C→ Z9 a6} {i:C→ℕ}
  (S:Z2 e encode s) (I:aj e i) (j:Fin 3):
  Z2 e id (fun d=>ku (s d) (i d) j):=by
 let fP:=nu.q5 (bh.bQ S pH) I
 let ls:=fun d=>(s d)[i d]?.elim [] gM
 let ai:=aq (bE fP (aC.c2 (fq true))) (fun d=>xw (s d) (i d))
 let a9:Z2 e (aD.a9 eY) ls:={ai with outputsFun:=ai.outputsFun}
 refine aq (nu.q5 a9 (aT.bq e j.val)) (fun d=>?_)
 change (((s d)[i d]?.elim [] gM)[j.val]?).elim [] eY=_
 unfold ku
 cases (s d)[i d]? with
 | none=>simp
 | some t=>fin_cases j<;>rfl
end ae.dX
end
section
namespace ae.dX
open Turing aA bj aT aX
def cn (ts:Z9 a6) (c j:ℕ):=
 if j=0 then ku ts c 0 else if j=1 then ku ts c 1 else ku ts c 2
def sF {C X:Type} [Z1 X] {e:C→ Z9 X} {s:C→ Z9 a6} {c j:C→ℕ}
  (S:Z2 e encode s) (C₁:aj e c) (J:aj e j):
  Z2 e id (fun d=>cn (s d) (c d) (j d)):=by
 let M:=bh.fj (bu J (bq e 0)) (oB S C₁ 0)
  (bh.fj (bu J (bq e 1)) (oB S C₁ 1) (oB S C₁ 2))
 exact aq M (fun d=>by simp [cn])
def eO (ts:Z9 a6) (c j:ℕ):=(cn ts c j).length-2
def eJ (ts:Z9 a6) (c j:ℕ):=(cn ts c j)[0]?.getD false
def rf {C X:Type} [Z1 X] {e:C→ Z9 X} {s:C→ Z9 a6} {c j:C→ℕ}
  (S:Z2 e encode s) (C₁:aj e c) (J:aj e j):
  aj e (fun d=>eO (s d) (c d) (j d)):=
 sub (bh.bQ (sF S C₁ J) (size id)) (bq e 2)
def AS {C X:Type} [Z1 X] {e:C→ Z9 X} {s:C→ Z9 a6} {c j:C→ℕ}
  (S:Z2 e encode s) (C₁:aj e c) (J:aj e j):
  bC e (fun d=>eJ (s d) (c d) (j d)):=
 fz.cT (sF S C₁ J) (bq e 0)
lemma tB (ts:Z9 a6) (c:Fin ts.length) (j:Fin 3):
  cn ts c.val j.val=eY (d5 (ts.get c) j):=by
 fin_cases j<;>simp [cn,ku]
lemma nl (ts:Z9 a6) (c:Fin ts.length) (j:Fin 3):
  eO ts c.val j.val=(d5 (ts.get c) j).1:=by simp [eO,tB,eY]
lemma BR (ts:Z9 a6) (c:Fin ts.length) (j:Fin 3):
  eJ ts c.val j.val=(d5 (ts.get c) j).2:=by simp [eJ,tB,eY]
abbrev fO:=bF.gK
lemma ud (ts:Z9 a6) (k:ℕ):k< fO ts↔
  ∃ t∈ts,k< t.1.1∨k< t.2.1.1∨k< t.2.2.1:=by
 induction ts with
 | nil=>simp [fO,bF.gK]
 | cons t ts ih=>
  change k< max t.1.1 (max t.2.1.1 (max t.2.2.1 (fO ts)))↔_
  simp only [lt_max_iff,ih,List.mem_cons]
  constructor
  ·rintro (ha | hb | hc | ht)
   ·exact ⟨t,Or.inl rfl,Or.inl ha⟩
   ·exact ⟨t,Or.inl rfl,Or.inr (Or.inl hb)⟩
   ·exact ⟨t,Or.inl rfl,Or.inr (Or.inr hc)⟩
   ·obtain ⟨u,hu,h⟩:=ht
    exact ⟨u,Or.inr hu,h⟩
  ·rintro ⟨u,(rfl | hu),h⟩
   ·rcases h with ha | hb | hc
    ·exact Or.inl ha
    ·exact Or.inr (Or.inl hb)
    ·exact Or.inr (Or.inr (Or.inl hc))
   ·exact Or.inr (Or.inr (Or.inr ⟨u,hu,h⟩))
lemma xN (ts:Z9 a6):fO ts≤(encode ts).length:=by
 induction ts with
 | nil=>rfl
 | cons t ts ih=>
  change max t.1.1 (max t.2.1.1 (max t.2.2.1 (fO ts)))≤(dE t++encode ts).length
  simp [dE,gM,eY]
  omega
def pQ {C X:Type} [Z1 X] {e:C→ Z9 X} {s:C→ Z9 a6} {k:C→ℕ}
  (S:Z2 e encode s) (K:aj e k):
  bC e (fun d=>decide (k d< fO (s d))):=by
 let n:=fun d=>(s d).length
 let an:=aw n S
 let i:=bV e n
 let cw (j:ℕ):=lt (aw n K) (rf an i (bq (aA.aH e n) j))
 let M:=l6 (bh.bQ S ak) (d3 (cw 0) (d3 (cw 1) (cw 2)))
 refine aq M (fun d=>?_)
 apply congrArg List.singleton
 apply Bool.eq_iff_iff.mpr
 change ((List.finRange (s d).length).any (fun c=>
  decide (k d< eO (s d) c.val 0)||(decide (k d< eO (s d) c.val 1)||decide (k d< eO (s d) c.val 2))))=true↔_
 simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.or_eq_true,decide_eq_true_eq,ud]
 have eq (c:Fin (s d).length):(k d< eO (s d) c.val 0∨k d< eO (s d) c.val 1∨k d< eO (s d) c.val 2)↔
   k d<((s d).get c).1.1∨k d<((s d).get c).2.1.1∨k d<((s d).get c).2.2.1:=by
  rw [show eO (s d) c.val 0=_ from nl (s d) c 0,
   show eO (s d) c.val 1=_ from nl (s d) c 1,show eO (s d) c.val 2=_ from nl (s d) c 2]
  rfl
 constructor
 ·rintro ⟨c,h⟩
  exact ⟨_,(s d).get_mem c,(eq c).mp h⟩
 ·rintro ⟨t,ht,h⟩
  obtain ⟨c,rfl⟩:=List.mem_iff_get.mp ht
  exact ⟨c,(eq c).mpr h⟩
def ue:aj encode fO:=by
 let b:=fun ts=>(encode ts).length+1
 let enc:=aA.aH encode b
 let B:=succ (size encode)
 let S:=cP encode b
 let q:=bV encode b
 let aboveQ:=pQ S q
 let previous:=pQ S (sub q (bq enc 1))
 let p:=bU (e5 aboveQ) (d3 (bu q (bq enc 0)) previous)
 refine l9 B p (fun ts=>Nat.lt_succ_of_le (xN ts)) (fun i=>?_)
 change ((!decide (i.2.val< fO i.1)) && (decide (i.2.val=0)||decide (i.2.val-1< fO i.1)))=true↔_
 simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,Bool.or_eq_true,decide_eq_true_eq]
 omega
end ae.dX
end
section
namespace ae.nq
open Turing aA bj aT aX np dX
abbrev b9:=@List.length dX.a6
abbrev d8 (ts:Z9 dX.a6):=fO ts+1
abbrev eX:=bF.j3
def k1:aj encode b9:=ak
def tD:aj encode d8:=succ ue
lemma zT (ts:Z9 dX.a6) (c:Fin (b9 ts)) (j:Fin 3):
  ((eX ts c j).1.val,(eX ts c j).2)=(eO ts c.val j.val,eJ ts c.val j.val):=by
 rw [nl,BR]
 have limits:=bF.p0 (ts.get_mem c)
 have bound:(d5 (ts.get c) j).1< fO ts+1:=by
  fin_cases j
  ·exact Nat.lt_succ_of_le limits.1
  ·exact Nat.lt_succ_of_le limits.2.1
  ·exact Nat.lt_succ_of_le limits.2.2
 have c4:(eX ts c j)=(Fin.ofNat (fO ts+1) (d5 (ts.get c) j).1,(d5 (ts.get c) j).2):=by
  fin_cases j<;>rfl
 rw [c4]
 exact Prod.ext (Nat.mod_eq_of_lt bound) rfl
def bZ (ts:Z9 a6) (c:ℕ) (r:Fin 9):ℕ:=
 let m:=b9 ts
 match dg.er r with
 | none=>pw (d8 ts) m+(r.val+9*c)
 | some j=>(j.val+3*c)+gu m*(if eJ ts c j.val then 2 else 3)+gy m*eO ts c j.val
lemma zD (ts:Z9 a6) (c:Fin (b9 ts)) (r:Fin 9):
  bZ ts c.val r=(bF.gR (d8 ts) (b9 ts) (bF.cQ (eX ts) (c,r))).val:=by
 unfold bZ bF.cQ
 cases q:dg.er r with
 | none=>rfl
 | some j=>
  have eq:=zT ts c j
  have a:=congrArg Prod.fst eq
  have b:=congrArg Prod.snd eq
  change (eX ts c j).1.val=eO ts c.val j.val at a
  change (eX ts c j).2=eJ ts c.val j.val at b
  change (j.val+3*c.val)+gu (b9 ts)*(if eJ ts c.val j.val then 2 else 3)+gy (b9 ts)*eO ts c.val j.val=
   (j.val+3*c.val)+gu (b9 ts)*(jy (bF.kr (eX ts c j).2)).val+
    gy (b9 ts)*(eX ts c j).1.val
  rw [←a,←b]
  cases (eX ts c j).2<;>rfl
def zC {C X:Type} [Z1 X] {e:C→ Z9 X} {s:C→ Z9 a6} {k:C→ℕ}
  (S:Z2 e encode s) (K:aj e k) (r:Fin 9):
  aj e (fun d=>bZ (s d) (k d) r):=by
 let m:=bh.bQ S k1
 let n:=ot m
 let l:=pv m
 cases q:dg.er r with
 | none=>
  let M:=add (mul (bh.bQ S tD) l) (add (bq e r.val) (mul (bq e 9) K))
  simpa only [bZ,q,pw] using M
 | some j=>
  let J:=bq e j.val
  let sign:=branch (AS S K J) (bq e 2) (bq e 3)
  let M:=add (add (add J (mul (bq e 3) K)) (mul n sign)) (mul l (rf S K J))
  simpa only [bZ,q] using M
end ae.nq
namespace ae.kx
open Turing aA bj aT aX dX nq bF
def nO (r:Fin 9) (k:ℕ):b0:=
 gS.choose (List.finRange 6) (fun j=>decide (k=j.val)) (dg.dP r) none
lemma vQ (r:Fin 9) (k:Fin 6):nO r k.val=dg.dP r k:=
 gS.gJ _ _ _ _ k (List.mem_finRange _) (fun j=>by simp [Fin.ext_iff,eq_comm])
def entry (ts:Z9 dX.a6) (u c k:ℕ):b0:=
 gS.choose (List.finRange 9) (fun r=>decide (bZ ts c r=u)) (fun r=>nO r k) none
lemma o7 (ts:Z9 dX.a6) (u:dt (d8 ts) (b9 ts)) (c:Fin (b9 ts)) (r:Fin 9):
  bZ ts c.val r=(gR (d8 ts) (b9 ts) u).val↔cQ (eX ts) (c,r)=u:=by
 rw [zD,←Fin.ext_iff,(gR (d8 ts) (b9 ts)).injective.eq_iff]
lemma wt (ts:Z9 dX.a6) (u:dt (d8 ts) (b9 ts)) (c:Fin (b9 ts)) (k:Fin 6):
  entry ts (gR (d8 ts) (b9 ts) u).val c.val k.val=fu (eX ts) u (c,k):=by
 let φ:=eX ts
 let P:=eA φ
 let t:=cD.dD (fun _:Fin (b9 ts)=>dg.dP)
 cases h:P.get u with
 | none=>
  have empty:=P.kq t u h
  change _=P.bA t u (c,k)
  rw [empty]
  apply gS.rS
  intro r _
  apply decide_eq_false
  intro heq
  have placed:=(o7 ts u c r).mp heq
  have gJ:=P.get_put (c,r)
  change P.get (cQ φ (c,r))=some (c,r) at gJ
  rw [←placed] at h
  cases h.symm.trans gJ
 | some x=>
  obtain ⟨d,r⟩:=x
  have placed:=P.put_get u (d,r) h
  change cQ φ (d,r)=u at placed
  subst u
  rw [m4]
  change _=if d=c then dg.dP r k else none
  by_cases aP:d=c
  ·subst d
   rw [if_pos rfl,←vQ]
   apply gS.gJ _ _ _ _ r (List.mem_finRange _)
   intro q
   rw [decide_eq_true_eq,o7]
   constructor
   ·intro matchEq
    exact congrArg Prod.snd (oW φ matchEq)
   ·rintro rfl;rfl
  ·rw [if_neg aP]
   apply gS.rS
   intro q _
   apply decide_eq_false
   intro eq
   have paired:=oW φ ((o7 ts _ c q).mp eq)
   exact aP (congrArg Prod.fst paired).symm
def vO {D X:Type} [Z1 X] {e:D→ Z9 X} {k:D→ℕ}
  (K:aj e k) (r:Fin 9):Z2 e id (fun d=>[nO r (k d)]):=
 gS.ai (fun j:Fin 6=>bu K (bq e j.val))
  (fun j=>constant e [dg.dP r j]) (constant e [none]) (List.finRange 6)
def o9 {D X:Type} [Z1 X] {e:D→ Z9 X} {s:D→ Z9 dX.a6} {u c k:D→ℕ}
  (S:Z2 e encode s) (U:aj e u) (C:aj e c) (K:aj e k):
  Z2 e id (fun d=>[entry (s d) (u d) (c d) (k d)]):=
 gS.ai (fun r=>bu (zC S C r) U)
  (fun r=>vO K r) (constant e [none]) (List.finRange 9)
end ae.kx

/- 多项式时间的图构造。输出原声明的邻接矩阵和逐顶点编码的指定路径。 -/
namespace ae.pM
open Turing aA bj aT np nq
open dX (a6 encode)
open aX (aq)
open bF (eR hW dt gR kH es)
def cz (ts:Z9 a6):=pw (d8 ts) (b9 ts)
def bP (ts:Z9 a6) (u v:ℕ):b0:=
 if v< cz ts then (if u< cz ts then lh (b9 ts) u v else none)
 else kx.entry ts u ((v-cz ts)/6) ((v-cz ts)%6)
def jb:bh.c5 (Z9 a6) where
 height ts:=cz ts+b9 ts*9
 cW ts:=cz ts+b9 ts*6
 bP:=bP
def nQ:aj encode cz:=mul tD (pv k1)
def bY:jb.fy encode where
 height:=add nQ (mul k1 (bq encode 9))
 cW:=add nQ (mul k1 (bq encode 6))
 bP {C A} _ {e s u v} S U V:=by
  let h:=bh.bQ S nQ
  let m:=bh.bQ S k1
  let diff:=sub V h
  let cons:=bq e 6
  let left:=bh.fj (lt U h) (uh m U V) (constant e ([none]:Z9 b0))
  let right:=kx.o9 S U (div diff cons) (mod diff cons)
  let M:=bh.fj (lt V h) left right
  refine aq M (fun d=>?_)
  by_cases hv:v d< cz (s d)<;>by_cases hu:u d< cz (s d)<;>simp [jb,bP,hv,hu]
lemma eW (ts:Z9 a6) (a:dt (d8 ts) (b9 ts)) (b:eR (d8 ts) (b9 ts)⊕ (Fin (b9 ts)×Fin 6)):
  jb.aM ts (gR (d8 ts) (b9 ts) a) (kH (d8 ts) (b9 ts) b)=bF.iZ (eX ts) a b:=by
 let v:=d8 ts
 let m:=b9 ts
 cases b with
 | inl b=>
  have hb:(es v m b).val< cz ts:=(es v m b).isLt
  cases a with
  | inl a=>
   have ha:(es v m a).val< cz ts:=(es v m a).isLt
   change (if (es v m b).val< cz ts then (if (es v m a).val< cz ts then _ else _) else _)=
    bF.gL v m (.inl a) b
   rw [if_pos hb,if_pos ha,bF.ov]
   exact Ah a b
  | inr a=>
   change (if (es v m b).val< cz ts then (if cz ts+(finProdFinEquiv a).val< cz ts then _ else _) else _)=
    bF.gL v m (.inr a) b
   rw [if_pos hb,if_neg (by omega:¬cz ts+(finProdFinEquiv a).val< cz ts),bF.ow]
 | inr b=>
  let j:=(finProdFinEquiv b).val
  change (if cz ts+j< cz ts then _ else kx.entry ts (gR v m a).val ((cz ts+j-cz ts)/6) ((cz ts+j-cz ts)%6))=
   bF.fu (eX ts) a b
  rw [if_neg (by omega:¬cz ts+j< cz ts),Nat.add_sub_cancel_left]
  have h:=finProdFinEquiv.symm_apply_apply b
  have divEq:j/6=b.1.val:=congrArg (fun x:Fin m×Fin 6=>x.1.val) h
  have modEq:j%6=b.2.val:=congrArg (fun x:Fin m×Fin 6=>x.2.val) h
  rw [divEq,modEq]
  exact kx.wt ts a b.1 b.2
lemma tn (ts:Z9 a6):
  jb.aM ts=a0.f3 (gR (d8 ts) (b9 ts)).symm (kH (d8 ts) (b9 ts)).symm
   (bF.iZ (eX ts)):=by
 funext a b
 obtain ⟨x,rfl⟩:=(gR (d8 ts) (b9 ts)).surjective a
 obtain ⟨y,rfl⟩:=(kH (d8 ts) (b9 ts)).surjective b
 unfold a0.f3
 simp only [Equiv.symm_apply_apply]
 exact eW ts x y
lemma v7 (ts:Z9 a6):a0.cI (jb.aM ts) 0:=by
 rw [tn]
 exact a0.o6 _ _ _ _ (bF.pY _)
lemma wz (ts:Z9 a6):bh.dI jb ts=bF.mF ts:=by
 rw [bh.y6 jb ts (v7 ts),tn]
 rfl
def ob:Z2 encode id bF.mF:=
 aq (bh.ob bY) wz
end ae.pM
end
section

/- Cook–Levin 归约。使用同一套 TM2 操作证明配对、算术和有界循环的闭包性质。 -/
section PLM32
section
namespace Polynomial
lemma yu (p:Z6 ℕ):Monotone (fun n:ℕ↦p.eval n):=by
 induction p using Polynomial.induction_on' with
 | add r s hr hs=>
  intro a b hab;simp only [Polynomial.eval_add];exact Nat.add_le_add (hr hab) (hs hab)
 | monomial k c=>
  intro a b hab;simp only [Polynomial.eval_monomial]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)
end Polynomial
namespace Turing
open Computability StateTransition
lemma cfg_ext {K:Type*} {Γ:K→ Type*} {Λ σ:Type*}
  {c₁ c₂:TM2.Cfg Γ Λ σ} (hl:c₁.l=c₂.l) (hv:c₁.var=c₂.var)
  (hs:∀ k,c₁.stk k=c₂.stk k):c₁=c₂:=by
 cases c₁;cases c₂;simp only [TM2.Cfg.mk.injEq] at *;exact ⟨hl,hv,funext hs⟩
lemma xC {σ:Type*} (f:σ→ Z5 σ) (n:ℕ):
  (flip bind f)^[n] none=none:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [Function.iterate_succ_apply];exact ih
lemma xD {σ:Type*} (f:σ→ Z5 σ) (n:ℕ) {c c':σ}
  (h:f c=some c'):(flip bind f)^[n+1] (some c)=(flip bind f)^[n] (some c'):=by
 rw [Function.iterate_succ_apply];change (flip bind f)^[n] (f c)=_;rw [h]
def TM2OutputsInTime.mono {tm:FinTM2} {L:Z9 (tm.Γ tm.k₀)}
  {L':Z5 (Z9 (tm.Γ tm.k₁))} {m₁ m₂:ℕ}
  (h:Z8 tm L L' m₁) (hm:m₁≤ m₂):Z8 tm L L' m₂ where
 toEvalsTo:=h.toEvalsTo
 steps_le_m:=h.steps_le_m.trans hm
end Turing
namespace Computability
open Turing
def aI {α β αΓ βΓ:Type} (ea:α→ Z9 αΓ) (eb:β→ Z9 βΓ) (p:α×β):
  Z9 (αΓ⊕ βΓ):=
 (ea p.1).map Sum.inl++(eb p.2).map Sum.inr
@[simp]
lemma nZ {α β αΓ βΓ:Type} (ea:α→ Z9 αΓ) (eb:β→ Z9 βΓ)
  (a:α) (b:β):
  aI ea eb (a,b)=(ea a).map Sum.inl++(eb b).map Sum.inr:=by rfl
@[simp]
lemma Cc {α β αΓ βΓ:Type} (ea:α→ Z9 αΓ) (eb:β→ Z9 βΓ)
  (p:α×β):(aI ea eb p).length=(ea p.1).length+(eb p.2).length:=by
 simp [aI]
@[simp]
lemma B9 {α β αΓ βΓ:Type}
  (ea:Encoding α αΓ) (eb:Encoding β βΓ):
  (encodingProd ea eb).encode=aI ea.encode eb.encode:=by rfl
def aa {α β αΓ βΓ:Type} (ea:α→ Z9 αΓ) (eb:β→ Z9 βΓ)
  (f:α→β):Prop:=
 Nonempty (Z2 ea eb f)
@[simp]
lemma kK {α β αΓ βΓ:Type} {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ}
  {f:α→β}:
  aa ea eb f↔Nonempty (Z2 ea eb f):=Iff.rfl
end Computability
end
end PLM32
namespace Computability
open Turing ae ae.aA
def InNP {α αΓ:Type} (ea:α→ Z9 αΓ) (L:Set α):Prop:=
 ∃ (q:Z6 ℕ) (V:α×Z9 Z4→ Z4),
  aa (aI ea id) encodeBool V∧
   ∀ x,x∈L↔∃ w:Z9 Z4,w.length≤ q.eval (ea x).length∧V (x,w)=true
@[simp]
lemma xj {α αΓ:Type} {ea:α→ Z9 αΓ} {L:Set α}:
  InNP ea L↔
   ∃ (q:Z6 ℕ) (V:α×Z9 Z4→ Z4),
    aa (aI ea id) encodeBool V∧
     ∀ x,x∈L↔∃ w:Z9 Z4,w.length≤ q.eval (ea x).length∧V (x,w)=true:=
 Iff.rfl
def iX {α β αΓ βΓ:Type} (ea:α→ Z9 αΓ) (eb:β→ Z9 βΓ)
  (L₁:Set α) (L₂:Set β):Prop:=
 ∃ f:α→β,aa ea eb f∧∀ x,x∈L₁↔f x∈L₂
@[simp]
lemma zo {α β αΓ βΓ:Type} {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ}
  {L₁:Set α} {L₂:Set β}:
  iX ea eb L₁ L₂↔
   ∃ f:α→β,aa ea eb f∧∀ x,x∈L₁↔f x∈L₂:=Iff.rfl
def ah (n:ℕ):Z9 Unit:=List.replicate n ()
@[simp] lemma Cd (n:ℕ):(ah n).length=n:=by simp [ah]
@[simp] lemma BI:ah 0=[]:=by rfl
@[simp] lemma BH (n:ℕ):ah (n+1)=()::ah n:=by rfl
lemma lW {α αΓ:Type} [Finite αΓ] (ea:α→ Z9 αΓ):
  aa ea ea id:=by
 let _:=Fintype.ofFinite αΓ
 exact ⟨idComputableInPolyTime ea⟩
lemma fk {α β αΓ βΓ:Type} [Finite αΓ] [Finite βΓ]
  (ea:α→ Z9 αΓ) (eb:β→ Z9 βΓ):
  aa (aI ea eb) ea Prod.fst:=by
 let _:=Fintype.ofFinite αΓ
 let _:=Fintype.ofFinite βΓ
 let M:=dh.dB (aI ea eb) (aX.dC (Sum.elim (fun x:αΓ=>[x]) (fun _:βΓ=>[])))
 refine ⟨{M with outputsFun:=fun a=>?_}⟩
 have r:=M.outputsFun a
 have nil {X Y:Type} (l:List X) : l.flatMap (fun _ => ([] : List Y))=[] := List.flatMap_eq_nil_iff.mpr (by simp)
 simpa [Function.comp_def,aI,List.flatMap_map,nil] using r
lemma fl {α β αΓ βΓ:Type} [Finite αΓ] [Finite βΓ]
  (ea:α→ Z9 αΓ) (eb:β→ Z9 βΓ):
  aa (aI ea eb) eb Prod.snd:=by
 let _:=Fintype.ofFinite αΓ
 let _:=Fintype.ofFinite βΓ
 let M:=dh.dB (aI ea eb) (aX.dC (Sum.elim (fun _:αΓ=>[]) (fun x:βΓ=>[x])))
 refine ⟨{M with outputsFun:=fun a=>?_}⟩
 have r:=M.outputsFun a
 have nil {X Y:Type} (l:List X) : l.flatMap (fun _ => ([] : List Y))=[] := List.flatMap_eq_nil_iff.mpr (by simp)
 simpa [Function.comp_def,aI,List.flatMap_map,nil] using r
lemma i9 {α β αΓ βΓ:Type} [Finite αΓ] [Finite βΓ]
  (ea:α→ Z9 αΓ) (eb:β→ Z9 βΓ) (b₀:β):
  aa ea eb (fun _↦b₀):=by
 let _:=Fintype.ofFinite αΓ
 let _:=Fintype.ofFinite βΓ
 let M:=bj.constant ea (eb b₀)
 exact ⟨{M with outputsFun:=M.outputsFun}⟩
lemma aa.comp {α β γ αΓ βΓ γΓ:Type}
  {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ} {ec:γ→ Z9 γΓ} {f:α→β} {g:β→γ}
  (hf:aa ea eb f) (hg:aa eb ec g):
  aa ea ec (g ∘ f):=
 let ⟨Mf⟩:=hf;let ⟨Mg⟩:=hg;⟨hY.bQ Mf Mg⟩
lemma aa.bK {α β γ αΓ βΓ γΓ:Type} [Finite βΓ] [Finite γΓ]
  {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ} {ec:γ→ Z9 γΓ} {f₁:α→β} {f₂:α→γ}
  (hf₁:aa ea eb f₁) (hf₂:aa ea ec f₂):
  aa ea (aI eb ec) (fun a↦(f₁ a,f₂ a)):=by
 let _:=Fintype.ofFinite βΓ
 let _:=Fintype.ofFinite γΓ
 obtain ⟨M⟩:=hf₁
 obtain ⟨N⟩:=hf₂
 let X:Z2 ea id (fun a=>eb (f₁ a)):={M with outputsFun:=M.outputsFun}
 let Y:Z2 ea id (fun a=>ec (f₂ a)):={N with outputsFun:=N.outputsFun}
 let Z:=iT.append (aX.bE X (bj.dy (Sum.inl:βΓ→βΓ⊕ γΓ))) (aX.bE Y (bj.dy Sum.inr))
 exact ⟨{Z with outputsFun:=Z.outputsFun}⟩
lemma iX.trans {α β γ αΓ βΓ γΓ:Type}
  {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ} {ec:γ→ Z9 γΓ}
  {L₁:Set α} {L₂:Set β} {L₃:Set γ}
  (h₁₂:iX ea eb L₁ L₂) (h₂₃:iX eb ec L₂ L₃):
  iX ea ec L₁ L₃:=by
 rcases h₁₂ with ⟨f,hf,hfL⟩;rcases h₂₃ with ⟨g,hg,hgL⟩
 exact ⟨g ∘ f,hf.comp hg,fun x↦(hfL x).trans (hgL (f x))⟩
lemma r9 {α β αΓ βΓ:Type} [Finite αΓ] [Finite βΓ]
  {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ}:
  aa (aI ea eb) ea Prod.fst:=fk ea eb
lemma zz {α β αΓ βΓ:Type} [Finite αΓ] [Finite βΓ]
  {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ}:
  aa (aI ea eb) eb Prod.snd:=fl ea eb
lemma aa.of_eq {α β αΓ βΓ:Type} {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ}
  {f g:α→β} (hf:aa ea eb f) (h:∀ x,f x=g x):
  aa ea eb g:=by have hfg:f=g:=funext h;rwa [←hfg]
lemma aa.lf {α β αΓ βΓ:Type} {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ}
  {f:α→β} {g:Z9 αΓ→ Z9 βΓ}
  (hg:aa (id:Z9 αΓ→ Z9 αΓ) (id:Z9 βΓ→ Z9 βΓ) g)
  (heq:∀ x,eb (f x)=g (ea x)):aa ea eb f:=by
 rcases kK.mp hg with ⟨M⟩
 exact kK.mpr
  ⟨{M with outputsFun:=fun a↦by simpa [heq a] using M.outputsFun (ea a)}⟩
lemma qr {αΓ βΓ:Type} [Finite αΓ] [Finite βΓ]
  (p:αΓ→ Z5 βΓ):
  aa (id:Z9 αΓ→ Z9 αΓ) (id:Z9 βΓ→ Z9 βΓ) (List.filterMap p):=by
 let _:=Fintype.ofFinite αΓ;let _:=Fintype.ofFinite βΓ
 refine ⟨aX.aq (aX.dC (fun x=>(p x).toList)) ?_⟩
 intro l
 induction l with
 | nil=>rfl
 | cons a l ih=>cases e:p a<;>simp [e,ih]
lemma nJ {αΓ βΓ:Type} [Finite αΓ] [Finite βΓ] (g:αΓ→βΓ):
  aa (id:Z9 αΓ→ Z9 αΓ) (id:Z9 βΓ→ Z9 βΓ) (List.map g):=
 (qr (some ∘ g)).of_eq fun L↦by
  induction L with  |  nil=>rfl | cons _ _ _=>simp
lemma aa.not {α αΓ:Type} {ea:α→ Z9 αΓ} {f:α→ Z4}
  (hf:aa ea encodeBool f):
  aa ea encodeBool (fun x↦!(f x)):=by
 obtain ⟨M⟩:=hf
 let N:=bj.e5 (p:=f) {M with outputsFun:=M.outputsFun}
 exact ⟨{N with outputsFun:=N.outputsFun}⟩
lemma aa.and {α αΓ:Type} {ea:α→ Z9 αΓ} {f g:α→ Z4}
  (hf:aa ea encodeBool f) (hg:aa ea encodeBool g):
  aa ea encodeBool (fun x↦f x && g x):=
 by
 obtain ⟨M⟩:=hf
 obtain ⟨N⟩:=hg
 let _:=M.tm.Γk₀Fin
 let _:=Fintype.ofEquiv _ M.inputAlphabet
 let H:=bj.bU (p:=f) (q:=g) {M with outputsFun:=M.outputsFun} {N with outputsFun:=N.outputsFun}
 exact ⟨{H with outputsFun:=H.outputsFun}⟩
lemma aa.ite {α β αΓ βΓ:Type} [Finite βΓ]
  {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ} {c:α→ Z4} {f g:α→β}
  (hc:aa ea encodeBool c) (hf:aa ea eb f)
  (hg:aa ea eb g):
  aa ea eb (fun x↦if c x then f x else g x):=by
 let _:=Fintype.ofFinite βΓ
 obtain ⟨M⟩:=hc
 obtain ⟨F⟩:=hf
 obtain ⟨G⟩:=hg
 let _:=M.tm.Γk₀Fin
 let _:=Fintype.ofEquiv _ M.inputAlphabet
 let H:=bh.fj (p:=c) (f:=eb ∘ f) (g:=eb ∘ g) {M with outputsFun:=M.outputsFun} {F with outputsFun:=F.outputsFun} {G with outputsFun:=G.outputsFun}
 refine ⟨{H with outputsFun:=fun a=>?_}⟩
 have r:=H.outputsFun a
 cases e:c a<;>simpa [e] using r
lemma jR {α αΓ:Type} [Finite αΓ] (ea:α→ Z9 αΓ):
  aa ea ah (fun x↦(ea x).length):=by
 let _:=Fintype.ofFinite αΓ;exact ⟨aT.size ea⟩
lemma lU:
  aa (aI ah ah) ah (fun p↦p.1+p.2):=by
 obtain ⟨F⟩:=fk ah ah
 obtain ⟨G⟩:=fl ah ah
 let H:=aT.add F G
 exact ⟨{H with outputsFun:=H.outputsFun}⟩
lemma lY:
  aa (aI ah ah) ah (fun p↦p.1*p.2):=by
 obtain ⟨F⟩:=fk ah ah
 obtain ⟨G⟩:=fl ah ah
 let H:=aT.mul F G
 exact ⟨{H with outputsFun:=H.outputsFun}⟩
lemma qu:
  aa (aI ah ah) encodeBool
   (fun p↦decide (p.1< p.2)):=by
 obtain ⟨F⟩:=fk ah ah
 obtain ⟨G⟩:=fl ah ah
 let H:=aT.lt F G
 exact ⟨{H with outputsFun:=H.outputsFun}⟩
lemma lV:
  aa (aI ah ah) encodeBool
   (fun p↦decide (p.1=p.2)):=by
 obtain ⟨F⟩:=fk ah ah
 obtain ⟨G⟩:=fl ah ah
 let H:=aT.bu F G
 exact ⟨{H with outputsFun:=H.outputsFun}⟩
lemma nL:
  aa (aI ah ah) ah (fun p↦p.1-p.2):=by
 obtain ⟨F⟩:=fk ah ah
 obtain ⟨G⟩:=fl ah ah
 let H:=aT.sub F G
 exact ⟨{H with outputsFun:=H.outputsFun}⟩
lemma qo:
  aa (aI ah ah) ah (fun p↦p.1/p.2):=by
 obtain ⟨F⟩:=fk ah ah
 obtain ⟨G⟩:=fl ah ah
 let H:=aT.div F G
 exact ⟨{H with outputsFun:=H.outputsFun}⟩
lemma vA:
  aa (aI ah ah) ah (fun p↦p.1%p.2):=by
 obtain ⟨F⟩:=fk ah ah
 obtain ⟨G⟩:=fl ah ah
 let H:=aT.mod F G
 exact ⟨{H with outputsFun:=H.outputsFun}⟩
lemma qq {α αΓ:Type} [Finite αΓ] (ea:α→ Z9 αΓ)
  (q:Z6 ℕ):aa ea ah (fun x↦q.eval (ea x).length):=by
 let _:=Fintype.ofFinite αΓ
 induction q using Polynomial.induction_on' with
 | add r s hr hs=>
  exact ((hr.bK hs).comp lU).of_eq fun x=>by simp
 | monomial k c=>
  simp only [Polynomial.eval_monomial]
  induction k with
  | zero=>simpa using i9 ea ah c
  | succ k ih=>
   exact ((ih.bK (jR ea)).comp lY).of_eq fun x=>by simp [pow_succ,mul_assoc]
lemma sT (b:Z4):
  aa ah (id:Z9 Z4→ Z9 Z4) (fun n↦List.replicate n b):=
 (nJ (fun _:Unit↦b)).lf fun n↦by simp [ah]
lemma lX:
  aa (aI (id:Z9 Z4→ Z9 Z4) (id:Z9 Z4→ Z9 Z4))
   (id:Z9 Z4→ Z9 Z4) (fun p↦p.1++p.2):=
 (nJ (Sum.elim id id:Z4⊕ Z4→ Z4)).lf fun ⟨_,_⟩↦by
  simp [nZ,Function.comp_def]
lemma qt:
  aa (aI ah encodeBool) (id:Z9 Z4→ Z9 Z4)
   (fun p↦List.replicate p.1 p.2):=
 (aa.ite zz (r9.comp (sT true))
  (r9.comp (sT false))).of_eq fun ⟨_,b⟩↦by cases b<;>rfl
lemma qs:
  aa (aI (id:Z9 Z4→ Z9 Z4) ah) encodeBool
   (fun p↦p.1.getD p.2 false):=by
 obtain ⟨F⟩:=fk (id:Z9 Z4→ Z9 Z4) ah
 obtain ⟨G⟩:=fl (id:Z9 Z4→ Z9 Z4) ah
 let H:=fz.cT F G
 refine ⟨{H with outputsFun:=fun p=>?_}⟩
 simpa [List.getD,encodeBool] using H.outputsFun p
lemma aa.kD {α αΓ:Type} {ea:α→ Z9 αΓ}
  {bound:α→ℕ} {f:α×ℕ→ Z9 Z4}
  (hbound:aa ea ah bound)
  (hf:aa (aI ea ah) (id:Z9 Z4→ Z9 Z4) f):
  aa ea (id:Z9 Z4→ Z9 Z4)
   (fun x↦(List.range (bound x)).flatMap (fun i↦f (x,i))):=by
 obtain ⟨B⟩:=hbound
 obtain ⟨F⟩:=hf
 let _:=B.tm.Γk₀Fin
 let _:=Fintype.ofEquiv _ B.inputAlphabet
 let A:Z2 (aA.aH ea bound) id (fun q=>f (q.1,q.2.val)):=
  {F with outputsFun:=fun q=>by simpa [aA.aH,cA,aI,ah,dV] using F.outputsFun (q.1,q.2.val)}
 exact ⟨aX.aq (fs B A) (fun x=>mc _ (fun i=>f (x,i)))⟩
lemma aa.qz {α αΓ:Type} {ea:α→ Z9 αΓ}
  {bound:α→ℕ} {P:α×ℕ→ Z4}
  (hbound:aa ea ah bound)
  (hP:aa (aI ea ah) encodeBool P):
  aa ea ah
   (fun x↦((List.range (bound x)).filter (fun i↦P (x,i))).length):=by
 obtain ⟨B⟩:=hbound
 obtain ⟨F⟩:=hP
 let _:=B.tm.Γk₀Fin
 let _:=Fintype.ofEquiv _ B.inputAlphabet
 let A:bj.bC (aA.aH ea bound) (fun q=>P (q.1,q.2.val)):=
  {F with outputsFun:=fun q=>by simpa [aA.aH,cA,aI,ah,dV,encodeBool] using F.outputsFun (q.1,q.2.val)}
 refine aa.of_eq ⟨aT.count B A⟩ ?_
 intro x
 have h:(List.finRange (bound x)).map Fin.val=List.range (bound x):=by
  apply List.ext_getElem<;>simp
 rw [←h,List.filter_map,List.length_map,List.countP_eq_length_filter]
 rfl
end Computability
section PLM56
section
open Computability
namespace PaperLib.Computability
lemma jq {α αΓ:Type} {ea:α→ Z9 αΓ} {f g:α→ Z9 Z4}
  (hf:aa ea (id:Z9 Z4→ Z9 Z4) f)
  (hg:aa ea (id:Z9 Z4→ Z9 Z4) g):
  aa ea (id:Z9 Z4→ Z9 Z4) (fun x↦f x++g x):=
 (hf.bK hg).comp lX
lemma sg {α αΓ:Type} {ea:α→ Z9 αΓ} {fn:α→ℕ} {fb:α→ Z4}
  (hfn:aa ea ah fn)
  (hfb:aa ea encodeBool fb):
  aa ea (id:Z9 Z4→ Z9 Z4) (fun x↦List.replicate (fn x) (fb x)):=
 (hfn.bK hfb).comp qt
end PaperLib.Computability
end
end PLM56
open Finset Function Relation
variable {V:Type*}
variable {V:Type*}
variable {V:Type*}
variable {V:Type*}
variable {V:Type*}
variable {V:Type*} [Z1 V]
variable {V W:Type*}
open Function
variable {V W:Type*}
open Finset
variable {V:Type*}
variable {V:Type*}
variable {V:Type*}
open Finset Function Relation
variable {V:Type*}
variable {V:Type*}
variable {V:Type*}
variable {V W:Type*}
variable {V:Type*}
variable {α β αΓ βΓ:Type} {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ}
section PLM44
section
namespace Computability
def aR (k:ℕ):Z9 Z4:=List.replicate k true++[false]
lemma n0 (k:ℕ):aR k=List.replicate k true++[false]:=rfl
@[simp] lemma xW (k:ℕ):(aR k).length=k+1:=by
 simp [aR]
end Computability
end
end PLM44
section PLM45
section
namespace Computability
lemma aa.rY {α β αΓ βΓ:Type} {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ}
  {f:α→β} {g:α→ Z9 βΓ}
  (hg:aa ea (id:Z9 βΓ→ Z9 βΓ) g)
  (heq:∀ x,eb (f x)=g x):aa ea eb f:=by
 rcases kK.mp hg with ⟨M⟩
 exact kK.mpr
  ⟨{tm:=M.tm,inputAlphabet:=M.inputAlphabet,outputAlphabet:=M.outputAlphabet,time:=M.time,outputsFun:=fun a↦by simpa [heq a] using M.outputsFun a}⟩
section LocalCombinators
variable {α β αΓ βΓ:Type} {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ}
lemma kk [Finite αΓ] [Finite βΓ]:
  aa (aI ea eb) ea Prod.fst:=fk ea eb
lemma lc [Finite αΓ] [Finite βΓ]:
  aa (aI ea eb) eb Prod.snd:=fl ea eb
lemma r7 [Finite αΓ] [Finite βΓ] (b:β):
  aa ea eb (fun _↦b):=i9 ea eb b
lemma zc {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea encodeBool (fun x↦decide (f x=g x)):=
 (hf.bK hg).comp lV
lemma y5 {f g:α→ Z9 Z4} (hf:aa ea id f)
  (hg:aa ea id g):
  aa ea (id:Z9 Z4→ Z9 Z4) (fun x↦f x++g x):=
 (hf.bK hg).comp lX
lemma sa {f:α→ Z9 Z4} {g:α→ℕ} (hf:aa ea id f)
  (hg:aa ea ah g):
  aa ea encodeBool (fun x↦(f x).getD (g x) false):=
 (hf.bK hg).comp qs
end LocalCombinators
def fp (L:Z9 Z4) (p:ℕ):ℕ:=
 ((List.range p).filter (fun q↦!(L.getD q false))).length
lemma n4 (L:Z9 Z4) (p:ℕ):
  fp L p=((List.range p).filter (fun q↦!(L.getD q false))).length:=rfl
def gQ (L:Z9 Z4) (r:ℕ):ℕ:=
 ((List.range L.length).filter (fun p↦L.getD p false && decide (fp L p=r))).length
lemma rV (L:Z9 Z4) (r:ℕ):
  gQ L r=
   ((List.range L.length).filter
    (fun p↦L.getD p false && decide (fp L p=r))).length:=rfl
lemma rz (a b:ℕ):
  List.range (a+b)=List.range a++(List.range b).map (a+·):=by
 induction b with
 | zero=>simp
 | succ b ih=>
  rw [show a+(b+1)=(a+b)+1 by omega,List.range_succ,ih,List.range_succ,
   List.map_append,List.map_cons,List.map_nil,List.append_assoc]
lemma q4 (k:ℕ) (rest:Z9 Z4) {q:ℕ} (hq:q< k):
  (aR k++rest).getD q false=true:=by
 rw [n0,List.append_assoc,List.getD_eq_getElem?_getD,
  List.getElem?_append_left (by simp [hq]),List.getElem?_replicate]
 simp [hq]
lemma q3 (k:ℕ) (rest:Z9 Z4):
  (aR k++rest).getD k false=false:=by
 rw [n0,List.append_assoc,List.singleton_append,List.getD_eq_getElem?_getD,
  List.getElem?_append_right (by simp)]
 simp
lemma q2 (k:ℕ) (rest:Z9 Z4) (q:ℕ):
  (aR k++rest).getD (k+1+q) false=rest.getD q false:=by
 rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
  List.getElem?_append_right (by simp)]
 simp [show k+1+q-(k+1)=q by omega]
lemma n5 (k:ℕ) (rest:Z9 Z4) {p:ℕ}
  (hp:p≤ k):fp (aR k++rest) p=0:=by
 rw [n4,List.length_eq_zero_iff,List.filter_eq_nil_iff]
 intro q hq
 have hqk:q< k:=(List.mem_range.mp hq).trans_le hp
 rw [q4 k rest hqk]
 simp
lemma qR (k:ℕ) (rest:Z9 Z4) (q:ℕ):
  fp (aR k++rest) (k+1+q)=fp rest q+1:=by
 rw [n4,rz (k+1) q,List.range_succ,List.filter_append,
  List.filter_append,List.length_append,List.length_append]
 have h1:((List.range k).filter fun i↦!((aR k++rest).getD i false)).length=
   0:=n5 k rest le_rfl
 have h2:([k].filter fun i↦!((aR k++rest).getD i false)).length=1:=by
  rw [List.filter_cons,q3]
  simp
 have h3:(((List.range q).map (k+1+·)).filter
   fun i↦!((aR k++rest).getD i false)).length=fp rest q:=by
  rw [List.filter_map,List.length_map,n4]
  congr 1;refine List.filter_congr fun i _↦?_
  dsimp only [Function.comp_def]
  rw [q2]
 omega
lemma yH (k:ℕ) (rest:Z9 Z4) (r:ℕ):
  gQ (aR k++rest) r=
   match r with  |  0=>k | r'+1=>gQ rest r':=by
 rw [rV,List.length_append,xW,rz (k+1),
  List.range_succ,List.filter_append,List.filter_append,List.length_append,
  List.length_append]
 have hmid:([k].filter fun p↦(aR k++rest).getD p false &&
   decide (fp (aR k++rest) p=r)).length=0:=by
  rw [List.filter_cons,q3]
  simp
 cases r with
 | zero=>
  have hpre:((List.range k).filter fun p↦(aR k++rest).getD p false &&
    decide (fp (aR k++rest) p=0)).length=k:=by
   rw [List.filter_eq_self.mpr fun p hp↦?_,List.length_range]
   have hpk:p< k:=List.mem_range.mp hp
   rw [q4 k rest hpk,
    n5 k rest hpk.le]
   rfl
  have hpost:(((List.range rest.length).map (k+1+·)).filter fun p↦
    (aR k++rest).getD p false &&
     decide (fp (aR k++rest) p=0)).length=0:=by
   rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
   intro p hp
   rcases List.mem_map.mp hp with ⟨q,_,rfl⟩
   simp [qR]
  dsimp only;omega
 | succ r'=>
  have hpre:((List.range k).filter fun p↦(aR k++rest).getD p false &&
    decide (fp (aR k++rest) p=r'+1)).length=0:=by
   rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
   intro p hp
   have hpk:p< k:=List.mem_range.mp hp
   simp [n5 k rest hpk.le]
  have hpost:(((List.range rest.length).map (k+1+·)).filter fun p↦
    (aR k++rest).getD p false &&
     decide (fp (aR k++rest) p=r'+1)).length=
    gQ rest r':=by
   rw [List.filter_map,List.length_map,rV]
   congr 1;refine List.filter_congr fun q _↦?_
   dsimp only [Function.comp_def]
   rw [q2,qR]
   simp
  dsimp only;omega
@[simp] lemma yI (ts:Z9 ℕ) (r:ℕ):
  gQ (ts.flatMap aR) r=ts.getD r 0:=by
 induction ts generalizing r with
 | nil=>simp [gQ]
 | cons k ts ih=>
  rw [List.flatMap_cons,yH]
  cases r with
  | zero=>rfl
  | succ r'=>exact ih r'
lemma vz:
  aa (aI (id:Z9 Z4→ Z9 Z4) ah) ah
   (fun p↦fp p.1 p.2):=
 lc.qz (sa (kk.comp kk) lc).not
lemma qv:
  aa (aI (id:Z9 Z4→ Z9 Z4) ah) ah
   (fun p↦gQ p.1 p.2):=by
 let enc:=aI (id:Z9 Z4→ Z9 Z4) ah
 have hbound:aa enc ah (fun p:Z9 Z4×ℕ↦p.1.length):=
  kk.comp (jR (id:Z9 Z4→ Z9 Z4))
 have hL:aa (aI enc ah) (id:Z9 Z4→ Z9 Z4)
   (fun q:(Z9 Z4×ℕ)×ℕ↦q.1.1):=kk.comp kk
 have hr:aa (aI enc ah) ah
   (fun q:(Z9 Z4×ℕ)×ℕ↦q.1.2):=kk.comp lc
 have hfb:aa (aI enc ah) ah
   (fun q:(Z9 Z4×ℕ)×ℕ↦fp q.1.1 q.2):=
  (hL.bK lc).comp vz
 exact hbound.qz ((sa hL lc).and (zc hfb hr))
lemma qp:
  aa ah (id:Z9 Z4→ Z9 Z4) aR:=
 y5 (((lW ah).bK (r7 true)).comp
  qt) (r7 [false])
end Computability
end
end PLM45
section PLM46
section
namespace Computability
abbrev lJ (n:ℕ):Type:=Fin n×Z4
abbrev gi (n:ℕ):Type:=lJ n×lJ n×lJ n
namespace gi
def jE {n:ℕ} (c:gi n) (τ:Fin n→ Z4):Prop:=
 τ c.1.1=c.1.2∨τ c.2.1.1=c.2.1.2∨τ c.2.2.1=c.2.2.2
@[simp] lemma s5 {n:ℕ} {c:gi n} {τ:Fin n→ Z4}:
  c.jE τ↔τ c.1.1=c.1.2∨τ c.2.1.1=c.2.1.2∨τ c.2.2.1=c.2.2.2:=Iff.rfl
instance instDecidableSatisfies {n:ℕ} (c:gi n) (τ:Fin n→ Z4):
  Decidable (c.jE τ):=
 inferInstanceAs (Decidable (τ c.1.1=c.1.2∨τ c.2.1.1=c.2.1.2∨τ c.2.2.1=c.2.2.2))
end gi
structure bf where
 numVars:ℕ
 ak:Z9 (gi numVars)
 deriving DecidableEq
lemma bf.ext {Φ₁ Φ₂:bf}
  (hn:Φ₁.numVars=Φ₂.numVars) (hc:HEq Φ₁.ak Φ₂.ak):Φ₁=Φ₂:=by
 cases Φ₁;cases Φ₂;simp only at hn hc;subst hn;cases hc;rfl
namespace bf
def iU (Φ:bf):Prop:=
 ∃ τ:Fin Φ.numVars→ Z4,∀ c∈Φ.ak,c.jE τ
@[simp] lemma xB {Φ:bf}:
  Φ.iU↔∃ τ:Fin Φ.numVars→ Z4,∀ c∈Φ.ak,c.jE τ:=Iff.rfl
instance instDecidableIsSatisfiable (Φ:bf):Decidable Φ.iU:=
 inferInstanceAs (Decidable (∃ τ:Fin Φ.numVars→ Z4,∀ c∈Φ.ak,c.jE τ))
end bf
def pE:Set bf:={Φ | Φ.iU}
@[simp] lemma rH {Φ:bf}:
  Φ∈pE↔Φ.iU:=Iff.rfl
def bJ (Φ:bf):Z9 Z4:=
 aR Φ.numVars++Φ.ak.flatMap fun c↦
  aR c.1.1.1++aR (cond c.1.2 1 0)++
  aR c.2.1.1.1++aR (cond c.2.1.2 1 0)++
  aR c.2.2.1.1++aR (cond c.2.2.2 1 0)
lemma qM (Φ:bf):
  bJ Φ=aR Φ.numVars++Φ.ak.flatMap fun c↦
   aR c.1.1.1++aR (cond c.1.2 1 0)++
   aR c.2.1.1.1++aR (cond c.2.1.2 1 0)++
   aR c.2.2.1.1++aR (cond c.2.2.2 1 0):=rfl
def jP {n:ℕ} (c:gi n):Z9 ℕ:=
 [c.1.1.1,cond c.1.2 1 0,c.2.1.1.1,cond c.2.1.2 1 0,c.2.2.1.1,cond c.2.2.2 1 0]
def lu (Φ:bf):Z9 ℕ:=
 Φ.numVars::Φ.ak.flatMap jP
lemma qN (Φ:bf):
  bJ Φ=(lu Φ).flatMap aR:=by
 rw [qM,lu,List.flatMap_cons,List.flatMap_assoc]
 congr 1;exact List.flatMap_congr fun _ _↦by simp [jP,List.append_assoc]
lemma wF (ts:Z9 ℕ):
  (ts.flatMap aR).filterMap (fun b↦if b then none else some ())=
   ah ts.length:=by
 induction ts with
 | nil=>simp [BI]
 | cons k ts ih=>
  have hrep:(List.replicate k true).filterMap (fun b↦if b then none else some ())=[]:=by
   induction k with  |  zero=>rfl | succ k ihk=>simp [List.replicate_succ,ihk]
  rw [List.flatMap_cons,List.filterMap_append,n0,List.filterMap_append,hrep,
   ih,List.length_cons,BH];rfl
lemma wE (Φ:bf):
  (bJ Φ).filterMap (fun b↦if b then none else some ())=
   ah (1+6*Φ.ak.length):=by
 rw [qN,wF]
 congr 1;simp [lu,jP,List.length_flatMap,List.map_const',
  List.sum_replicate,Nat.add_comm,Nat.mul_comm]
lemma wN {α:Type*} (f:α→ Z9 ℕ) (hf:∀ a,(f a).length=6)
  (L:Z9 α) (j r:ℕ) (hr:r<6):
  (L.flatMap f).getD (6*j+r) 0=(L[j]?.map fun a↦(f a).getD r 0).getD 0:=by
 induction L generalizing j with
 | nil=>simp
 | cons a as ih=>
  rw [List.flatMap_cons,List.getD_eq_getElem?_getD]
  cases j with
  | zero=>
   rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rw [hf];omega)]
   simp [List.getD_eq_getElem?_getD]
  | succ j'=>
   rw [List.getElem?_append_right (by rw [hf];omega),
    show 6*(j'+1)+r-(f a).length=6*j'+r by rw [hf];omega,
    ← List.getD_eq_getElem?_getD,ih j'];rfl
lemma rW (Φ:bf) (r:ℕ):
  gQ (bJ Φ) r=(lu Φ).getD r 0:=by
 rw [qN,yI]
lemma nS (b:Z4):decide ((cond b 1 0:ℕ)=1)=b:=by
 cases b<;>rfl
lemma qh (Φ:bf) (j r:ℕ) (hr:r<6):
  gQ (bJ Φ) (6*j+(r+1))=
   (Φ.ak[j]?.map fun c↦(jP c).getD r 0).getD 0:=by
 rw [show 6*j+(r+1)=(6*j+r)+1 by omega,rW,
  lu,List.getD_cons_succ,wN _ (fun _↦rfl) Φ.ak j r hr]
section LocalCombinators
variable {α β αΓ βΓ:Type} {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ}
lemma ze [Finite αΓ] [Finite βΓ]:
  aa (aI ea eb) ea Prod.fst:=fk ea eb
lemma zA [Finite αΓ] [Finite βΓ]:
  aa (aI ea eb) eb Prod.snd:=fl ea eb
lemma hA [Finite αΓ] [Finite βΓ] (b:β):
  aa ea eb (fun _↦b):=i9 ea eb b
lemma r3 {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea ah (fun x↦f x+g x):=
 (hf.bK hg).comp lU
lemma zi {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea ah (fun x↦f x*g x):=
 (hf.bK hg).comp lY
lemma zB {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea ah (fun x↦f x-g x):=
 (hf.bK hg).comp nL
lemma zb {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea ah (fun x↦f x/g x):=
 (hf.bK hg).comp qo
lemma zd {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea encodeBool (fun x↦decide (f x=g x)):=
 (hf.bK hg).comp lV
lemma mM {f g:α→ Z9 Z4} (hf:aa ea id f)
  (hg:aa ea id g):
  aa ea (id:Z9 Z4→ Z9 Z4) (fun x↦f x++g x):=
 (hf.bK hg).comp lX
end LocalCombinators
lemma tu:
  aa bJ (id:Z9 Z4→ Z9 Z4) bJ:=
 (lW (id:Z9 Z4→ Z9 Z4)).lf fun _↦rfl
lemma vC:
  aa bJ ah (fun Φ↦Φ.numVars):=
 ((tu.bK (hA 0)).comp qv).of_eq
  fun Φ↦rW Φ 0
lemma vB:
  aa bJ ah (fun Φ↦Φ.ak.length):=by
 have htok:aa bJ ah (fun Φ↦1+6*Φ.ak.length):=
  (qr (fun b:Z4↦if b then none else some ())).lf
   fun Φ↦(wE Φ).symm
 exact (zb (zB htok (hA 1)) (hA 6)).of_eq fun _↦by omega
lemma qn (off:ℕ):
  aa (aI bJ ah) ah
   (fun p↦gQ (bJ p.1) (6*p.2+off)):=
 ((ze.comp tu).bK
  (r3 (zi (hA 6) zA) (hA off))).comp qv
def jM (Φ:bf) (j:ℕ):ℕ:=(Φ.ak[j]?.map fun c↦c.1.1.1).getD 0
def i3 (Φ:bf) (j:ℕ):Z4:=
 (Φ.ak[j]?.map fun c↦c.1.2).getD false
def jN (Φ:bf) (j:ℕ):ℕ:=(Φ.ak[j]?.map fun c↦c.2.1.1.1).getD 0
def i4 (Φ:bf) (j:ℕ):Z4:=
 (Φ.ak[j]?.map fun c↦c.2.1.2).getD false
def jO (Φ:bf) (j:ℕ):ℕ:=(Φ.ak[j]?.map fun c↦c.2.2.1.1).getD 0
def i5 (Φ:bf) (j:ℕ):Z4:=
 (Φ.ak[j]?.map fun c↦c.2.2.2).getD false
lemma uH (Φ:bf) (j:ℕ):
  i3 Φ j=(Φ.ak[j]?.map fun c↦c.1.2).getD false:=rfl
lemma uK (Φ:bf) (j:ℕ):
  i4 Φ j=(Φ.ak[j]?.map fun c↦c.2.1.2).getD false:=rfl
lemma uN (Φ:bf) (j:ℕ):
  i5 Φ j=(Φ.ak[j]?.map fun c↦c.2.2.2).getD false:=rfl
@[simp] lemma uJ {Φ:bf} {j:ℕ}
  (hj:j<Φ.ak.length):jM Φ j=(Φ.ak[j]'hj).1.1.val:=by
 simp [jM,List.getElem?_eq_getElem hj]
@[simp] lemma uI {Φ:bf} {j:ℕ}
  (hj:j<Φ.ak.length):i3 Φ j=(Φ.ak[j]'hj).1.2:=by
 simp [i3,List.getElem?_eq_getElem hj]
@[simp] lemma uM {Φ:bf} {j:ℕ}
  (hj:j<Φ.ak.length):jN Φ j=(Φ.ak[j]'hj).2.1.1.val:=by
 simp [jN,List.getElem?_eq_getElem hj]
@[simp] lemma uL {Φ:bf} {j:ℕ}
  (hj:j<Φ.ak.length):i4 Φ j=(Φ.ak[j]'hj).2.1.2:=by
 simp [i4,List.getElem?_eq_getElem hj]
@[simp] lemma uP {Φ:bf} {j:ℕ}
  (hj:j<Φ.ak.length):jO Φ j=(Φ.ak[j]'hj).2.2.1.val:=by
 simp [jO,List.getElem?_eq_getElem hj]
@[simp] lemma uO {Φ:bf} {j:ℕ}
  (hj:j<Φ.ak.length):i5 Φ j=(Φ.ak[j]'hj).2.2.2:=by
 simp [i5,List.getElem?_eq_getElem hj]
lemma o0 (r:ℕ) (hr:r<6) (f:bf→ℕ→ℕ)
  (hf:∀ Φ j,f Φ j=(Φ.ak[j]?.map fun c↦(jP c).getD r 0).getD 0):
  aa (aI bJ ah) ah
   (fun p↦f p.1 p.2):=
 (qn (r+1)).of_eq fun ⟨Φ,j⟩↦by
  rw [hf,qh Φ j r hr]
lemma oZ (r:ℕ) (hr:r<6) (f:bf→ℕ→ Z4)
  (hf:∀ Φ j,f Φ j=decide ((Φ.ak[j]?.map fun c↦(jP c).getD r 0).getD 0=1)):
  aa (aI bJ ah) encodeBool
   (fun p↦f p.1 p.2):=
 (zd (qn (r+1)) (hA 1)).of_eq fun ⟨Φ,j⟩↦by
  dsimp only;rw [hf,qh Φ j r hr]
lemma vo:
  aa (aI bJ ah) ah
   (fun p↦jM p.1 p.2):=o0 0 (by omega) jM fun _ _↦rfl
lemma vm:
  aa (aI bJ ah) encodeBool
   (fun p↦i3 p.1 p.2):=oZ 1 (by omega) i3 fun Φ j↦by
 rw [uH];cases Φ.ak[j]?<;>[rfl;exact (nS _).symm]
lemma vq:
  aa (aI bJ ah) ah
   (fun p↦jN p.1 p.2):=o0 2 (by omega) jN fun _ _↦rfl
lemma vp:
  aa (aI bJ ah) encodeBool
   (fun p↦i4 p.1 p.2):=oZ 3 (by omega) i4 fun Φ j↦by
 rw [uK];cases Φ.ak[j]?<;>[rfl;exact (nS _).symm]
lemma vu:
  aa (aI bJ ah) ah
   (fun p↦jO p.1 p.2):=o0 4 (by omega) jO fun _ _↦rfl
lemma vr:
  aa (aI bJ ah) encodeBool
   (fun p↦i5 p.1 p.2):=oZ 5 (by omega) i5 fun Φ j↦by
 rw [uN];cases Φ.ak[j]?<;>[rfl;exact (nS _).symm]
abbrev dp (M:ℕ):Type:=(Fin M⊕ ℕ)×Z4
abbrev fd (M:ℕ):Type:=dp M×dp M×dp M
def cH {M:ℕ} (w:Fin M→ Z4) (aux:ℕ→ Z4) (l:dp M):Z4:=
 (match l.1 with  |  .inl i=>w i | .inr a=>aux a)==l.2
@[simp] lemma Ca {M:ℕ} (w:Fin M→ Z4) (aux:ℕ→ Z4)
  (i:Fin M) (p:Z4):cH w aux (.inl i,p)=(w i==p):=rfl
@[simp] lemma Cb {M:ℕ} (w:Fin M→ Z4) (aux:ℕ→ Z4)
  (a:ℕ) (p:Z4):cH w aux (.inr a,p)=(aux a==p):=rfl
def db {M:ℕ} (w:Fin M→ Z4) (aux:ℕ→ Z4)
  (ls:Z9 (dp M)):Z4:=ls.any (cH w aux)
def eB {M:ℕ} (w:Fin M→ Z4) (aux:ℕ→ Z4) (c:fd M):Z4:=
 cH w aux c.1||cH w aux c.2.1||cH w aux c.2.2
def dx {M:ℕ} (k:ℕ) (l:dp M):Prop:=
 match l.1 with  |  .inl _=>True | .inr a=>a< k
@[simp] lemma Ce {M:ℕ} (k:ℕ) (i:Fin M) (p:Z4):
  dx (M:=M) k (.inl i,p)↔True:=Iff.rfl
@[simp] lemma Cf {M:ℕ} (k a:ℕ) (p:Z4):
  dx (M:=M) k (.inr a,p)↔a< k:=Iff.rfl
def fB {M:ℕ} (k:ℕ) (c:fd M):Prop:=
 dx k c.1∧dx k c.2.1∧dx k c.2.2
@[simp] lemma B7 {M:ℕ} {k:ℕ} {c:fd M}:
  fB k c↔dx k c.1∧dx k c.2.1∧dx k c.2.2:=Iff.rfl
lemma jg {M:ℕ} {k₁ k₂:ℕ} (h:k₁≤ k₂) {l:dp M}
  (hl:dx k₁ l):dx k₂ l:=by
 rcases l with ⟨i | a,p⟩<;>[trivial;exact lt_of_lt_of_le (show a< k₁ from hl) h]
lemma qg {M:ℕ} {k₁ k₂:ℕ} (h:k₁≤ k₂) {c:fd M}
  (hc:fB k₁ c):fB k₂ c:=
 ⟨jg h hc.1,jg h hc.2.1,jg h hc.2.2⟩
lemma ic {M:ℕ} {w:Fin M→ Z4} {a₁ a₂:ℕ→ Z4} {k:ℕ}
  (h:∀ j< k,a₁ j=a₂ j) {l:dp M} (hl:dx k l):
  cH w a₁ l=cH w a₂ l:=by
 rcases l with ⟨i | a,p⟩<;>[rfl;simp [cH,h a hl]]
lemma n1 {M:ℕ} {w:Fin M→ Z4} {a₁ a₂:ℕ→ Z4} {k:ℕ}
  (h:∀ j< k,a₁ j=a₂ j) {c:fd M} (hc:fB k c):
  eB w a₁ c=eB w a₂ c:=by
 simp only [eB,ic h hc.1,ic h hc.2.1,
  ic h hc.2.2]
lemma l5 {M:ℕ} {w:Fin M→ Z4} {a₁ a₂:ℕ→ Z4} {k:ℕ}
  (h:∀ j< k,a₁ j=a₂ j) {ls:Z9 (dp M)} (hls:∀ l∈ls,dx k l):
  db w a₁ ls=db w a₂ ls:=by
 induction ls with
 | nil=>rfl
 | cons l ls ih=>
  simp only [db,List.any_cons,ic h (hls l (List.mem_cons_self ..))]
  exact congrArg _ (ih fun l' hl'↦hls l' (List.mem_cons_of_mem _ hl'))
def f8 {M:ℕ} (ls:Z9 (dp M)) (nxt:ℕ):Z9 (fd M)×ℕ:=
 match ls with
 | []=>([((.inr nxt,true),(.inr nxt,true),(.inr nxt,true)),
      ((.inr nxt,false),(.inr nxt,false),(.inr nxt,false))],nxt+1)
 | [l]=>([(l,l,l)],nxt)
 | [l₁,l₂]=>([(l₁,l₂,l₂)],nxt)
 | [l₁,l₂,l₃]=>([(l₁,l₂,l₃)],nxt)
 | l₁::l₂::l₃::l₄::rest=>
  let res:=f8 ((.inr nxt,false)::l₃::l₄::rest) (nxt+1)
  ((l₁,l₂,(.inr nxt,true))::res.1,res.2)
termination_by ls.length
lemma py {M:ℕ} {ls:Z9 (dp M)} {c₀:fd M} {nxt:ℕ}
  (hc₀:fB nxt c₀) (hev:∀ (w:Fin M→ Z4) (aux:ℕ→ Z4),
   eB w aux c₀=db w aux ls):
  nxt≤ nxt∧(∀ c∈[c₀],fB nxt c)∧
  ∀ (w:Fin M→ Z4) (aux:ℕ→ Z4),
   (∃ aux',(∀ j< nxt,aux' j=aux j)∧∀ c∈[c₀],eB w aux' c=true)↔
    db w aux ls=true:=
 ⟨le_rfl,fun _ hc↦by rcases List.mem_singleton.mp hc with rfl;exact hc₀,
  fun w aux↦⟨fun ⟨aux',hpre,hall⟩↦by
    have h:=hall c₀ (List.mem_cons_self ..);rwa [n1 hpre hc₀,hev] at h,
   fun h↦⟨aux,fun _ _↦rfl,fun _ hc↦by
    rcases List.mem_singleton.mp hc with rfl;rwa [hev]⟩⟩⟩
lemma te {M:ℕ}:
  ∀ (ls:Z9 (dp M)) (nxt:ℕ),(∀ l∈ls,dx nxt l)→
   nxt≤(f8 ls nxt).2∧
   (∀ c∈(f8 ls nxt).1,fB (f8 ls nxt).2 c)∧
   ∀ (w:Fin M→ Z4) (aux:ℕ→ Z4),
    (∃ aux',(∀ j< nxt,aux' j=aux j)∧
     ∀ c∈(f8 ls nxt).1,eB w aux' c=true)↔
    db w aux ls=true
 | [],nxt,_=>by
  rw [f8];dsimp only;have hs:=Nat.lt_succ_self nxt
  refine ⟨by omega,fun c hc↦(List.mem_cons.mp hc).elim (·▸ ⟨hs,hs,hs⟩)
   (fun h↦(List.mem_singleton.mp h) ▸ ⟨hs,hs,hs⟩),
   fun w aux↦⟨fun ⟨aux',_,h⟩↦?_,fun h↦by simp [db] at h⟩⟩
  have h1:=h _ (List.mem_cons_self ..)
  have h2:=h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [eB,cH,Bool.or_self,beq_iff_eq] at h1 h2
  exact Bool.noConfusion (h1.symm.trans h2)
 | [l],nxt,hl=>by
  rw [f8];have h:=hl l (by simp)
  exact py ⟨h,h,h⟩ fun _ _↦by simp [eB,db]
 | [l₁,l₂],nxt,hl=>by
  rw [f8]
  exact py ⟨hl l₁ (by simp),hl l₂ (by simp),hl l₂ (by simp)⟩ fun _ _↦by
   simp [eB,db]
 | [l₁,l₂,l₃],nxt,hl=>by
  rw [f8]
  exact py ⟨hl l₁ (by simp),hl l₂ (by simp),hl l₃ (by simp)⟩ fun _ _↦by
   simp [eB,db,Bool.or_assoc]
 | l₁::l₂::l₃::l₄::rest,nxt,hl=>by
  have hlt:∀ l∈(.inr nxt,false)::l₃::l₄::rest,dx (nxt+1) l:=fun l h↦
   (List.mem_cons.mp h).elim (·▸ Nat.lt_succ_self nxt) fun hm↦
    jg (Nat.le_succ nxt) (hl l (by simp [hm]))
  have ⟨hle,hbound,hiff⟩:=
   te ((.inr nxt,false)::l₃::l₄::rest) (nxt+1) hlt
  have h1:=hl l₁ (by simp);have h2:=hl l₂ (by simp)
  have hfirst:fB (nxt+1) (l₁,l₂,(.inr nxt,true)):=
   ⟨jg (Nat.le_succ nxt) h1,jg (Nat.le_succ nxt) h2,Nat.lt_succ_self nxt⟩
  have htl_lt:∀ l∈l₃::l₄::rest,dx nxt l:=fun l hm↦hl l (by simp [hm])
  rw [f8];dsimp only
  refine ⟨by omega,fun c hc↦(List.mem_cons.mp hc).elim (·▸ qg hle hfirst)
   (hbound c),fun w aux↦⟨fun ⟨aux',hpre,hall⟩↦?_,fun hev↦?_⟩⟩
  ·have hhd:=hall _ (List.mem_cons_self ..)
   have htl:=(hiff w aux').mp ⟨aux',fun _ _↦rfl,
    fun c hc↦hall c (List.mem_cons_of_mem _ hc)⟩
   rw [db,List.any_cons] at htl
   rw [db,List.any_cons,List.any_cons,
    ic (fun j hj↦(hpre j hj).symm) h1,
    ic (fun j hj↦(hpre j hj).symm) h2,← db,
    ← l5 (w:=w) hpre htl_lt]
   change (cH w aux' l₁||cH w aux' l₂||(aux' nxt==true))=true
    at hhd
   change ((aux' nxt==false)||db w aux' (l₃::l₄::rest))=true at htl
   cases hax:aux' nxt
   ·rw [hax] at hhd
    cases h1':cH w aux' l₁
    ·cases h2':cH w aux' l₂
     ·rw [h1',h2'] at hhd;exact absurd hhd (by decide)
     ·simp
    ·simp
   ·rw [hax] at htl
    have htl':db w aux' (l₃::l₄::rest)=true:=htl
    rw [htl',Bool.or_true,Bool.or_true]
  ·let y:Z4:=!(cH w aux l₁||cH w aux l₂)
   let aux1:ℕ→ Z4:=Function.update aux nxt y
   have h1pre:∀ j< nxt,aux1 j=aux j:=fun j hj↦
    Function.update_of_ne (Nat.ne_of_lt hj) _ _
   have hsub_ev:db w aux1 ((.inr nxt,false)::l₃::l₄::rest)=true:=by
    rw [db,List.any_cons,← db,
     l5 (w:=w) h1pre htl_lt]
    change ((aux1 nxt==false)||db w aux (l₃::l₄::rest))=true
    rw [show aux1 nxt=y from Function.update_self nxt y aux]
    rw [db,List.any_cons,List.any_cons,← db] at hev;dsimp only [y]
    cases h1v:cH w aux l₁
    ·cases h2v:cH w aux l₂
     ·rw [h1v,h2v] at hev;exact hev
     ·rfl
    ·cases cH w aux l₂<;>rfl
   obtain ⟨aux',hpre',hall'⟩:=(hiff w aux1).mpr hsub_ev
   refine ⟨aux',fun j hj↦(hpre' j (by omega)).trans (h1pre j hj),fun c hc↦?_⟩
   rcases List.mem_cons.mp hc with rfl | hc
   ·rw [n1 hpre' hfirst,eB,
     ic h1pre h1,ic h1pre h2]
    change (_||_||(aux1 nxt==true))=true
    rw [show aux1 nxt=y from Function.update_self nxt y aux];dsimp only [y]
    cases cH w aux l₁<;>cases cH w aux l₂<;>rfl
   ·exact hall' c hc
termination_by ls=>ls.length
def iJ {M:ℕ}:Z9 (Z9 (dp M))→ℕ→ Z9 (fd M)×ℕ
 | [],nxt=>([],nxt)
 | cl::cls,nxt=>
  let r1:=f8 cl nxt;let r2:=iJ cls r1.2;(r1.1++r2.1,r2.2)
lemma AZ {M:ℕ} (cls:Z9 (Z9 (dp M))):
  ∀ nxt,(∀ cl∈cls,∀ l∈cl,dx nxt l)→
   nxt≤(iJ cls nxt).2∧
   (∀ c∈(iJ cls nxt).1,fB (iJ cls nxt).2 c)∧
   ∀ (w:Fin M→ Z4) (aux:ℕ→ Z4),
    (∃ aux',(∀ j< nxt,aux' j=aux j)∧
     ∀ c∈(iJ cls nxt).1,eB w aux' c=true)↔
    ∀ cl∈cls,db w aux cl=true:=by
 induction cls with
 | nil=>
  exact fun _ _↦⟨le_rfl,fun _ h↦(List.not_mem_nil h).elim,fun _ aux↦
   ⟨fun _ _ h↦(List.not_mem_nil h).elim,
    fun _↦⟨aux,fun _ _↦rfl,fun _ h↦(List.not_mem_nil h).elim⟩⟩⟩
 | cons cl cls ih=>
  intro nxt hlt
  have ⟨hle1,hb1,hiff1⟩:=te cl nxt (hlt cl (List.mem_cons_self ..))
  have ⟨hle2,hb2,hiff2⟩:=ih (f8 cl nxt).2 fun c hc l hl↦
   jg hle1 (hlt c (List.mem_cons_of_mem _ hc) l hl)
  refine ⟨le_trans hle1 hle2,fun c hc↦(List.mem_append.mp hc).elim
   (fun h↦qg hle2 (hb1 c h)) (hb2 c),fun w aux↦⟨?_,?_⟩⟩
  ·rintro ⟨aux',hpre,hall⟩ c hc
   rcases List.mem_cons.mp hc with rfl | hc
   ·exact (hiff1 w aux).mp ⟨aux',hpre,fun g hg↦hall g (List.mem_append_left _ hg)⟩
   ·have hsub:=(hiff2 w aux').mp
     ⟨aux',fun _ _↦rfl,fun g hg↦hall g (List.mem_append_right _ hg)⟩ c hc
    rwa [l5 hpre (hlt c (List.mem_cons_of_mem _ hc))] at hsub
  ·intro hall
   obtain ⟨aux1,hpre1,hall1⟩:=(hiff1 w aux).mpr (hall cl (List.mem_cons_self ..))
   obtain ⟨aux2,hpre2,hall2⟩:=(hiff2 w aux1).mpr fun c hc↦by
    rw [l5 hpre1 (hlt c (List.mem_cons_of_mem _ hc))]
    exact hall c (List.mem_cons_of_mem _ hc)
   refine ⟨aux2,fun j hj↦(hpre2 j (lt_of_lt_of_le hj hle1)).trans (hpre1 j hj),fun c hc↦?_⟩
   rcases List.mem_append.mp hc with hc | hc
   ·rw [n1 hpre2 (hb1 c hc)];exact hall1 c hc
   ·exact hall2 c hc
def jI:(M:ℕ)→ Z9 (Fin M→ Z4)
 | 0=>[Fin.elim0]
 | M+1=>(jI M).flatMap fun f↦[Fin.cons false f,Fin.cons true f]
lemma rG:∀ {M:ℕ} (w:Fin M→ Z4),w∈jI M
 | 0,w=>by simp [jI,show w=Fin.elim0 from funext fun i↦Fin.elim0 i]
 | M+1,w=>by
  rw [jI,List.mem_flatMap]
  refine ⟨w ∘ Fin.succ,rG (w ∘ Fin.succ),?_⟩
  have hw:Fin.cons (w 0) (w ∘ Fin.succ)=w:=funext fun i↦Fin.cases rfl (fun _↦rfl) i
  cases h0:w 0<;>rw [h0] at hw
  ·exact List.mem_cons.mpr (Or.inl hw.symm)
  ·exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hw.symm)
def bo {M:ℕ} (R:(Fin M→ Z4)→ Z4):Z9 (fd M)×ℕ:=
 iJ ((jI M).filterMap fun a↦
  if R a then none else some ((List.finRange M).map fun i↦(Sum.inl i,!(a i)))) 0
lemma kI {M:ℕ} (R:(Fin M→ Z4)→ Z4):
  (∀ c∈(bo R).1,fB (bo R).2 c)∧
  ∀ w:Fin M→ Z4,R w=true↔
   ∃ aux:ℕ→ Z4,∀ c∈(bo R).1,eB w aux c=true:=by
 let aO:Z9 (Z9 (dp M)):=(jI M).filterMap fun a↦
  if R a then none else some ((List.finRange M).map fun i↦(Sum.inl i,!(a i)))
 have hdef:bo R=iJ aO 0:=rfl
 have hlt:∀ cl∈aO,∀ l∈cl,dx 0 l:=fun cl hcl l hl↦by
  rcases List.mem_filterMap.mp hcl with ⟨a,_,ha⟩;split_ifs at ha
  have hcl':=Option.some.inj ha;subst hcl'
  rcases List.mem_map.mp hl with ⟨_,_,rfl⟩;trivial
 have ⟨_,hb,hiff⟩:=AZ aO 0 hlt
 rw [hdef];refine ⟨hb,fun w↦?_⟩
 have h0:=hiff w (fun _↦false)
 rw [show (∃ aux,∀ c∈(iJ aO 0).1,eB w aux c=true)↔
   ∀ cl∈aO,db w (fun _↦false) cl=true from
  ⟨fun ⟨aux,h⟩↦h0.mp ⟨aux,fun _ hj↦(Nat.not_lt_zero _ hj).elim,h⟩,
   fun h↦let ⟨aux,_,hc⟩:=h0.mpr h;⟨aux,hc⟩⟩]
 constructor
 ·intro hRw cl hcl
  rcases List.mem_filterMap.mp hcl with ⟨a,_,ha⟩;split_ifs at ha with hRa
  have hcl':=Option.some.inj ha;subst hcl'
  have hne:w≠a:=fun h↦by subst h;exact hRa hRw
  obtain ⟨i,hi⟩:∃ i,w i≠a i:=by
   by_contra hall;exact hne (funext fun j↦Classical.not_not.mp fun hnj↦hall ⟨j,hnj⟩)
  refine List.any_eq_true.mpr
   ⟨(Sum.inl i,!(a i)),List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,?_⟩
  change (w i==!(a i))=true
  cases hwi:w i<;>cases hai:a i<;>
   (rw [hwi,hai] at hi;first | exact (hi rfl).elim | rfl)
 ·intro hall;by_contra hRw
  have hmem:((List.finRange M).map fun i↦(Sum.inl i,!(w i)))∈aO:=
   List.mem_filterMap.mpr ⟨w,rG w,by simp [Bool.eq_false_iff.mpr hRw]⟩
  rcases List.any_eq_true.mp (hall _ hmem) with ⟨l,hl,hlt'⟩
  rcases List.mem_map.mp hl with ⟨i,_,rfl⟩
  change (w i==!(w i))=true at hlt';cases hwi:w i<;>simp [hwi] at hlt'
def fV {M N:ℕ} (aS:Fin M→ℕ) (hw:∀ i,aS i< N)
  (auxBase k:ℕ) (hk:auxBase+k≤ N) (l:dp M) (hl:dx k l):
  lJ N:=
 match l with
 | (.inl i,p)=>(⟨aS i,hw i⟩,p)
 | (.inr a,p)=>(⟨auxBase+a,by have:a< k:=hl;omega⟩,p)
def mm {M N:ℕ} (cs:Z9 (fd M)) (k:ℕ)
  (hcs:∀ c∈cs,fB k c) (aS:Fin M→ℕ) (hw:∀ i,aS i< N)
  (auxBase:ℕ) (hk:auxBase+k≤ N):Z9 (gi N):=
 cs.pmap (fun c hc↦(fV aS hw auxBase k hk c.1 hc.1,
  fV aS hw auxBase k hk c.2.1 hc.2.1,
  fV aS hw auxBase k hk c.2.2 hc.2.2)) hcs
def ib {M:ℕ} (aS:Fin M→ℕ) (auxBase:ℕ) (l:dp M):Z9 Z4:=
 aR (match l.1 with  |  .inl i=>aS i | .inr a=>auxBase+a)++
  aR (cond l.2 1 0)
def cM {M:ℕ} (cs:Z9 (fd M)) (aS:Fin M→ℕ) (auxBase:ℕ):
  Z9 Z4:=
 cs.flatMap fun c↦ib aS auxBase c.1++
  ib aS auxBase c.2.1++ib aS auxBase c.2.2
lemma wq {M N:ℕ} (cs:Z9 (fd M)) (k:ℕ)
  (hcs:∀ c∈cs,fB k c) (aS:Fin M→ℕ) (hw:∀ i,aS i< N)
  (auxBase:ℕ) (hk:auxBase+k≤ N):
  ((mm cs k hcs aS hw auxBase hk).flatMap fun c↦
   aR c.1.1.1++aR (cond c.1.2 1 0)++
   aR c.2.1.1.1++aR (cond c.2.1.2 1 0)++
   aR c.2.2.1.1++aR (cond c.2.2.2 1 0))=
   cM cs aS auxBase:=by
 induction cs with
 | nil=>rfl
 | cons c cs ih=>
  have hc:=hcs c (List.mem_cons_self ..)
  have hcs':∀ c'∈cs,fB k c':=fun c' m↦hcs c' (List.mem_cons_of_mem _ m)
  have hlit:∀ (l:dp M) (hl:dx k l),
    aR (fV aS hw auxBase k hk l hl).1.1++
     aR (cond (fV aS hw auxBase k hk l hl).2 1 0)=
     ib aS auxBase l:=by rintro ⟨_ | _,_⟩ _<;>rfl
  change _++((mm cs k hcs' aS hw auxBase hk).flatMap _)=
   (ib aS auxBase c.1++ib aS auxBase c.2.1++
    ib aS auxBase c.2.2)++cM cs aS auxBase
  rw [ih hcs']
  simp only [List.append_assoc,← hlit c.1 hc.1,← hlit c.2.1 hc.2.1,← hlit c.2.2 hc.2.2]
lemma Av {M N:ℕ} (R:(Fin M→ Z4)→ Z4)
  (aS:Fin M→ℕ) (hw:∀ i,aS i< N) (auxBase:ℕ)
  (hk:auxBase+(bo R).2≤ N) (τ:Fin N→ Z4):
  (∀ c∈mm (bo R).1 (bo R).2
    (kI R).1 aS hw auxBase hk,c.jE τ)→
   R (fun i↦τ ⟨aS i,hw i⟩)=true:=fun hsat↦by
 refine ((kI R).2 _).mpr ⟨fun a↦
  if ha:auxBase+a< N then τ ⟨auxBase+a,ha⟩ else false,fun c hc↦?_⟩
 have hlit:∀ (l:dp M) (hl:dx (bo R).2 l),
   τ (fV aS hw auxBase (bo R).2 hk l hl).1=
    (fV aS hw auxBase (bo R).2 hk l hl).2→
   cH (fun i↦τ ⟨aS i,hw i⟩)
    (fun a↦if ha:auxBase+a< N then τ ⟨auxBase+a,ha⟩ else false) l=true:=by
  rintro ⟨i | a,p⟩ hl heq
  ·simpa [fV,cH] using heq
  ·have haN:auxBase+a< N:=by have:a<(bo R).2:=hl;omega
   simpa [fV,cH,haN] using heq
 dsimp only [eB]
 rcases gi.s5.mp (hsat _ (List.mem_pmap.mpr ⟨c,hc,rfl⟩)) with
  h1 | h2 | h3<;>[simp [hlit c.1 _ h1];simp [hlit c.2.1 _ h2];simp [hlit c.2.2 _ h3]]
abbrev cX (N₀:ℕ):Type:=Σ M:ℕ,((Fin M→ Z4)→ Z4)×(Fin M→ Fin N₀)
lemma po {N₀ B s len k:ℕ} (hk:k≤ B) (hs:s< len):
  N₀+s*B+k≤ N₀+len*B:=by
 have:=le_trans (Nat.add_le_add_left hk (s*B))
  ((Nat.succ_mul s B).symm ▸ Nat.mul_le_mul_right B hs)
 omega
lemma oH {α:Type*} {gs:Z9 α} {p:α×ℕ}
  (hm:p∈gs.zipIdx):p.1∈gs∧p.2< gs.length:=by
 have hget:gs[p.2]?=some p.1:=by simpa using List.mem_zipIdx_iff_getElem?.mp hm
 have hlt:p.2< gs.length:=by
  by_contra hge;rw [List.getElem?_eq_none (by omega)] at hget;cases hget
 exact ⟨List.mem_of_getElem? hget,hlt⟩
def oo {N₀:ℕ} (B len:ℕ) (g:cX N₀) (s:ℕ)
  (hb:(bo g.2.1).2≤ B) (hs:s< len):Z9 (gi (N₀+len*B)):=
 mm (bo g.2.1).1 (bo g.2.1).2
  (kI g.2.1).1 (fun i↦(g.2.2 i).1)
  (fun i↦lt_of_lt_of_le (g.2.2 i).2 (Nat.le_add_right _ _)) (N₀+s*B) (po hb hs)
def j6 {N₀:ℕ} (B:ℕ) (gs:Z9 (cX N₀))
  (hB:∀ g∈gs,(bo g.2.1).2≤ B):bf:=
 ⟨N₀+gs.length*B,(gs.zipIdx.pmap (fun p (h:p.1∈gs∧p.2< gs.length)↦
   oo B gs.length p.1 p.2 (hB p.1 h.1) h.2)
  (fun _ hm↦oH hm)).flatten⟩
lemma wp {N₀:ℕ} (B:ℕ) (gs:Z9 (cX N₀))
  (hB:∀ g∈gs,(bo g.2.1).2≤ B):
  bJ (j6 B gs hB)=aR (N₀+gs.length*B)++
   (gs.zipIdx.flatMap fun p↦
    cM (bo p.1.2.1).1 (fun i↦(p.1.2.2 i).1) (N₀+p.2*B)):=by
 rw [qM];dsimp only [j6];congr 1
 have haux:∀ (L:Z9 (cX N₀×ℕ)) (hL:∀ p∈L,p.1∈gs∧p.2< gs.length),
   ((L.pmap (fun p (h:p.1∈gs∧p.2< gs.length)↦
    oo B gs.length p.1 p.2 (hB p.1 h.1) h.2) hL).flatten.flatMap fun c↦
    aR c.1.1.1++aR (cond c.1.2 1 0)++
    aR c.2.1.1.1++aR (cond c.2.1.2 1 0)++
    aR c.2.2.1.1++aR (cond c.2.2.2 1 0))=
   L.flatMap fun p↦
    cM (bo p.1.2.1).1 (fun i↦(p.1.2.2 i).1) (N₀+p.2*B):=by
  intro L;induction L with
  | nil=>intro _;rfl
  | cons p ps ih=>
   intro hL;simp only [List.pmap,List.flatten_cons,List.flatMap_append,List.flatMap_cons]
   rw [oo,wq,ih (fun q hq↦hL q (List.mem_cons_of_mem _ hq))]
 exact haux gs.zipIdx (fun _ hm↦oH hm)
lemma xA {N₀:ℕ} (B:ℕ)
  (gs:Z9 (cX N₀)) (hB:∀ g∈gs,(bo g.2.1).2≤ B):
  (j6 B gs hB).iU↔
   ∃ an:Fin N₀→ Z4,∀ g∈gs,g.2.1 (an ∘ g.2.2)=true:=by
 rw [bf.xB];dsimp only [j6];constructor
 ·rintro ⟨τ,hτ⟩
  refine ⟨fun u↦τ ⟨u.1,lt_of_lt_of_le u.2 (Nat.le_add_right _ _)⟩,fun g hg↦?_⟩
  obtain ⟨s,hs,rfl⟩:=List.getElem_of_mem hg
  have hzip:(gs[s],s)∈gs.zipIdx:=
   List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hs])
  exact Av (gs[s]).2.1 (fun i↦((gs[s]).2.2 i).1)
   (fun i↦lt_of_lt_of_le ((gs[s]).2.2 i).2 (Nat.le_add_right _ _)) (N₀+s*B)
   (po (hB gs[s] (List.getElem_mem hs)) hs) τ
   fun c hc↦hτ c (List.mem_flatten.mpr ⟨_,List.mem_pmap.mpr ⟨(gs[s],s),hzip,rfl⟩,hc⟩)
 ·rintro ⟨an,hbase⟩;classical
  let chs (s:ℕ) (hs:s< gs.length):=
   ((kI (gs[s]).2.1).2 (an ∘ (gs[s]).2.2)).mp
    (hbase gs[s] (List.getElem_mem hs))
  let slotAux (s:ℕ):ℕ→ Z4:=if hs:s< gs.length then Classical.choose (chs s hs)
   else fun _↦false
  let τ:Fin (N₀+gs.length*B)→ Z4:=fun v↦
   if hv:v.1< N₀ then an ⟨v.1,hv⟩ else slotAux ((v.1-N₀)/B) ((v.1-N₀)%B)
  refine ⟨τ,fun c hc↦?_⟩
  rcases List.mem_flatten.mp hc with ⟨sub,hsub,hc⟩
  rcases List.mem_pmap.mp hsub with ⟨⟨g,s⟩,hzip,rfl⟩
  have hs:s< gs.length:=(oH hzip).2
  have hget:gs[s]?=some g:=by simpa using List.mem_zipIdx_iff_getElem?.mp hzip
  have hgs:=Option.some.inj ((List.getElem?_eq_getElem hs).symm.trans hget);subst hgs
  rcases List.mem_pmap.mp hc with ⟨gc,hgc,rfl⟩
  have hspec:=Classical.choose_spec (chs s hs) gc hgc
  have hbnd:=(kI (gs[s]).2.1).1 gc hgc
  have hB_s:=hB gs[s] (List.getElem_mem hs)
  rw [show Classical.choose (chs s hs)=slotAux s by simp [slotAux,hs]] at hspec
  let litInst:=fV (fun i↦((gs[s]).2.2 i).1)
   (fun i↦lt_of_lt_of_le ((gs[s]).2.2 i).2 (Nat.le_add_right _ _))
   (N₀+s*B) (bo (gs[s]).2.1).2 (po hB_s hs)
  have hlit:∀ (l:dp (gs[s]).1) (hl:dx (bo (gs[s]).2.1).2 l),
    cH (an ∘ (gs[s]).2.2) (slotAux s) l=true→
    τ (litInst l hl).1=(litInst l hl).2:=by
   rintro ⟨i | a,p⟩ hl hev
   ·dsimp only [litInst,fV,τ]
    simp only [((gs[s]).2.2 i).2,↓reduceDIte,Fin.eta];simpa [cH] using hev
   ·have haB:a< B:=lt_of_lt_of_le hl hB_s
    have hB_pos:0< B:=lt_of_le_of_lt (Nat.zero_le a) haB
    dsimp only [litInst,fV,τ]
    simp only [show ¬ (N₀+s*B+a< N₀) by omega,↓reduceDIte,
     show N₀+s*B+a-N₀=s*B+a by omega,
     show (s*B+a)/B=s by
      rw [Nat.mul_comm,Nat.mul_add_div hB_pos,Nat.div_eq_of_lt haB,Nat.add_zero],
     show (s*B+a)%B=a by rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt haB]]
    simpa [cH] using hev
  rw [gi.s5]
  dsimp only [eB] at hspec;simp only [Bool.or_eq_true] at hspec
  exact hspec.elim (fun h12↦h12.elim (Or.inl ∘ hlit gc.1 hbnd.1)
   (Or.inr ∘ Or.inl ∘ hlit gc.2.1 hbnd.2.1)) (Or.inr ∘ Or.inr ∘ hlit gc.2.2 hbnd.2.2)
lemma vy {α αΓ:Type} [Finite αΓ] {ea:α→ Z9 αΓ}
  {M:ℕ} (aS:Fin M→α→ℕ) (auxBase:α→ℕ)
  (hw:∀ i,aa ea ah (aS i))
  (ha:aa ea ah auxBase) (l:dp M):
  aa ea (id:Z9 Z4→ Z9 Z4)
   (fun x↦ib (fun i↦aS i x) (auxBase x) l):=by
 have hv:aa ea ah
   (fun x↦match l.1 with  |  .inl i=>aS i x | .inr a=>auxBase x+a):=by
  rcases l with ⟨i | a,_⟩<;>[exact hw i;exact r3 ha (hA a)]
 exact mM (hv.comp qp)
  (hA (aR (cond l.2 1 0)))
lemma vv {α αΓ:Type} [Finite αΓ] {ea:α→ Z9 αΓ}
  {M:ℕ} (cs:Z9 (fd M)) (aS:Fin M→α→ℕ) (auxBase:α→ℕ)
  (hw:∀ i,aa ea ah (aS i))
  (ha:aa ea ah auxBase):
  aa ea (id:Z9 Z4→ Z9 Z4)
   (fun x↦cM cs (fun i↦aS i x) (auxBase x)):=by
 let pl:=vy aS auxBase hw ha
 induction cs with
 | nil=>exact hA []
 | cons c cs ih=>
  exact (mM (mM (mM (pl c.1) (pl c.2.1)) (pl c.2.2)) ih).of_eq fun _↦by
   simp [cM,List.append_assoc]
end Computability
end
end PLM46

/- 将每个 TM2 语句编译为有限控制的单步指令，以便局部检查相邻两行的配置。 -/
section PLM48
section
namespace Computability
open Turing StateTransition
inductive dL (K PC σ Sym:Type) where
 | push (k:K) (f:σ→ Sym) (next:PC)
 | peek (k:K) (f:σ→ Z5 Sym→σ) (next:PC)
 | pop (k:K) (f:σ→ Z5 Sym→σ) (next:PC)
 | load (a:σ→σ) (next:PC)
 | branch (c:σ→ Z4) (nextT nextF:PC)
 | goto (l:σ→ PC)
 | halt
abbrev dK (K PC σ Sym:Type):Type:=Z5 PC×σ×(K→ Z9 Sym)
def eE {K PC σ Sym:Type} (ao:PC→ dL K PC σ Sym):
  Z5 PC→σ→ Z5 Sym→ Z5 PC×σ
 | none,v,_=>(none,v)
 | some pc,v,hSym=>
  match ao pc with
  | .push _ _ next=>(some next,v)
  | .peek _ f next=>(some next,f v hSym)
  | .pop _ f next=>(some next,f v hSym)
  | .load a next=>(some next,a v)
  | .branch c nextT nextF=>(some (if c v then nextT else nextF),v)
  | .goto l=>(some (l v),v)
  | .halt=>(none,v)
lemma rR {K PC σ Sym:Type} (ao:PC→ dL K PC σ Sym)
  (opc:Z5 PC) (v:σ) (hSym:Z5 Sym):
  eE ao opc v hSym=
   match opc with
   | none=>(none,v)
   | some pc=>
    match ao pc with
    | .push _ _ next=>(some next,v)
    | .peek _ f next=>(some next,f v hSym)
    | .pop _ f next=>(some next,f v hSym)
    | .load a next=>(some next,a v)
    | .branch c nextT nextF=>(some (if c v then nextT else nextF),v)
    | .goto l=>(some (l v),v)
    | .halt=>(none,v):=by cases opc<;>rfl
def eF {K PC σ Sym:Type} [Z7 K] (ao:PC→ dL K PC σ Sym)
  (k:K):Z5 PC→σ→ Z9 Sym→ Z9 Sym
 | none,_,L=>L
 | some pc,v,L=>
  match ao pc with
  | .push k' f _=>if k'=k then f v::L else L
  | .pop k' _ _=>if k'=k then L.tail else L
  | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt=>L
lemma yq {K PC σ Sym:Type} [Z7 K] (ao:PC→ dL K PC σ Sym)
  (k:K) (opc:Z5 PC) (v:σ) (L:Z9 Sym):
  eF ao k opc v L=
   match opc with
   | none=>L
   | some pc=>
    match ao pc with
    | .push k' f _=>if k'=k then f v::L else L
    | .pop k' _ _=>if k'=k then L.tail else L
    | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt=>L:=by cases opc<;>rfl
def iA {K PC σ Sym:Type} (ao:PC→ dL K PC σ Sym)
  (opc:Z5 PC) (S:K→ Z9 Sym):Z5 Sym:=
 match opc with
 | none=>none
 | some pc=>
  match ao pc with
  | .peek k _ _ | .pop k _ _=>(S k).head?
  | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt=>none
lemma rJ {K PC σ Sym:Type} (ao:PC→ dL K PC σ Sym)
  (opc:Z5 PC) (S:K→ Z9 Sym):
  iA ao opc S=
   match opc with
   | none=>none
   | some pc=>
    match ao pc with
    | .peek k _ _ | .pop k _ _=>(S k).head?
    | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt=>none:=rfl
def bw {K PC σ Sym:Type} [Z7 K] (ao:PC→ dL K PC σ Sym)
  (cfg:dK K PC σ Sym):dK K PC σ Sym:=
 let ctrl:=eE ao cfg.1 cfg.2.1 (iA ao cfg.1 cfg.2.2)
 (ctrl.1,ctrl.2,fun k↦eF ao k cfg.1 cfg.2.1 (cfg.2.2 k))
lemma mE {K PC σ Sym:Type} [Z7 K] (ao:PC→ dL K PC σ Sym)
  (cfg:dK K PC σ Sym):
  bw ao cfg=
   let ctrl:=eE ao cfg.1 cfg.2.1 (iA ao cfg.1 cfg.2.2)
   (ctrl.1,ctrl.2,fun k↦eF ao k cfg.1 cfg.2.1 (cfg.2.2 k)):=rfl
@[simp] lemma yt {K PC σ Sym:Type} [Z7 K]
  (ao:PC→ dL K PC σ Sym) (v:σ) (S:K→ Z9 Sym):
  bw ao (none,v,S)=(none,v,S):=rfl
@[simp] lemma xE {K PC σ Sym:Type} [Z7 K]
  (ao:PC→ dL K PC σ Sym) (v:σ) (S:K→ Z9 Sym) (t:ℕ):
  (bw ao)^[t] (none,v,S)=(none,v,S):=by
 induction t with
 | zero=>rfl
 | succ t ih=>rw [Function.iterate_succ_apply,yt,ih]
lemma xX {K PC σ Sym:Type} [Z7 K]
  (ao:PC→ dL K PC σ Sym) (k:K) (opc:Z5 PC) (v:σ) (L:Z9 Sym):
  (eF ao k opc v L).length≤ L.length+1:=by
 cases opc with
 | none=>simp [eF]
 | some pc=>
  dsimp only [eF]
  cases hpc:ao pc with
  | push k' f _=>by_cases h:k'=k<;>simp [h]
  | pop k' _ _=>
   by_cases h:k'=k
   ·simp [h];have:=List.length_tail (l:=L);omega
   ·simp [h]
  | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt=>simp
lemma rx {K PC σ Sym:Type} [Z7 K]
  (ao:PC→ dL K PC σ Sym) (cfg:dK K PC σ Sym) (t:ℕ) (k:K):
  (((bw ao)^[t] cfg).2.2 k).length≤(cfg.2.2 k).length+t:=by
 induction t with
 | zero=>simp
 | succ t ih=>
  rw [Function.iterate_succ_apply']
  exact (xX ao k _ _ _).trans (by omega)
inductive StmtPos {K:Type} {Γ:K→ Type} {Λ σ:Type}:TM2.Stmt Γ Λ σ→ Type
 | here (q:TM2.Stmt Γ Λ σ):StmtPos q
 | push {k f q}:StmtPos q→ StmtPos (.push k f q)
 | peek {k f q}:StmtPos q→ StmtPos (.peek k f q)
 | pop {k f q}:StmtPos q→ StmtPos (.pop k f q)
 | load {a q}:StmtPos q→ StmtPos (.load a q)
 | branchL {c q₁ q₂}:StmtPos q₁→ StmtPos (.branch c q₁ q₂)
 | branchR {c q₁ q₂}:StmtPos q₂→ StmtPos (.branch c q₁ q₂)
noncomputable instance instFintypeStmtPos {K:Type} {Γ:K→ Type} {Λ σ:Type}
  (q:TM2.Stmt Γ Λ σ):Z1 (StmtPos q):=by
 induction q with
 | push k f q ih=>
  let e:StmtPos (.push k f q)≃ Unit⊕ StmtPos q:=
   {toFun:=fun  |  .here _=>.inl () | .push p=>.inr p
    invFun:=fun  |  .inl ()=>.here _ | .inr p=>.push p
    left_inv:=fun  |  .here _=>rfl | .push _=>rfl
    right_inv:=fun  |  .inl ()=>rfl | .inr _=>rfl}
  exact Fintype.ofEquiv _ e.symm
 | peek k f q ih=>
  let e:StmtPos (.peek k f q)≃ Unit⊕ StmtPos q:=
   {toFun:=fun  |  .here _=>.inl () | .peek p=>.inr p
    invFun:=fun  |  .inl ()=>.here _ | .inr p=>.peek p
    left_inv:=fun  |  .here _=>rfl | .peek _=>rfl
    right_inv:=fun  |  .inl ()=>rfl | .inr _=>rfl}
  exact Fintype.ofEquiv _ e.symm
 | pop k f q ih=>
  let e:StmtPos (.pop k f q)≃ Unit⊕ StmtPos q:=
   {toFun:=fun  |  .here _=>.inl () | .pop p=>.inr p
    invFun:=fun  |  .inl ()=>.here _ | .inr p=>.pop p
    left_inv:=fun  |  .here _=>rfl | .pop _=>rfl
    right_inv:=fun  |  .inl ()=>rfl | .inr _=>rfl}
  exact Fintype.ofEquiv _ e.symm
 | load a q ih=>
  let e:StmtPos (.load a q)≃ Unit⊕ StmtPos q:=
   {toFun:=fun  |  .here _=>.inl () | .load p=>.inr p
    invFun:=fun  |  .inl ()=>.here _ | .inr p=>.load p
    left_inv:=fun  |  .here _=>rfl | .load _=>rfl
    right_inv:=fun  |  .inl ()=>rfl | .inr _=>rfl}
  exact Fintype.ofEquiv _ e.symm
 | branch c q₁ q₂ ih₁ ih₂=>
  let e:StmtPos (.branch c q₁ q₂)≃ Unit⊕ (StmtPos q₁⊕ StmtPos q₂):=
   {toFun:=fun
     | .here _=>.inl ()
     | .branchL p=>.inr (.inl p)
     | .branchR p=>.inr (.inr p)
    invFun:=fun
     | .inl ()=>.here _
     | .inr (.inl p)=>.branchL p
     | .inr (.inr p)=>.branchR p
    left_inv:=fun  |  .here _=>rfl | .branchL _=>rfl | .branchR _=>rfl
    right_inv:=fun  |  .inl ()=>rfl | .inr (.inl _)=>rfl | .inr (.inr _)=>rfl}
  exact Fintype.ofEquiv _ e.symm
 | goto l=>
  let e:StmtPos (.goto (Γ:=Γ) l)≃ Unit:=
   {toFun:=fun _↦()
    invFun:=fun _↦.here _
    left_inv:=fun  |  .here _=>rfl
    right_inv:=fun ()↦rfl}
  exact Fintype.ofEquiv _ e.symm
 | halt=>
  let e:StmtPos (TM2.Stmt.halt (Γ:=Γ) (Λ:=Λ) (σ:=σ))≃ Unit:=
   {toFun:=fun _↦()
    invFun:=fun _↦.here _
    left_inv:=fun  |  .here _=>rfl
    right_inv:=fun ()↦rfl}
  exact Fintype.ofEquiv _ e.symm
def dU {K:Type} {Γ:K→ Type} {Λ σ:Type}:TM2.Stmt Γ Λ σ→ℕ
 | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q=>dU q+1
 | .branch _ q₁ q₂=>max (dU q₁) (dU q₂)+1
 | .goto _ | .halt=>1
lemma yR {K:Type} {Γ:K→ Type} {Λ σ:Type} (q:TM2.Stmt Γ Λ σ):
  1≤ dU q:=by cases q<;>simp [dU]
def dv {K Λ σ Sym PC:Type} (entry:Λ→ PC):
  (q:TM2.Stmt (fun _:K↦Sym) Λ σ)→(StmtPos q→ PC)→ StmtPos q→ dL K PC σ Sym
 | .push k f q,emb,.here _=>.push k f (emb (.push (.here q)))
 | .push _ _ q,emb,.push p=>dv entry q (emb ∘ .push) p
 | .peek k f q,emb,.here _=>.peek k f (emb (.peek (.here q)))
 | .peek _ _ q,emb,.peek p=>dv entry q (emb ∘ .peek) p
 | .pop k f q,emb,.here _=>.pop k f (emb (.pop (.here q)))
 | .pop _ _ q,emb,.pop p=>dv entry q (emb ∘ .pop) p
 | .load a q,emb,.here _=>.load a (emb (.load (.here q)))
 | .load _ q,emb,.load p=>dv entry q (emb ∘ .load) p
 | .branch c q₁ q₂,emb,.here _=>
   .branch c (emb (.branchL (.here q₁))) (emb (.branchR (.here q₂)))
 | .branch _ q₁ _,emb,.branchL p=>dv entry q₁ (emb ∘ .branchL) p
 | .branch _ _ q₂,emb,.branchR p=>dv entry q₂ (emb ∘ .branchR) p
 | .goto l,_,.here _=>.goto (entry ∘ l)
 | .halt,_,.here _=>.halt
lemma yr {K Λ σ Sym PC:Type} [Z7 K]
  (entry:Λ→ PC) (ao:PC→ dL K PC σ Sym)
  (q:TM2.Stmt (fun _:K↦Sym) Λ σ) (emb:StmtPos q→ PC)
  (hprog:∀ p,ao (emb p)=dv entry q emb p)
  (v:σ) (S:K→ Z9 Sym):
  ∃ d,1≤ d∧d≤ dU q∧
   (bw ao)^[d] (some (emb (.here q)),v,S)=
    let res:=TM2.stepAux q v S
    (res.l.map entry,res.var,res.stk):=by
 induction q generalizing v S with
 | push k f q ih=>
  have h0:bw ao (some (emb (.here (.push k f q))),v,S)=
    (some (emb (.push (.here q))),v,Function.update S k (f v::S k)):=by
   simp only [bw,eE,hprog (.here _),dv]
   congr 1;congr 1;funext k'
   simp only [eF,hprog (.here _),dv]
   by_cases hk:k=k'
   ·subst hk;simp
   ·simp [hk,Ne.symm hk]
  rcases ih (emb ∘ .push) (fun p↦hprog (.push p)) v (Function.update S k (f v::S k))
   with ⟨d,hd1,hdd,hrun⟩
  refine ⟨d+1,by omega,by simp [dU];omega,?_⟩
  rw [Function.iterate_succ_apply,h0];exact hrun
 | peek k f q ih=>
  have h0:bw ao (some (emb (.here (.peek k f q))),v,S)=
    (some (emb (.peek (.here q))),f v (S k).head?,S):=by
   simp [bw,eE,iA,eF,hprog (.here _),dv]
  rcases ih (emb ∘ .peek) (fun p↦hprog (.peek p)) (f v (S k).head?) S with ⟨d,hd1,hdd,hrun⟩
  refine ⟨d+1,by omega,by simp [dU];omega,?_⟩
  rw [Function.iterate_succ_apply,h0];exact hrun
 | pop k f q ih=>
  have h0:bw ao (some (emb (.here (.pop k f q))),v,S)=
    (some (emb (.pop (.here q))),f v (S k).head?,Function.update S k (S k).tail):=by
   simp only [bw,eE,iA,hprog (.here _),dv]
   congr 1;congr 1;funext k'
   simp only [eF,hprog (.here _),dv]
   by_cases hk:k=k'
   ·subst hk;simp
   ·simp [hk,Ne.symm hk]
  rcases ih (emb ∘ .pop) (fun p↦hprog (.pop p)) (f v (S k).head?)
   (Function.update S k (S k).tail) with ⟨d,hd1,hdd,hrun⟩
  refine ⟨d+1,by omega,by simp [dU];omega,?_⟩
  rw [Function.iterate_succ_apply,h0];exact hrun
 | load a q ih=>
  have h0:bw ao (some (emb (.here (.load a q))),v,S)=
    (some (emb (.load (.here q))),a v,S):=by
   simp [bw,eE,eF,hprog (.here _),dv]
  rcases ih (emb ∘ .load) (fun p↦hprog (.load p)) (a v) S with ⟨d,hd1,hdd,hrun⟩
  refine ⟨d+1,by omega,by simp [dU];omega,?_⟩
  rw [Function.iterate_succ_apply,h0];exact hrun
 | branch c q₁ q₂ ih₁ ih₂=>
  cases hcv:c v
  ·have h0:bw ao (some (emb (.here (.branch c q₁ q₂))),v,S)=
     (some (emb (.branchR (.here q₂))),v,S):=by
    simp [bw,eE,eF,hprog (.here _),dv,hcv]
   rcases ih₂ (emb ∘ .branchR) (fun p↦hprog (.branchR p)) v S with ⟨d,hd1,hdd,hrun⟩
   refine ⟨d+1,by omega,by simp [dU];omega,?_⟩
   rw [Function.iterate_succ_apply,h0];simpa [TM2.stepAux,hcv] using hrun
  ·have h0:bw ao (some (emb (.here (.branch c q₁ q₂))),v,S)=
     (some (emb (.branchL (.here q₁))),v,S):=by
    simp [bw,eE,eF,hprog (.here _),dv,hcv]
   rcases ih₁ (emb ∘ .branchL) (fun p↦hprog (.branchL p)) v S with ⟨d,hd1,hdd,hrun⟩
   refine ⟨d+1,by omega,by simp [dU];omega,?_⟩
   rw [Function.iterate_succ_apply,h0];simpa [TM2.stepAux,hcv] using hrun
 | goto l=>
  refine ⟨1,le_rfl,le_rfl,?_⟩
  simp [bw,eE,eF,hprog (.here _),dv,TM2.stepAux]
 | halt=>
  refine ⟨1,le_rfl,le_rfl,?_⟩
  simp [bw,eE,eF,hprog (.here _),dv,TM2.stepAux]
section UniformNormalization
def fa {K:Type} {Γ:K→ Type} {Λ σ:Type}:TM2.Stmt Γ Λ σ→ℕ
 | .push _ _ q=>fa q+1
 | .peek _ _ q | .pop _ _ q | .load _ q=>fa q
 | .branch _ q₁ q₂=>fa q₁+fa q₂
 | .goto _ | .halt=>0
def ga {K:Type} [Z7 K] {Γ:K→ Type} {Λ σ:Type}
  (k:K):(q:TM2.Stmt Γ Λ σ)→ Fin (fa q)→σ→ Z5 (Γ k)
 | .push k' f q,i,s=>
  Fin.lastCases (motive:=fun _↦Z5 (Γ k))
   (if h:k'=k then some (h ▸ f s) else none) (fun j↦ga k q j s) i
 | .peek _ _ q,i,s | .pop _ _ q,i,s | .load _ q,i,s=>ga k q i s
 | .branch _ q₁ q₂,i,s=>
  Fin.addCases (motive:=fun _↦Z5 (Γ k))
   (fun j↦ga k q₁ j s) (fun j↦ga k q₂ j s) i
 | .goto _,i,_ | .halt,i,_=>Fin.elim0 i
abbrev ff (tm:FinTM2):Type:=
 (tm.Γ tm.k₀)⊕ (Σ l:tm.Λ,Fin (fa (tm.m l))×tm.σ)
instance instFintypeRawSym (tm:FinTM2):Z1 (ff tm):=by
 let _:=tm.ΛFin;let _:=tm.σFin;let _:=tm.Γk₀Fin;infer_instance
def jZ (tm:FinTM2) (k:tm.K):ff tm→ Z5 (tm.Γ k)
 | .inl a=>let _:=tm.kDecidableEq;if h:tm.k₀=k then some (h ▸ a) else none
 | .inr ⟨l,idx,s⟩=>let _:=tm.kDecidableEq;ga k (tm.m l) idx s
def ee {K:Type} [Z7 K] {Γ:K→ Type} {Λ σ:Type}
  {nK nΛ nσ C:ℕ} (eK:K≃ Fin nK) (eΛ:Λ≃ Fin nΛ) (eσ:σ≃ Fin nσ)
  (ev:∀ k,Fin C→ Z5 (Γ k)):
  (q:TM2.Stmt Γ Λ σ)→(Fin (fa q)×σ→ Fin C)→
   TM2.Stmt (fun _:Fin nK↦Fin C) (Fin nΛ) (Fin nσ)
 | .push k _ q,mkC=>
  .push (eK k) (fun sv↦mkC (Fin.last _,eσ.symm sv))
   (ee eK eΛ eσ ev q (fun p↦mkC (p.1.castSucc,p.2)))
 | .peek k f q,mkC=>
  .peek (eK k) (fun sv o↦eσ (f (eσ.symm sv) (o.bind (ev k))))
   (ee eK eΛ eσ ev q mkC)
 | .pop k f q,mkC=>
  .pop (eK k) (fun sv o↦eσ (f (eσ.symm sv) (o.bind (ev k))))
   (ee eK eΛ eσ ev q mkC)
 | .load a q,mkC=>
  .load (fun sv↦eσ (a (eσ.symm sv))) (ee eK eΛ eσ ev q mkC)
 | .branch c q₁ q₂,mkC=>
  .branch (fun sv↦c (eσ.symm sv))
   (ee eK eΛ eσ ev q₁ (fun p↦mkC (Fin.castAdd _ p.1,p.2)))
   (ee eK eΛ eσ ev q₂ (fun p↦mkC (Fin.natAdd _ p.1,p.2)))
 | .goto l,_=>.goto (fun sv↦eΛ (l (eσ.symm sv)))
 | .halt,_=>.halt
def fm {K:Type} {Γ:K→ Type} {Λ σ:Type}
  {nK nΛ nσ C:ℕ} (eK:K≃ Fin nK) (eΛ:Λ≃ Fin nΛ) (eσ:σ≃ Fin nσ)
  (ev:∀ k,Fin C→ Z5 (Γ k))
  (u:TM2.Cfg (fun _:Fin nK↦Fin C) (Fin nΛ) (Fin nσ)):TM2.Cfg Γ Λ σ:=
 ⟨u.l.map eΛ.symm,eσ.symm u.var,fun k↦(u.stk (eK k)).filterMap (ev k)⟩
end UniformNormalization
lemma A7 {K:Type} [Z7 K] {Γ:K→ Type} {Λ σ:Type}
  {nK nΛ nσ C:ℕ} (eK:K≃ Fin nK) (eΛ:Λ≃ Fin nΛ) (eσ:σ≃ Fin nσ)
  (ev:∀ k,Fin C→ Z5 (Γ k))
  (q:TM2.Stmt Γ Λ σ) (mkC:Fin (fa q)×σ→ Fin C)
  (hmk:∀ (i:Fin (fa q)) (s:σ) (k:K),
   ev k (mkC (i,s))=ga k q i s)
  (v:Fin nσ) (S:Fin nK→ Z9 (Fin C))
  (hS:∀ k c,c∈S (eK k)→(ev k c).isSome):
  (∀ k c,c∈(TM2.stepAux (ee eK eΛ eσ ev q mkC) v S).stk (eK k)→
   (ev k c).isSome)∧
  fm eK eΛ eσ ev (TM2.stepAux (ee eK eΛ eσ ev q mkC) v S)=
   TM2.stepAux q (eσ.symm v) (fun k↦(S (eK k)).filterMap (ev k)):=by
 induction q generalizing v S with
 | push k f q ih=>
  dsimp only [ee,TM2.stepAux]
  have hev_last:ev k (mkC (Fin.last _,eσ.symm v))=some (f (eσ.symm v)):=by
   simpa [ga] using hmk (Fin.last (fa q)) (eσ.symm v) k
  have hS':∀ k' c,
    c∈Function.update S (eK k) (mkC (Fin.last _,eσ.symm v)::S (eK k)) (eK k')→
    (ev k' c).isSome:=fun k' c hc↦by
   by_cases hk:k'=k
   ·subst hk;rw [Function.update_self] at hc
    rcases List.mem_cons.mp hc with rfl | hc<;>[simp [hev_last];exact hS _ c hc]
   ·rw [Function.update_of_ne (eK.injective.ne hk)] at hc;exact hS _ c hc
  have hmk':∀ (j:Fin (fa q)) (s:σ) (k':K),
    ev k' ((fun p:Fin (fa q)×σ↦mkC (p.1.castSucc,p.2)) (j,s))=
     ga k' q j s:=fun j s k'↦by
   simpa [ga] using hmk j.castSucc s k'
  have ⟨hinv,hdec⟩:=ih (fun p↦mkC (p.1.castSucc,p.2)) hmk' v _ hS'
  refine ⟨hinv,hdec.trans ?_⟩
  congr 1;funext k'
  by_cases hk:k'=k<;>[(subst hk;simp [hev_last]);simp [hk,eK.injective.ne hk]]
 | peek k f q ih=>
  dsimp only [ee,TM2.stepAux]
  have hhead:(S (eK k)).head?.bind (ev k)=((S (eK k)).filterMap (ev k)).head?:=by
   rcases hSk:S (eK k) with _ | ⟨c,cs⟩;· rfl
   have hc:(ev k c).isSome:=hS k c (by simp [hSk])
   rcases hev:ev k c with _ | x<;>[(rw [hev] at hc;cases hc);simp [hev]]
  have ⟨hinv,hdec⟩:=ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) S hS
  exact ⟨hinv,hdec.trans (by rw [Equiv.symm_apply_apply,hhead])⟩
 | pop k f q ih=>
  dsimp only [ee,TM2.stepAux]
  have hhead:(S (eK k)).head?.bind (ev k)=((S (eK k)).filterMap (ev k)).head?:=by
   rcases hSk:S (eK k) with _ | ⟨c,cs⟩;· rfl
   have hc:(ev k c).isSome:=hS k c (by simp [hSk])
   rcases hev:ev k c with _ | x<;>[(rw [hev] at hc;cases hc);simp [hev]]
  have htail:((S (eK k)).tail).filterMap (ev k)=((S (eK k)).filterMap (ev k)).tail:=by
   rcases hSk:S (eK k) with _ | ⟨c,cs⟩;· rfl
   have hc:(ev k c).isSome:=hS k c (by simp [hSk])
   rcases hev:ev k c with _ | x<;>[(rw [hev] at hc;cases hc);simp [hev]]
  have hS':∀ k' c,c∈Function.update S (eK k) (S (eK k)).tail (eK k')→(ev k' c).isSome:=by
   intro k' c hc
   by_cases hk:k'=k
   ·subst hk;rw [Function.update_self] at hc;exact hS _ c (List.mem_of_mem_tail hc)
   ·rw [Function.update_of_ne (eK.injective.ne hk)] at hc;exact hS _ c hc
  have ⟨hinv,hdec⟩:=
   ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) _ hS'
  refine ⟨hinv,hdec.trans ?_⟩
  rw [Equiv.symm_apply_apply,hhead];congr 1;funext k'
  by_cases hk:k'=k<;>[(subst hk;simp [htail]);simp [hk,eK.injective.ne hk]]
 | load a q ih=>
  dsimp only [ee,TM2.stepAux]
  have ⟨hinv,hdec⟩:=ih mkC hmk (eσ (a (eσ.symm v))) S hS
  exact ⟨hinv,hdec.trans (by rw [Equiv.symm_apply_apply])⟩
 | branch c q₁ q₂ ih₁ ih₂=>
  dsimp only [ee,TM2.stepAux]
  cases hc:c (eσ.symm v)
  ·try dsimp only [Bool.cond_false]
   refine ih₂ (fun p↦mkC (Fin.natAdd _ p.1,p.2)) (fun j s k'↦?_) v S hS
   simpa [ga] using hmk (Fin.natAdd (fa q₁) j) s k'
  ·try dsimp only [Bool.cond_true]
   refine ih₁ (fun p↦mkC (Fin.castAdd _ p.1,p.2)) (fun j s k'↦?_) v S hS
   simpa [ga] using hmk (Fin.castAdd (fa q₂) j) s k'
 | goto _ | halt=>exact ⟨hS,by simp [ee,TM2.stepAux,fm]⟩
structure bB (tm:FinTM2) where
 nK:ℕ
 nPC:ℕ
 nσ:ℕ
 C:ℕ
 eK:tm.K≃ Fin nK
 ev:∀ k:tm.K,Fin C→ Z5 (tm.Γ k)
 inSym:tm.Γ tm.k₀→ Fin C
 inSym_ev:∀ a,ev tm.k₀ (inSym a)=some a
 inSym_injective:Function.Injective inSym
 pcMain:Fin nPC
 vInit:Fin nσ
 ao:Fin nPC→ dL (Fin nK) (Fin nPC) (Fin nσ) (Fin C)
 maxDepth:ℕ
 maxDepth_pos:0< maxDepth
 simulate_outputsInTime:
  ∀ {L:Z9 (tm.Γ tm.k₀)} {L':Z9 (tm.Γ tm.k₁)} {T:ℕ},
   Z8 tm L (some L') T→
    let initCfg:dK (Fin nK) (Fin nPC) (Fin nσ) (Fin C):=
     (some pcMain,vInit,fun k↦if k=eK tm.k₀ then L.map inSym else [])
    let res:=(bw ao)^[maxDepth*T] initCfg
    res.1=none∧(res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁)=L'.head?
lemma u8 {tm:FinTM2} {L:Z9 (tm.Γ tm.k₀)} {L':Z9 (tm.Γ tm.k₁)}
  {T:ℕ} (hout:Z8 tm L (some L') T):
  let _:=tm.kDecidableEq;let _:=tm.kFin;let _:=tm.ΛFin
  let _:=tm.σFin;let _:=tm.Γk₀Fin
  let eK:tm.K≃ Fin (Fintype.card tm.K):=Fintype.equivFin tm.K
  let eΛ:tm.Λ≃ Fin (Fintype.card tm.Λ):=Fintype.equivFin tm.Λ
  let eσ:tm.σ≃ Fin (Fintype.card tm.σ):=Fintype.equivFin tm.σ
  let eC:ff tm≃ Fin (Fintype.card (ff tm)):=Fintype.equivFin (ff tm)
  let nK:=Fintype.card tm.K;let nΛ:=Fintype.card tm.Λ
  let nσ:=Fintype.card tm.σ;let C:=Fintype.card (ff tm)
  let ev:∀ k,Fin C→ Z5 (tm.Γ k):=fun k c↦jZ tm k (eC.symm c)
  let mUni:Fin nΛ→ TM2.Stmt (fun _:Fin nK↦Fin C) (Fin nΛ) (Fin nσ):=
   fun l↦ee eK eΛ eσ ev (tm.m (eΛ.symm l))
    (fun p↦eC (.inr ⟨eΛ.symm l,p.1,p.2⟩))
  let PC:=Σ l:Fin nΛ,StmtPos (mUni l)
  let ePC:PC≃ Fin (Fintype.card PC):=Fintype.equivFin PC
  let entry:Fin nΛ→ Fin (Fintype.card PC):=fun l↦ePC ⟨l,.here (mUni l)⟩
  let ao:Fin (Fintype.card PC)→ dL (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C):=
   fun pc↦
    let node:=ePC.symm pc
    dv entry (mUni node.1) (fun p↦ePC ⟨node.1,p⟩) node.2
  let maxDepth:ℕ:=Finset.univ.sup (fun l:Fin nΛ↦dU (mUni l))
  let inSym:tm.Γ tm.k₀→ Fin C:=fun a↦eC (.inl a)
  let initCfg:dK (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C):=
   (some (entry (eΛ tm.main)),eσ tm.initialState,
    fun k↦if k=eK tm.k₀ then L.map inSym else [])
  let res:=(bw ao)^[maxDepth*T] initCfg
  res.1=none∧(res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁)=L'.head?:=by
 let _:=tm.kDecidableEq;let _:=tm.kFin;let _:=tm.ΛFin
 let _:=tm.σFin;let _:=tm.Γk₀Fin
 let eK:tm.K≃ Fin (Fintype.card tm.K):=Fintype.equivFin tm.K
 let eΛ:tm.Λ≃ Fin (Fintype.card tm.Λ):=Fintype.equivFin tm.Λ
 let eσ:tm.σ≃ Fin (Fintype.card tm.σ):=Fintype.equivFin tm.σ
 let eC:ff tm≃ Fin (Fintype.card (ff tm)):=Fintype.equivFin (ff tm)
 let nK:=Fintype.card tm.K;let nΛ:=Fintype.card tm.Λ
 let nσ:=Fintype.card tm.σ;let C:=Fintype.card (ff tm)
 let ev:∀ k,Fin C→ Z5 (tm.Γ k):=fun k c↦jZ tm k (eC.symm c)
 let mUni:Fin nΛ→ TM2.Stmt (fun _:Fin nK↦Fin C) (Fin nΛ) (Fin nσ):=
  fun l↦ee eK eΛ eσ ev (tm.m (eΛ.symm l))
   (fun p↦eC (.inr ⟨eΛ.symm l,p.1,p.2⟩))
 let PC:=Σ l:Fin nΛ,StmtPos (mUni l)
 let ePC:PC≃ Fin (Fintype.card PC):=Fintype.equivFin PC
 let entry:Fin nΛ→ Fin (Fintype.card PC):=fun l↦ePC ⟨l,.here (mUni l)⟩
 let ao:Fin (Fintype.card PC)→ dL (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C):=
  fun pc↦
   let node:=ePC.symm pc
   dv entry (mUni node.1) (fun p↦ePC ⟨node.1,p⟩) node.2
 let maxDepth:ℕ:=Finset.univ.sup (fun l:Fin nΛ↦dU (mUni l))
 have hDepth_ge:∀ l:Fin nΛ,dU (mUni l)≤ maxDepth:=fun l↦
  Finset.le_sup (f:=fun l':Fin nΛ↦dU (mUni l')) (Finset.mem_univ l)
 let inSym:tm.Γ tm.k₀→ Fin C:=fun a↦eC (.inl a)
 have hinSym_ev:∀ a,ev tm.k₀ (inSym a)=some a:=fun a↦by simp [ev,inSym,jZ]
 have hsim:∀ (s:ℕ) (ol:Z5 (Fin nΛ)) (v:Fin nσ) (S:Fin nK→ Z9 (Fin C)),
   (∀ k c,c∈S (eK k)→(ev k c).isSome)→
   (flip bind tm.step)^[s] (some (fm eK eΛ eσ ev ⟨ol,v,S⟩))=
    some (haltList tm L')→
   ∃ d≤ maxDepth*s,
    let res:=(bw ao)^[d] (ol.map entry,v,S)
    res.1=none∧(∀ k c,c∈res.2.2 (eK k)→(ev k c).isSome)∧
     (res.2.2 (eK tm.k₁)).filterMap (ev tm.k₁)=L':=by
  intro s;induction s with
  | zero=>
   intro ol v S hS h0
   have hcfg:fm eK eΛ eσ ev ⟨ol,v,S⟩=haltList tm L':=Option.some.inj h0
   cases ol with
   | none=>
    refine ⟨0,Nat.zero_le _,rfl,hS,?_⟩
    simpa [fm,haltList] using
     congrArg (fun c:TM2.Cfg tm.Γ tm.Λ tm.σ↦c.stk tm.k₁) hcfg
   | some l=>
    have hl:=congrArg (fun c:TM2.Cfg tm.Γ tm.Λ tm.σ↦c.l) hcfg
    simp [fm,haltList] at hl
  | succ s ih=>
   intro ol v S hS hst
   cases ol with
   | none=>
    rw [Function.iterate_succ_apply] at hst
    have hs0:flip bind tm.step (some (fm eK eΛ eσ ev ⟨none,v,S⟩))=none:=rfl
    rw [hs0,xC] at hst;cases hst
   | some l=>
    have hmk:∀ (i:Fin (fa (tm.m (eΛ.symm l)))) (st:tm.σ) (k:tm.K),
      ev k (eC (.inr ⟨eΛ.symm l,i,st⟩))=ga k (tm.m (eΛ.symm l)) i st:=
     fun _ _ _↦by simp [ev,jZ]
    have ⟨hinv,hdec⟩:=A7 eK eΛ eσ ev (tm.m (eΛ.symm l))
     (fun p↦eC (.inr ⟨eΛ.symm l,p.1,p.2⟩)) hmk v S hS
    have hs1:tm.step (fm eK eΛ eσ ev ⟨some l,v,S⟩)=
      some (fm eK eΛ eσ ev (TM2.stepAux (mUni l) v S)):=by
     change some (TM2.stepAux (tm.m (eΛ.symm l)) (eσ.symm v)
      (fun k↦(S (eK k)).filterMap (ev k)))=_
     exact congrArg some hdec.symm
    rw [xD tm.step s hs1] at hst
    have hprog_l:∀ p:StmtPos (mUni l),
      ao (ePC ⟨l,p⟩)=dv entry (mUni l) (fun q↦ePC ⟨l,q⟩) p:=fun p↦by
     dsimp only [ao];rw [Equiv.symm_apply_apply]
    obtain ⟨d₁,_,hd₁,hmicro₁⟩:=yr entry ao (mUni l)
     (fun p↦ePC ⟨l,p⟩) hprog_l v S
    set nxt:=TM2.stepAux (mUni l) v S
    obtain ⟨d₂,hd₂,hres⟩:=ih nxt.l nxt.var nxt.stk hinv hst
    refine ⟨d₁+d₂,?_,?_⟩
    ·have hd₁':d₁≤ maxDepth:=hd₁.trans (hDepth_ge l)
     rw [Nat.mul_succ];omega
    ·rw [Nat.add_comm d₁ d₂,Function.iterate_add_apply]
     have hmicro₁':
       (bw ao)^[d₁] (Option.map entry (some l),v,S)=
        (Option.map entry nxt.l,nxt.var,nxt.stk):=hmicro₁
     dsimp only;rw [hmicro₁'];exact hres
 let initS:Fin nK→ Z9 (Fin C):=fun k↦if k=eK tm.k₀ then L.map inSym else []
 have hinit_inv:∀ k c,c∈initS (eK k)→(ev k c).isSome:=fun k c hc↦by
  dsimp only [initS] at hc
  by_cases hk:k=tm.k₀
  ·subst hk;rw [if_pos rfl] at hc
   rcases List.mem_map.mp hc with ⟨a,_,rfl⟩;simp [hinSym_ev]
  ·rw [if_neg (eK.injective.ne hk)] at hc;cases hc
 have hinit_dec:fm eK eΛ eσ ev ⟨some (eΛ tm.main),eσ tm.initialState,initS⟩=
   initList tm L:=by
  refine cfg_ext (by simp [fm,initList]) (by simp [fm,initList]) fun k↦?_
  dsimp only [fm,initS]
  by_cases hk:k=tm.k₀
  ·subst hk;rw [if_pos rfl,List.filterMap_map]
   have hflt:L.filterMap (ev tm.k₀ ∘ inSym)=L:=by
    have hgo:∀ xs:Z9 (tm.Γ tm.k₀),xs.filterMap (ev tm.k₀ ∘ inSym)=xs:=by
     intro xs;induction xs with
     | nil=>rfl
     | cons a as ih=>rw [List.filterMap_cons_some (by simpa using hinSym_ev a),ih]
    exact hgo L
   rw [hflt];simp [initList]
  ·rw [if_neg (eK.injective.ne hk),List.filterMap_nil];simp [initList,hk]
 have hout_eq:(flip bind tm.step)^[hout.steps]
   (some (fm eK eΛ eσ ev ⟨some (eΛ tm.main),eσ tm.initialState,initS⟩))=
   some (haltList tm L'):=by
  rw [hinit_dec];exact hout.evals_in_steps
 obtain ⟨d,hd,hpc_none,hres_inv,hres_flt⟩:=
  hsim hout.steps (some (eΛ tm.main)) (eσ tm.initialState) initS hinit_inv hout_eq
 change ((bw ao)^[d] (some (entry (eΛ tm.main)),eσ tm.initialState,initS)).1=none
  at hpc_none
 change ∀ (k:tm.K),∀ c∈((bw ao)^[d]
  (some (entry (eΛ tm.main)),eσ tm.initialState,initS)).2.2 (eK k),(ev k c).isSome=true
  at hres_inv
 change (((bw ao)^[d]
  (some (entry (eΛ tm.main)),eσ tm.initialState,initS)).2.2 (eK tm.k₁)).filterMap (ev tm.k₁)=
  L' at hres_flt
 have hdT:d≤ maxDepth*T:=hd.trans (Nat.mul_le_mul_left maxDepth hout.steps_le_m)
 obtain ⟨rem,hrem⟩:=Nat.exists_eq_add_of_le hdT
 dsimp only
 have hres_eq:
   (bw ao)^[maxDepth*T] (some (entry (eΛ tm.main)),eσ tm.initialState,initS)=
    (bw ao)^[d] (some (entry (eΛ tm.main)),eσ tm.initialState,initS):=by
  rw [hrem,Nat.add_comm d rem,Function.iterate_add_apply]
  rcases hr:(bw ao)^[d] (some (entry (eΛ tm.main)),eσ tm.initialState,initS)
   with ⟨opc,v,S⟩
  rw [hr] at hpc_none;dsimp only at hpc_none;subst hpc_none
  exact xE ao v S rem
 rw [hres_eq]
 refine ⟨hpc_none,?_⟩
 rw [←hres_flt]
 rcases hSk:((bw ao)^[d]
   (some (entry (eΛ tm.main)),eσ tm.initialState,initS)).2.2 (eK tm.k₁) with _ | ⟨c,cs⟩
 ·simp
 ·have hc:(ev tm.k₁ c).isSome:=hres_inv tm.k₁ c (by simp [hSk])
  rcases hev:ev tm.k₁ c with _ | x
  ·rw [hev] at hc;cases hc
  ·simp only [List.head?_cons,Option.bind_some,List.filterMap_cons_some hev]
   exact hev
def u7 (tm:FinTM2):bB tm:=
 let _:=tm.kDecidableEq;let _:=tm.kFin;let _:=tm.ΛFin
 let _:=tm.σFin;let _:=tm.Γk₀Fin
 let eK:tm.K≃ Fin (Fintype.card tm.K):=Fintype.equivFin tm.K
 let eΛ:tm.Λ≃ Fin (Fintype.card tm.Λ):=Fintype.equivFin tm.Λ
 let eσ:tm.σ≃ Fin (Fintype.card tm.σ):=Fintype.equivFin tm.σ
 let eC:ff tm≃ Fin (Fintype.card (ff tm)):=Fintype.equivFin (ff tm)
 let nK:=Fintype.card tm.K;let nΛ:=Fintype.card tm.Λ
 let nσ:=Fintype.card tm.σ;let C:=Fintype.card (ff tm)
 let ev:∀ k,Fin C→ Z5 (tm.Γ k):=fun k c↦jZ tm k (eC.symm c)
 let mUni:Fin nΛ→ TM2.Stmt (fun _:Fin nK↦Fin C) (Fin nΛ) (Fin nσ):=
  fun l↦ee eK eΛ eσ ev (tm.m (eΛ.symm l))
   (fun p↦eC (.inr ⟨eΛ.symm l,p.1,p.2⟩))
 let PC:=Σ l:Fin nΛ,StmtPos (mUni l)
 let ePC:PC≃ Fin (Fintype.card PC):=Fintype.equivFin PC
 let entry:Fin nΛ→ Fin (Fintype.card PC):=fun l↦ePC ⟨l,.here (mUni l)⟩
 let ao:Fin (Fintype.card PC)→ dL (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C):=
  fun pc↦
   let node:=ePC.symm pc
   dv entry (mUni node.1) (fun p↦ePC ⟨node.1,p⟩) node.2
 let maxDepth:ℕ:=Finset.univ.sup (fun l:Fin nΛ↦dU (mUni l))
 have hDepth_ge:∀ l:Fin nΛ,dU (mUni l)≤ maxDepth:=fun l↦
  Finset.le_sup (f:=fun l':Fin nΛ↦dU (mUni l')) (Finset.mem_univ l)
 have hDepth_pos:0< maxDepth:=by
  have h1:=yR (mUni (eΛ tm.main))
  have h2:=hDepth_ge (eΛ tm.main);omega
 let inSym:tm.Γ tm.k₀→ Fin C:=fun a↦eC (.inl a)
 {nK:=nK,nPC:=Fintype.card PC,nσ:=nσ,C:=C,eK:=eK,ev:=ev,inSym:=inSym,inSym_ev:=fun a↦by simp [ev,inSym,jZ],inSym_injective:=fun a b h↦by have h':=eC.injective h;cases h';rfl,pcMain:=entry (eΛ tm.main),vInit:=eσ tm.initialState,ao:=ao,maxDepth:=maxDepth,maxDepth_pos:=hDepth_pos,simulate_outputsInTime:=fun hout↦by exact u8 hout}
end Computability
end
end PLM48
section PLM49
section
namespace Computability
open Turing
def b7:ℕ→ℕ
 | 0=>1
 | 1=>1
 | n+2=>Nat.log2 (n+1)+1
lemma nA (N:ℕ):0< b7 N:=by
 cases N with
 | zero=>decide
 | succ n=>cases n with  |  zero=>decide | succ _=>simp [b7]
lemma oC {N x:ℕ} (hx:x< N):x<2^b7 N:=by
 cases N with
 | zero=>omega
 | succ n=>
  cases n with
  | zero=>
   obtain rfl:x=0:=by omega
   decide
  | succ n=>
   dsimp only [b7]
   have hlt:n+1<2^(Nat.log2 (n+1)+1):=Nat.lt_log2_self
   omega
def fT:{w:ℕ}→(Fin w→ Z4)→ℕ
 | 0,_=>0
 | _+1,f=>(if f 0 then 1 else 0)+2*fT (f ∘ Fin.succ)
@[simp] lemma B8 (f:Fin 0→ Z4):fT f=0:=rfl
@[simp] lemma wb {w:ℕ} (f:Fin (w+1)→ Z4):
  fT f=(if f 0 then 1 else 0)+2*fT (f ∘ Fin.succ):=rfl
lemma nT {w x:ℕ} (hx:x<2^w):
  fT (fun i:Fin w↦Nat.testBit x i.1)=x:=by
 induction w generalizing x with
 | zero=>
  obtain rfl:x=0:=by omega
  rfl
 | succ w ih=>
  rw [wb]
  have htl:((fun i:Fin (w+1)↦Nat.testBit x i.1) ∘ Fin.succ)=
    (fun i:Fin w↦Nat.testBit (x/2) i.1):=by
   funext i;simp [Function.comp_apply,Nat.testBit_div_two]
  rw [htl,ih (by rw [pow_succ'] at hx;omega)]
  have h0:Nat.testBit x 0=(x%2==1):=by
   simp [Nat.testBit,Nat.shiftRight_zero,Nat.one_and_eq_mod_two]
  change (if Nat.testBit x 0=true then 1 else 0)+2*(x/2)=x
  rw [h0]
  cases hmod:x%2 with
  | zero=>simp;omega
  | succ r=>
   have:r=0:=by omega
   subst this;simp;omega
def gF (N:ℕ) (o:Z5 (Fin N)) (i:Fin (b7 (N+1))):Z4:=
 Nat.testBit (match o with  |  none=>0 | some x=>x.1+1) i.1
def a7 (N:ℕ) (f:Fin (b7 (N+1))→ Z4):Z5 (Fin N):=
 match fT f with
 | 0=>none
 | k+1=>if hk:k< N then some ⟨k,hk⟩ else none
lemma qD (N:ℕ) (f:Fin (b7 (N+1))→ Z4):
  a7 N f=
   match fT f with
   | 0=>none
   | k+1=>if hk:k< N then some ⟨k,hk⟩ else none:=rfl
@[simp] lemma eV (N:ℕ) (o:Z5 (Fin N)):
  a7 N (gF N o)=o:=by
 cases o with
 | none=>
  have hd:fT (gF N none)=0:=
   nT (oC (Nat.zero_lt_succ N))
  rw [qD,hd]
 | some x=>
  have hd:fT (gF N (some x))=x.1+1:=
   nT (oC (Nat.succ_lt_succ x.2))
  rw [qD,hd];simp [x.2]
def ia (nPC nσ:ℕ) (opc:Z5 (Fin nPC)) (v:Fin nσ)
  (i:Fin (b7 (nPC+1)+b7 nσ)):Z4:=
 if h:i.1< b7 (nPC+1) then gF nPC opc ⟨i.1,h⟩
 else Nat.testBit v.1 (i.1-b7 (nPC+1))
def cp (nPC nσ:ℕ) (f:Fin (b7 (nPC+1)+b7 nσ)→ Z4):
  Z5 (Fin nPC)×Z5 (Fin nσ):=
 let opc:=a7 nPC (fun i↦f ⟨i.1,lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)
 let vn:=fT (fun i:Fin (b7 nσ)↦
  f ⟨b7 (nPC+1)+i.1,Nat.add_lt_add_left i.2 _⟩)
 (opc,if hv:vn< nσ then some ⟨vn,hv⟩ else none)
lemma wa (nPC nσ:ℕ) (f:Fin (b7 (nPC+1)+b7 nσ)→ Z4):
  cp nPC nσ f=
   let opc:=a7 nPC (fun i↦f ⟨i.1,lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)
   let vn:=fT (fun i:Fin (b7 nσ)↦
    f ⟨b7 (nPC+1)+i.1,Nat.add_lt_add_left i.2 _⟩)
   (opc,if hv:vn< nσ then some ⟨vn,hv⟩ else none):=rfl
@[simp] lemma jW {nPC nσ:ℕ}
  (opc:Z5 (Fin nPC)) (v:Fin nσ):
  cp nPC nσ (ia nPC nσ opc v)=(opc,some v):=by
 have h1:(fun i:Fin (b7 (nPC+1))↦
   ia nPC nσ opc v ⟨i.1,lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)=
   gF nPC opc:=by
  funext i;simp [ia,i.2]
 have h2:fT (fun i:Fin (b7 nσ)↦
   ia nPC nσ opc v ⟨b7 (nPC+1)+i.1,Nat.add_lt_add_left i.2 _⟩)=v.1:=by
  have hf:(fun i:Fin (b7 nσ)↦
    ia nPC nσ opc v ⟨b7 (nPC+1)+i.1,Nat.add_lt_add_left i.2 _⟩)=
    (fun i:Fin (b7 nσ)↦Nat.testBit v.1 i.1):=by
   funext i
   simp [ia,show ¬ (b7 (nPC+1)+i.1< b7 (nPC+1)) by omega]
  rw [hf];exact nT (oC v.2)
 rw [wa];dsimp only
 rw [h1,eV,h2]
 simp [v.2]
abbrev ag {tm:FinTM2} (M:bB tm):ℕ:=
 b7 (M.nPC+1)+b7 M.nσ
abbrev af {tm:FinTM2} (M:bB tm):ℕ:=
 b7 (M.C+1)
lemma rI {tm:FinTM2} (M:bB tm):
  af M=b7 (M.C+1):=rfl
def g8 {tm:FinTM2} (M:bB tm):
  (Fin (ag M)→ Z4)→ Z4:=fun w↦
 decide (cp M.nPC M.nσ w=(some M.pcMain,some M.vInit))
lemma rO {tm:FinTM2} (M:bB tm) (w:Fin (ag M)→ Z4):
  g8 M w=decide (cp M.nPC M.nσ w=(some M.pcMain,some M.vInit)):=
 rfl
def gP {tm:FinTM2} (M:bB tm):
  (Fin (2*ag M+af M)→ Z4)→ Z4:=fun w↦
 let c0:=cp M.nPC M.nσ
  fun i↦w ⟨i.1,by dsimp only [ag] at i ⊢;omega⟩
 let hs:=a7 M.C
  fun i↦w ⟨ag M+i.1,by dsimp only [ag,af] at i ⊢;omega⟩
 let c1:=cp M.nPC M.nσ
  fun i↦w ⟨ag M+af M+i.1,
   by dsimp only [ag,af] at i ⊢;omega⟩
 match c0.2,c1.2 with
 | some v0,some v1=>
  let nxt:=eE M.ao c0.1 v0 hs
  decide (c1.1=nxt.1∧v1=nxt.2)
 | _,_=>false
lemma yn {tm:FinTM2} (M:bB tm)
  (w:Fin (2*ag M+af M)→ Z4):
  gP M w=
   let c0:=cp M.nPC M.nσ
    fun i↦w ⟨i.1,by dsimp only [ag] at i ⊢;omega⟩
   let hs:=a7 M.C
    fun i↦w ⟨ag M+i.1,by dsimp only [ag,af] at i ⊢;omega⟩
   let c1:=cp M.nPC M.nσ
    fun i↦w ⟨ag M+af M+i.1,
     by dsimp only [ag,af] at i ⊢;omega⟩
   match c0.2,c1.2 with
   | some v0,some v1=>
    let nxt:=eE M.ao c0.1 v0 hs
    decide (c1.1=nxt.1∧v1=nxt.2)
   | _,_=>false:=rfl
def e4 {tm:FinTM2} (M:bB tm) (k:Fin M.nK):
  (Fin (ag M+2*af M)→ Z4)→ Z4:=fun w↦
 let c0:=cp M.nPC M.nσ
  fun i↦w ⟨i.1,by dsimp only [ag] at i ⊢;omega⟩
 let hs:=a7 M.C
  fun i↦w ⟨ag M+i.1,by dsimp only [ag,af] at i ⊢;omega⟩
 let top:=a7 M.C
  fun i↦w ⟨ag M+af M+i.1,
   by dsimp only [ag,af] at i ⊢;omega⟩
 match c0.1,c0.2 with
 | none,some _=>true
 | some pc,some _=>
  match M.ao pc with
  | .peek k' _ _ | .pop k' _ _=>if k'=k then decide (hs=top) else true
  | _=>true
 | _,_=>false
lemma yo {tm:FinTM2} (M:bB tm) (k:Fin M.nK)
  (w:Fin (ag M+2*af M)→ Z4):
  e4 M k w=
   let c0:=cp M.nPC M.nσ
    fun i↦w ⟨i.1,by dsimp only [ag] at i ⊢;omega⟩
   let hs:=a7 M.C
    fun i↦w ⟨ag M+i.1,by dsimp only [ag,af] at i ⊢;omega⟩
   let top:=a7 M.C
    fun i↦w ⟨ag M+af M+i.1,
     by dsimp only [ag,af] at i ⊢;omega⟩
   match c0.1,c0.2 with
   | none,some _=>true
   | some pc,some _=>
    match M.ao pc with
    | .peek k' _ _ | .pop k' _ _=>if k'=k then decide (hs=top) else true
    | _=>true
   | _,_=>false:=rfl
def d1 {tm:FinTM2} (M:bB tm) (k:Fin M.nK) (isZero isLast:Z4):
  (Fin (ag M+4*af M)→ Z4)→ Z4:=fun w↦
 let c0:=cp M.nPC M.nσ
  fun i↦w ⟨i.1,by dsimp only [ag] at i ⊢;omega⟩
 let left:=a7 M.C
  fun i↦w ⟨ag M+i.1,by dsimp only [ag,af] at i ⊢;omega⟩
 let cur:=a7 M.C
  fun i↦w ⟨ag M+af M+i.1,
   by dsimp only [ag,af] at i ⊢;omega⟩
 let right:=a7 M.C
  fun i↦w ⟨ag M+2*af M+i.1,
   by dsimp only [ag,af] at i ⊢;omega⟩
 let next:=a7 M.C
  fun i↦w ⟨ag M+3*af M+i.1,
   by dsimp only [ag,af] at i ⊢;omega⟩
 match c0.1,c0.2 with
 | none,some _=>decide (next=cur)
 | some pc,some v0=>
  match M.ao pc with
  | .push k' f _=>
   if k'=k then decide (next=if isZero then some (f v0) else left)
   else decide (next=cur)
  | .pop k' _ _=>
   if k'=k then decide (next=if isLast then none else right)
   else decide (next=cur)
  | _=>decide (next=cur)
 | _,_=>false
lemma yk {tm:FinTM2} (M:bB tm) (k:Fin M.nK) (isZero isLast:Z4)
  (w:Fin (ag M+4*af M)→ Z4):
  d1 M k isZero isLast w=
   let c0:=cp M.nPC M.nσ
    fun i↦w ⟨i.1,by dsimp only [ag] at i ⊢;omega⟩
   let left:=a7 M.C
    fun i↦w ⟨ag M+i.1,by dsimp only [ag,af] at i ⊢;omega⟩
   let cur:=a7 M.C
    fun i↦w ⟨ag M+af M+i.1,
     by dsimp only [ag,af] at i ⊢;omega⟩
   let right:=a7 M.C
    fun i↦w ⟨ag M+2*af M+i.1,
     by dsimp only [ag,af] at i ⊢;omega⟩
   let next:=a7 M.C
    fun i↦w ⟨ag M+3*af M+i.1,
     by dsimp only [ag,af] at i ⊢;omega⟩
   match c0.1,c0.2 with
   | none,some _=>decide (next=cur)
   | some pc,some v0=>
    match M.ao pc with
    | .push k' f _=>
     if k'=k then decide (next=if isZero then some (f v0) else left)
     else decide (next=cur)
    | .pop k' _ _=>
     if k'=k then decide (next=if isLast then none else right)
     else decide (next=cur)
    | _=>decide (next=cur)
   | _,_=>false:=rfl
def d2 {tm:FinTM2} (M:bB tm) (o:Z5 (Fin M.C)):
  (Fin (af M)→ Z4)→ Z4:=fun w↦
 decide (a7 M.C w=o)
lemma kg {tm:FinTM2} (M:bB tm) (o:Z5 (Fin M.C))
  (w:Fin (af M)→ Z4):
  d2 M o w=decide (a7 M.C w=o):=rfl
def ji {tm:FinTM2} (M:bB tm) (inR:Z4→ Fin M.C):
  (Fin (af M)→ Z4)→ Z4:=fun w↦
 match a7 M.C w with
 | none=>true
 | some c=>decide (c=inR false∨c=inR true)
lemma rQ {tm:FinTM2} (M:bB tm) (inR:Z4→ Fin M.C)
  (w:Fin (af M)→ Z4):
  ji M inR w=
   match a7 M.C w with
   | none=>true
   | some c=>decide (c=inR false∨c=inR true):=rfl
def jh {tm:FinTM2} (M:bB tm):
  (Fin (af M+af M)→ Z4)→ Z4:=fun w↦
 let prev:=a7 M.C
  fun i↦w ⟨i.1,lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
 let cur:=a7 M.C
  fun i↦w ⟨af M+i.1,Nat.add_lt_add_left i.2 _⟩
 match prev with
 | none=>decide (cur=none)
 | some _=>true
lemma yp {tm:FinTM2} (M:bB tm)
  (w:Fin (af M+af M)→ Z4):
  jh M w=
   let prev:=a7 M.C
    fun i↦w ⟨i.1,lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
   let cur:=a7 M.C
    fun i↦w ⟨af M+i.1,Nat.add_lt_add_left i.2 _⟩
   match prev with
   | none=>decide (cur=none)
   | some _=>true:=rfl
def gO {tm:FinTM2} (M:bB tm) (isAcceptSym:Fin M.C→ Z4):
  (Fin (ag M+af M)→ Z4)→ Z4:=fun w↦
 let c:=cp M.nPC M.nσ
  fun i↦w ⟨i.1,by dsimp only [ag] at i ⊢;omega⟩
 let top:=a7 M.C
  fun i↦w ⟨ag M+i.1,by dsimp only [ag,af] at i ⊢;omega⟩
 match c.1,c.2,top with
 | none,some _,some sym=>isAcceptSym sym
 | _,_,_=>false
lemma yj {tm:FinTM2} (M:bB tm) (isAcceptSym:Fin M.C→ Z4)
  (w:Fin (ag M+af M)→ Z4):
  gO M isAcceptSym w=
   let c:=cp M.nPC M.nσ
    fun i↦w ⟨i.1,by dsimp only [ag] at i ⊢;omega⟩
   let top:=a7 M.C
    fun i↦w ⟨ag M+i.1,by dsimp only [ag,af] at i ⊢;omega⟩
   match c.1,c.2,top with
   | none,some _,some sym=>isAcceptSym sym
   | _,_,_=>false:=rfl
def dz {tm:FinTM2} (M:bB tm) (inR:Z4→ Fin M.C)
  (isAcceptSym:Fin M.C→ Z4):ℕ:=
 let b1:=max (bo (g8 M)).2 (bo (gP M)).2
 let b2:=max (bo (d2 M none)).2
  (max (bo (ji M inR)).2
   (max (bo (jh M)).2
    (bo (gO M isAcceptSym)).2))
 let b3:=Finset.univ.sup fun k:Fin M.nK↦(bo (e4 M k)).2
 let b4:=Finset.univ.sup fun c:Fin M.C↦(bo (d2 M (some c))).2
 let b5:=Finset.univ.sup fun p:Fin M.nK×Z4×Z4↦
  (bo (d1 M p.1 p.2.1 p.2.2)).2
 max 1 (max b1 (max b2 (max b3 (max b4 b5))))
lemma vf {tm:FinTM2} (M:bB tm) (inR:Z4→ Fin M.C)
  (acc:Fin M.C→ Z4):
  (bo (g8 M)).2≤ dz M inR acc:=
 le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
lemma vc {tm:FinTM2} (M:bB tm) (inR:Z4→ Fin M.C)
  (acc:Fin M.C→ Z4):
  (bo (gP M)).2≤ dz M inR acc:=
 le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
lemma qm {tm:FinTM2} (M:bB tm) (inR:Z4→ Fin M.C)
  (acc:Fin M.C→ Z4):
  (bo (d2 M none)).2≤ dz M inR acc:=
 le_trans (le_max_left _ _)
  (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
lemma vh {tm:FinTM2} (M:bB tm) (inR:Z4→ Fin M.C)
  (acc:Fin M.C→ Z4):
  (bo (ji M inR)).2≤ dz M inR acc:=
 le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
  (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
lemma vg {tm:FinTM2} (M:bB tm) (inR:Z4→ Fin M.C)
  (acc:Fin M.C→ Z4):
  (bo (jh M)).2≤ dz M inR acc:=
 le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
  (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
lemma u9 {tm:FinTM2} (M:bB tm) (inR:Z4→ Fin M.C)
  (acc:Fin M.C→ Z4):
  (bo (gO M acc)).2≤ dz M inR acc:=
 le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
  (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
lemma ve {tm:FinTM2} (M:bB tm) (inR:Z4→ Fin M.C)
  (acc:Fin M.C→ Z4) (k:Fin M.nK):
  (bo (e4 M k)).2≤ dz M inR acc:=
 le_trans (Finset.le_sup (f:=fun k'↦(bo (e4 M k')).2)
  (Finset.mem_univ k))
  (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
   (le_trans (le_max_right _ _) (le_max_right _ _))))
lemma vd {tm:FinTM2} (M:bB tm) (inR:Z4→ Fin M.C)
  (acc:Fin M.C→ Z4) (c:Fin M.C):
  (bo (d2 M (some c))).2≤ dz M inR acc:=
 le_trans (Finset.le_sup (f:=fun c'↦(bo (d2 M (some c'))).2)
  (Finset.mem_univ c))
  (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
   (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
lemma va {tm:FinTM2} (M:bB tm) (inR:Z4→ Fin M.C)
  (acc:Fin M.C→ Z4) (k:Fin M.nK) (z l:Z4):
  (bo (d1 M k z l)).2≤ dz M inR acc:=
 le_trans (Finset.le_sup
  (f:=fun p:Fin M.nK×Z4×Z4↦(bo (d1 M p.1 p.2.1 p.2.2)).2)
  (Finset.mem_univ (k,z,l)))
  (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
   (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
structure a4 (tm:FinTM2) where
 M:bB tm
 inR:Z4→ Fin M.C
 inR_injective:Function.Injective inR
 isAcceptSym:Fin M.C→ Z4
 inSyms:Z9 (Fin M.C)
 Q:ℕ
 T:ℕ
 S:ℕ
 hS:inSyms.length+Q+T+1≤ S
namespace a4
variable {tm:FinTM2} (P:a4 tm)
lemma fN:0< P.S:=by have:=P.hS;omega
def br:ℕ:=ag P.M+af P.M+P.M.nK*P.S*af P.M
lemma lk:P.br=ag P.M+af P.M+P.M.nK*P.S*af P.M:=
 rfl
def aZ:ℕ:=(P.T+1)*P.br
lemma yL:P.aZ=(P.T+1)*P.br:=rfl
def eU (t b:ℕ):ℕ:=t*P.br+b
lemma jU (t b:ℕ):P.eU t b=t*P.br+b:=rfl
def io (t b:ℕ):ℕ:=t*P.br+ag P.M+b
lemma re (t b:ℕ):P.io t b=t*P.br+ag P.M+b:=rfl
def c7 (t k j b:ℕ):ℕ:=
 t*P.br+ag P.M+af P.M+(k*P.S+j)*af P.M+b
lemma kF (t k j b:ℕ):
  P.c7 t k j b=
   t*P.br+ag P.M+af P.M+(k*P.S+j)*af P.M+b:=rfl
lemma v4 {t b:ℕ} (ht:t≤ P.T) (hb:b< ag P.M):
  P.eU t b< P.aZ:=by
 have h1:ag P.M≤ P.br:=by dsimp only [br];omega
 have h2:t*P.br+b<(t+1)*P.br:=by rw [Nat.add_one_mul];omega
 exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))
lemma xe {t b:ℕ} (ht:t≤ P.T) (hb:b< af P.M):
  P.io t b< P.aZ:=by
 have h1:ag P.M+af P.M≤ P.br:=by dsimp only [br];omega
 have h2:t*P.br+ag P.M+b<(t+1)*P.br:=by
  rw [Nat.add_one_mul];omega
 exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))
lemma p9 {t k j b:ℕ} (ht:t≤ P.T) (hk:k< P.M.nK) (hj:j< P.S)
  (hb:b< af P.M):P.c7 t k j b< P.aZ:=by
 have hkj:k*P.S+j< P.M.nK*P.S:=by
  calc k*P.S+j< k*P.S+P.S:=Nat.add_lt_add_left hj _
   _=(k+1)*P.S:=by rw [Nat.succ_mul]
   _≤ P.M.nK*P.S:=Nat.mul_le_mul_right _ hk
 have hkjb:(k*P.S+j)*af P.M+b< P.M.nK*P.S*af P.M:=by
  calc (k*P.S+j)*af P.M+b
    < (k*P.S+j)*af P.M+af P.M:=Nat.add_lt_add_left hb _
   _=(k*P.S+j+1)*af P.M:=by rw [Nat.succ_mul]
   _≤ P.M.nK*P.S*af P.M:=Nat.mul_le_mul_right _ hkj
 have hrow:ag P.M+af P.M+((k*P.S+j)*af P.M+b)<
   P.br:=by
  dsimp only [br];omega
 have h2:P.c7 t k j b<(t+1)*P.br:=by
  dsimp only [c7];rw [Nat.add_one_mul];omega
 exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))
def bG (t:ℕ) (ht:t≤ P.T) (i:Fin (ag P.M)):Fin P.aZ:=
 ⟨P.eU t i.1,P.v4 ht i.2⟩
@[simp]
lemma B1 (t:ℕ) (ht:t≤ P.T) (i:Fin (ag P.M)):
  (P.bG t ht i).1=P.eU t i.1:=rfl
def fc (t:ℕ) (ht:t≤ P.T) (i:Fin (af P.M)):Fin P.aZ:=
 ⟨P.io t i.1,P.xe ht i.2⟩
@[simp]
lemma Cl (t:ℕ) (ht:t≤ P.T) (i:Fin (af P.M)):
  (P.fc t ht i).1=P.io t i.1:=rfl
def aV (t:ℕ) (ht:t≤ P.T) (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S)
  (i:Fin (af P.M)):Fin P.aZ:=
 ⟨P.c7 t k.1 j i.1,P.p9 ht k.2 hj i.2⟩
lemma BZ (t:ℕ) (ht:t≤ P.T) (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S)
  (i:Fin (af P.M)):
  P.aV t ht k j hj i=⟨P.c7 t k.1 j i.1,P.p9 ht k.2 hj i.2⟩:=rfl
@[simp]
lemma jA (t:ℕ) (ht:t≤ P.T) (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S)
  (i:Fin (af P.M)):
  (P.aV t ht k j hj i).1=P.c7 t k.1 j i.1:=rfl
def dO {m₁ m₂ N:ℕ} (u:Fin m₁→ Fin N) (v:Fin m₂→ Fin N)
  (i:Fin (m₁+m₂)):Fin N:=
 if h:i.1< m₁ then u ⟨i.1,h⟩ else v ⟨i.1-m₁,by omega⟩
lemma pT {m₁ m₂ N:ℕ} (u:Fin m₁→ Fin N) (v:Fin m₂→ Fin N)
  (i:Fin (m₁+m₂)):
  dO u v i=if h:i.1< m₁ then u ⟨i.1,h⟩ else v ⟨i.1-m₁,by omega⟩:=rfl
@[simp]
lemma B6 {m₁ m₂ N:ℕ} (u:Fin m₁→ Fin N) (v:Fin m₂→ Fin N)
  (i:Fin (m₁+m₂)):
  (dO u v i).1=
   if h:i.1< m₁ then (u ⟨i.1,h⟩).1 else (v ⟨i.1-m₁,by omega⟩).1:=by
 dsimp only [dO];split_ifs<;>rfl
lemma qk {α:Type*} {m₁ m₂ N:ℕ} (an:Fin N→α)
  (u:Fin m₁→ Fin N) (v:Fin m₂→ Fin N) (i:Fin m₁):
  (an ∘ dO u v) ⟨i.1,lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩=an (u i):=by
 simp [Function.comp_apply,dO,i.2]
lemma ql {α:Type*} {m₁ m₂ N:ℕ} (an:Fin N→α)
  (u:Fin m₁→ Fin N) (v:Fin m₂→ Fin N) (i:Fin m₂):
  (an ∘ dO u v) ⟨m₁+i.1,Nat.add_lt_add_left i.2 _⟩=an (v i):=by
 simp [Function.comp_apply,dO,show ¬ (m₁+i.1< m₁) by omega]
def gd (t:ℕ) (ht:t< P.T):
  Fin (2*ag P.M+af P.M)→ Fin P.aZ:=fun i↦
 if h1:i.1< ag P.M then P.bG t (Nat.le_of_lt ht) ⟨i.1,h1⟩
 else if h2:i.1< ag P.M+af P.M then
  P.fc t (Nat.le_of_lt ht) ⟨i.1-ag P.M,by omega⟩
 else P.bG (t+1) ht ⟨i.1-(ag P.M+af P.M),by omega⟩
lemma pJ (t:ℕ) (ht:t< P.T) (i:Fin (2*ag P.M+af P.M)):
  P.gd t ht i=
   if h1:i.1< ag P.M then P.bG t (Nat.le_of_lt ht) ⟨i.1,h1⟩
   else if h2:i.1< ag P.M+af P.M then
    P.fc t (Nat.le_of_lt ht) ⟨i.1-ag P.M,by omega⟩
   else P.bG (t+1) ht ⟨i.1-(ag P.M+af P.M),by omega⟩:=rfl
@[simp]
lemma B0 (t:ℕ) (ht:t< P.T) (i:Fin (2*ag P.M+af P.M)):
  (P.gd t ht i).1=
   if i.1< ag P.M then P.eU t i.1
   else if i.1< ag P.M+af P.M then P.io t (i.1-ag P.M)
   else P.eU (t+1) (i.1-(ag P.M+af P.M)):=by
 dsimp only [gd,bG,fc];split_ifs<;>rfl
def gf (t:ℕ) (ht:t≤ P.T) (k:Fin P.M.nK):
  Fin (ag P.M+2*af P.M)→ Fin P.aZ:=fun i↦
 if h1:i.1< ag P.M then P.bG t ht ⟨i.1,h1⟩
 else if h2:i.1< ag P.M+af P.M then
  P.fc t ht ⟨i.1-ag P.M,by omega⟩
 else P.aV t ht k 0 P.fN ⟨i.1-(ag P.M+af P.M),by omega⟩
lemma pK (t:ℕ) (ht:t≤ P.T) (k:Fin P.M.nK)
  (i:Fin (ag P.M+2*af P.M)):
  P.gf t ht k i=
   if h1:i.1< ag P.M then P.bG t ht ⟨i.1,h1⟩
   else if h2:i.1< ag P.M+af P.M then
    P.fc t ht ⟨i.1-ag P.M,by omega⟩
   else P.aV t ht k 0 P.fN ⟨i.1-(ag P.M+af P.M),by omega⟩:=rfl
@[simp]
lemma B2 (t:ℕ) (ht:t≤ P.T) (k:Fin P.M.nK)
  (i:Fin (ag P.M+2*af P.M)):
  (P.gf t ht k i).1=
   if i.1< ag P.M then P.eU t i.1
   else if i.1< ag P.M+af P.M then P.io t (i.1-ag P.M)
   else P.c7 t k.1 0 (i.1-(ag P.M+af P.M)):=by
 dsimp only [gf,bG,fc,aV];split_ifs<;>rfl
def eQ (t:ℕ) (ht:t< P.T) (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S):
  Fin (ag P.M+4*af P.M)→ Fin P.aZ:=fun i↦
 let ht0:=Nat.le_of_lt ht
 let jLeft:=j-1
 let jRight:=if j+1< P.S then j+1 else j
 have hjL:jLeft< P.S:=by omega
 have hjR:jRight< P.S:=by dsimp only [jRight];split_ifs<;>omega
 if h0:i.1< ag P.M then P.bG t ht0 ⟨i.1,h0⟩
 else if h1:i.1< ag P.M+af P.M then
  P.aV t ht0 k jLeft hjL ⟨i.1-ag P.M,by omega⟩
 else if h2:i.1< ag P.M+2*af P.M then
  P.aV t ht0 k j hj ⟨i.1-(ag P.M+af P.M),by omega⟩
 else if h3:i.1< ag P.M+3*af P.M then
  P.aV t ht0 k jRight hjR ⟨i.1-(ag P.M+2*af P.M),by omega⟩
 else P.aV (t+1) ht k j hj ⟨i.1-(ag P.M+3*af P.M),by omega⟩
lemma lA (t:ℕ) (ht:t< P.T) (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S)
  (i:Fin (ag P.M+4*af P.M)):
  P.eQ t ht k j hj i=
   let ht0:=Nat.le_of_lt ht
   let jLeft:=j-1
   let jRight:=if j+1< P.S then j+1 else j
   have hjL:jLeft< P.S:=by omega
   have hjR:jRight< P.S:=by dsimp only [jRight];split_ifs<;>omega
   if h0:i.1< ag P.M then P.bG t ht0 ⟨i.1,h0⟩
   else if h1:i.1< ag P.M+af P.M then
    P.aV t ht0 k jLeft hjL ⟨i.1-ag P.M,by omega⟩
   else if h2:i.1< ag P.M+2*af P.M then
    P.aV t ht0 k j hj ⟨i.1-(ag P.M+af P.M),by omega⟩
   else if h3:i.1< ag P.M+3*af P.M then
    P.aV t ht0 k jRight hjR ⟨i.1-(ag P.M+2*af P.M),by omega⟩
   else P.aV (t+1) ht k j hj ⟨i.1-(ag P.M+3*af P.M),by omega⟩:=
 rfl
@[simp]
lemma BY (t:ℕ) (ht:t< P.T) (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S)
  (i:Fin (ag P.M+4*af P.M)):
  (P.eQ t ht k j hj i).1=
   if i.1< ag P.M then P.eU t i.1
   else if i.1< ag P.M+af P.M then
    P.c7 t k.1 (j-1) (i.1-ag P.M)
   else if i.1< ag P.M+2*af P.M then
    P.c7 t k.1 j (i.1-(ag P.M+af P.M))
   else if i.1< ag P.M+3*af P.M then
    P.c7 t k.1 (if j+1< P.S then j+1 else j)
     (i.1-(ag P.M+2*af P.M))
   else P.c7 (t+1) k.1 j (i.1-(ag P.M+3*af P.M)):=by
 dsimp only [eQ,bG,aV];split_ifs<;>rfl
def em (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S):cX P.aZ:=
 let w:=P.aV 0 (Nat.zero_le _) k j hj
 if k=P.M.eK tm.k₀ then
  if hj_in:j< P.inSyms.length then
   ⟨af P.M,d2 P.M (some (P.inSyms[j]'hj_in)),w⟩
  else if j< P.inSyms.length+P.Q then
   ⟨af P.M,ji P.M P.inR,w⟩
  else
   ⟨af P.M,d2 P.M none,w⟩
 else
  ⟨af P.M,d2 P.M none,w⟩
lemma jc (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S):
  P.em k j hj=
   let w:=P.aV 0 (Nat.zero_le _) k j hj
   if k=P.M.eK tm.k₀ then
    if hj_in:j< P.inSyms.length then
     ⟨af P.M,d2 P.M (some (P.inSyms[j]'hj_in)),w⟩
    else if j< P.inSyms.length+P.Q then
     ⟨af P.M,ji P.M P.inR,w⟩
    else
     ⟨af P.M,d2 P.M none,w⟩
   else
    ⟨af P.M,d2 P.M none,w⟩:=rfl
def jB (r:ℕ) (hr:r+1< P.Q):cX P.aZ:=
 have hj0:P.inSyms.length+r< P.S:=by have:=P.hS;omega
 have hj1:P.inSyms.length+(r+1)< P.S:=by have:=P.hS;omega
 ⟨af P.M+af P.M,jh P.M,
  dO (P.aV 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length+r) hj0)
   (P.aV 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length+(r+1)) hj1)⟩
lemma pL (r:ℕ) (hr:r+1< P.Q):
  P.jB r hr=
   ⟨af P.M+af P.M,jh P.M,
    dO (P.aV 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length+r)
     (by have:=P.hS;omega))
     (P.aV 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length+(r+1))
      (by have:=P.hS;omega))⟩:=rfl
def fK (t:ℕ) (ht:t< P.T):Z9 (cX P.aZ):=
 (⟨2*ag P.M+af P.M,gP P.M,
   P.gd t ht⟩:cX P.aZ)::
  ((List.finRange P.M.nK).map fun k↦
   (⟨ag P.M+2*af P.M,e4 P.M k,
    P.gf t (Nat.le_of_lt ht) k⟩:cX P.aZ))++
  ((List.finRange P.M.nK).flatMap fun k↦
   (List.finRange P.S).map fun j↦
    (⟨ag P.M+4*af P.M,d1 P.M k (j.1==0) (j.1+1==P.S),
     P.eQ t ht k j.1 j.2⟩:cX P.aZ))
lemma iL (t:ℕ) (ht:t< P.T):
  P.fK t ht=
   (⟨2*ag P.M+af P.M,gP P.M,
     P.gd t ht⟩:cX P.aZ)::
    ((List.finRange P.M.nK).map fun k↦
     (⟨ag P.M+2*af P.M,e4 P.M k,
      P.gf t (Nat.le_of_lt ht) k⟩:cX P.aZ))++
    ((List.finRange P.M.nK).flatMap fun k↦
     (List.finRange P.S).map fun j↦
      (⟨ag P.M+4*af P.M,d1 P.M k (j.1==0) (j.1+1==P.S),
       P.eQ t ht k j.1 j.2⟩:cX P.aZ)):=rfl
def hU:Z9 (cX P.aZ):=
 [⟨ag P.M,g8 P.M,P.bG 0 (Nat.zero_le _)⟩]++
 ((List.finRange P.M.nK).flatMap fun k↦
  (List.finRange P.S).map fun j↦P.em k j.1 j.2)++
 ((List.finRange (P.Q-1)).pmap (fun r hr↦P.jB r.1 hr)
  fun r _↦by have:=r.2;omega)++
 ((List.finRange P.T).flatMap fun t↦P.fK t.1 t.2)++
 [⟨ag P.M+af P.M,gO P.M P.isAcceptSym,
  dO (P.bG P.T le_rfl) (P.aV P.T le_rfl (P.M.eK tm.k₁) 0 P.fN)⟩]
lemma iM:
  P.hU=
   [⟨ag P.M,g8 P.M,P.bG 0 (Nat.zero_le _)⟩]++
   ((List.finRange P.M.nK).flatMap fun k↦
    (List.finRange P.S).map fun j↦P.em k j.1 j.2)++
   ((List.finRange (P.Q-1)).pmap (fun r hr↦P.jB r.1 hr)
    fun r _↦by have:=r.2;omega)++
   ((List.finRange P.T).flatMap fun t↦P.fK t.1 t.2)++
   [⟨ag P.M+af P.M,gO P.M P.isAcceptSym,
    dO (P.bG P.T le_rfl)
     (P.aV P.T le_rfl (P.M.eK tm.k₁) 0 P.fN)⟩]:=rfl
lemma tp:
  ∀ g∈P.hU,
   (bo g.2.1).2≤ dz P.M P.inR P.isAcceptSym:=by
 intro g hg
 simp only [hU,List.mem_append,List.mem_singleton,List.mem_flatMap,
  List.mem_finRange,true_and,List.mem_map,List.mem_pmap] at hg
 rcases hg with (((rfl | ⟨k,j,rfl⟩) | ⟨r,hr,rfl⟩) | ⟨t,hg⟩) | rfl
 ·exact vf P.M P.inR P.isAcceptSym
 ·dsimp only [em]
  by_cases hk:k=P.M.eK tm.k₀
  ·rw [if_pos hk]
   by_cases h1:j.1< P.inSyms.length
   ·rw [dif_pos h1];exact vd P.M P.inR P.isAcceptSym _
   ·rw [dif_neg h1]
    by_cases h2:j.1< P.inSyms.length+P.Q
    ·rw [if_pos h2];exact vh P.M P.inR P.isAcceptSym
    ·rw [if_neg h2];exact qm P.M P.inR P.isAcceptSym
  ·rw [if_neg hk];exact qm P.M P.inR P.isAcceptSym
 ·exact vg P.M P.inR P.isAcceptSym
 ·simp only [fK,List.cons_append,List.mem_cons,List.mem_append,List.mem_map,
   List.mem_finRange,true_and,List.mem_flatMap] at hg
  rcases hg with rfl | ⟨k,rfl⟩ | ⟨k,j,rfl⟩
  ·exact vc P.M P.inR P.isAcceptSym
  ·exact ve P.M P.inR P.isAcceptSym k
  ·exact va P.M P.inR P.isAcceptSym k _ _
 ·exact u9 P.M P.inR P.isAcceptSym
def lq:bf:=
 j6 (dz P.M P.inR P.isAcceptSym) P.hU P.tp
lemma tq:
  P.lq=
   j6 (dz P.M P.inR P.isAcceptSym) P.hU
    P.tp:=rfl
end a4
end Computability
end
end PLM49
section PLM50
section
namespace Computability
open Turing
namespace a4
variable {tm:FinTM2} (P:a4 tm)
lemma getElem?_microStepStk {K PC σ Sym:Type} [Z7 K]
  (ao:PC→ dL K PC σ Sym) (k:K) (opc:Z5 PC) (v:σ) (L:Z9 Sym)
  {S:ℕ} (hL:L.length< S) (j:ℕ) (hj:j< S):
  (eF ao k opc v L)[j]?=
   match opc with
   | none=>L[j]?
   | some pc=>
    match ao pc with
    | .push k' f _=>
     if k'=k then (if j=0 then some (f v) else L[j-1]?) else L[j]?
    | .pop k' _ _=>
     if k'=k then (if j+1=S then none else L[j+1]?) else L[j]?
    | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt=>L[j]?:=by
 rw [yq]
 cases opc with
 | none=>rfl
 | some pc=>
  dsimp only
  cases ao pc with
  | push k' f _=>
   by_cases hk:k'=k
   ·subst hk;simp only [↓reduceIte]
    cases j with  |  zero=>rfl | succ _=>simp
   ·simp [hk]
  | pop k' _ _=>
   by_cases hk:k'=k
   ·subst hk;simp only [↓reduceIte]
    have htail:L.tail[j]?=L[j+1]?:=by cases L<;>simp
    rw [htail]
    by_cases hjS:j+1=S
    ·rw [if_pos hjS];exact List.getElem?_eq_none (by omega)
    ·rw [if_neg hjS]
   ·simp [hk]
  | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt=>rfl
lemma rP (an:Fin P.aZ→ Z4)
  (u v:Fin (af P.M)→ Fin P.aZ):
  jh P.M (an ∘ dO u v)=
   match a7 P.M.C (an ∘ u) with
   | none=>decide (a7 P.M.C (an ∘ v)=none)
   | some _=>true:=by
 have h0:(fun i:Fin (af P.M)↦
   (an ∘ dO u v) ⟨i.1,lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)=an ∘ u:=
  funext fun i↦qk an u v i
 have h1:(fun i:Fin (af P.M)↦
   (an ∘ dO u v) ⟨af P.M+i.1,Nat.add_lt_add_left i.2 _⟩)=an ∘ v:=
  funext fun i↦ql an u v i
 rw [yp,h0,h1];simp only
 cases a7 P.M.C (an ∘ u)<;>rfl
lemma rK (an:Fin P.aZ→ Z4)
  (u:Fin (ag P.M)→ Fin P.aZ)
  (v:Fin (af P.M)→ Fin P.aZ):
  gO P.M P.isAcceptSym (an ∘ dO u v)=
   match (cp P.M.nPC P.M.nσ (an ∘ u)).1,
      (cp P.M.nPC P.M.nσ (an ∘ u)).2,
      a7 P.M.C (an ∘ v) with
   | none,some _,some sym=>P.isAcceptSym sym
   | _,_,_=>false:=by
 have h0:(fun i:Fin (ag P.M)↦
   (an ∘ dO u v) ⟨i.1,lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)=an ∘ u:=
  funext fun i↦qk an u v i
 have h1:(fun i:Fin (af P.M)↦
   (an ∘ dO u v) ⟨ag P.M+i.1,Nat.add_lt_add_left i.2 _⟩)=an ∘ v:=
  funext fun i↦ql an u v i
 rw [yj,h0,h1];simp only
 rcases cp P.M.nPC P.M.nσ (an ∘ u) with ⟨_ | _,_ | _⟩<;>
  cases a7 P.M.C (an ∘ v)<;>rfl
lemma rM (an:Fin P.aZ→ Z4)
  (t:ℕ) (ht:t< P.T):
  gP P.M (an ∘ P.gd t ht)=
   let c0:=cp P.M.nPC P.M.nσ (an ∘ P.bG t (Nat.le_of_lt ht))
   let hs:=a7 P.M.C (an ∘ P.fc t (Nat.le_of_lt ht))
   let c1:=cp P.M.nPC P.M.nσ (an ∘ P.bG (t+1) ht)
   match c0.2,c1.2 with
   | some v0,some v1=>
    let nxt:=eE P.M.ao c0.1 v0 hs
    decide (c1.1=nxt.1∧v1=nxt.2)
   | _,_=>false:=by
 have h0:(fun i:Fin (ag P.M)↦
   (an ∘ P.gd t ht) ⟨i.1,by have:=i.2;omega⟩)=
   an ∘ P.bG t (Nat.le_of_lt ht):=by
  funext i;simp only [Function.comp_apply,pJ];rw [dif_pos i.2]
 have h1:(fun i:Fin (af P.M)↦
   (an ∘ P.gd t ht) ⟨ag P.M+i.1,by have:=i.2;omega⟩)=
   an ∘ P.fc t (Nat.le_of_lt ht):=by
  funext i;simp only [Function.comp_apply,pJ]
  rw [dif_neg (by omega),dif_pos (by omega)]
  exact congrArg (an ∘ P.fc t _) (Fin.ext (by simp))
 have h2:(fun i:Fin (ag P.M)↦
   (an ∘ P.gd t ht)
    ⟨ag P.M+af P.M+i.1,by have:=i.2;omega⟩)=
   an ∘ P.bG (t+1) ht:=by
  funext i;simp only [Function.comp_apply,pJ]
  rw [dif_neg (by omega),dif_neg (by omega)]
  exact congrArg (an ∘ P.bG (t+1) ht) (Fin.ext (by dsimp only;omega))
 rw [yn,h0,h1,h2];simp only
 rcases cp P.M.nPC P.M.nσ (an ∘ P.bG t (Nat.le_of_lt ht)) with ⟨_,_ | _⟩<;>
  rcases cp P.M.nPC P.M.nσ (an ∘ P.bG (t+1) ht) with ⟨_,_ | _⟩<;>rfl
lemma rN (an:Fin P.aZ→ Z4)
  (t:ℕ) (ht:t≤ P.T) (k:Fin P.M.nK):
  e4 P.M k (an ∘ P.gf t ht k)=
   let c0:=cp P.M.nPC P.M.nσ (an ∘ P.bG t ht)
   let hs:=a7 P.M.C (an ∘ P.fc t ht)
   let top:=a7 P.M.C (an ∘ P.aV t ht k 0 P.fN)
   match c0.1,c0.2 with
   | none,some _=>true
   | some pc,some _=>
    match P.M.ao pc with
    | .peek k' _ _ | .pop k' _ _=>if k'=k then decide (hs=top) else true
    | _=>true
   | _,_=>false:=by
 have h0:(fun i:Fin (ag P.M)↦
   (an ∘ P.gf t ht k) ⟨i.1,by have:=i.2;omega⟩)=
   an ∘ P.bG t ht:=by
  funext i;simp only [Function.comp_apply,pK];rw [dif_pos i.2]
 have h1:(fun i:Fin (af P.M)↦
   (an ∘ P.gf t ht k) ⟨ag P.M+i.1,by have:=i.2;omega⟩)=
   an ∘ P.fc t ht:=by
  funext i;simp only [Function.comp_apply,pK]
  rw [dif_neg (by omega),dif_pos (by omega)]
  exact congrArg (an ∘ P.fc t ht) (Fin.ext (by simp))
 have h2:(fun i:Fin (af P.M)↦
   (an ∘ P.gf t ht k)
    ⟨ag P.M+af P.M+i.1,by have:=i.2;omega⟩)=
   an ∘ P.aV t ht k 0 P.fN:=by
  funext i;simp only [Function.comp_apply,pK]
  rw [dif_neg (by omega),dif_neg (by omega)]
  exact congrArg (an ∘ P.aV t ht k 0 P.fN) (Fin.ext (by dsimp only;omega))
 rw [yo,h0,h1,h2];simp only
 rcases cp P.M.nPC P.M.nσ (an ∘ P.bG t ht) with ⟨_ | pc,_ | _⟩
 ·rfl
 ·rfl
 ·rfl
 ·dsimp only;cases P.M.ao pc<;>rfl
lemma rL (an:Fin P.aZ→ Z4)
  (t:ℕ) (ht:t< P.T) (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S):
  d1 P.M k (j==0) (j+1==P.S) (an ∘ P.eQ t ht k j hj)=
   let c0:=cp P.M.nPC P.M.nσ (an ∘ P.bG t (Nat.le_of_lt ht))
   let left:=a7 P.M.C
    (an ∘ P.aV t (Nat.le_of_lt ht) k (j-1) (by omega))
   let cur:=a7 P.M.C (an ∘ P.aV t (Nat.le_of_lt ht) k j hj)
   let right:=a7 P.M.C
    (an ∘ P.aV t (Nat.le_of_lt ht) k
     (if j+1< P.S then j+1 else j) (by split_ifs<;>omega))
   let next:=a7 P.M.C (an ∘ P.aV (t+1) ht k j hj)
   match c0.1,c0.2 with
   | none,some _=>decide (next=cur)
   | some pc,some v0=>
    match P.M.ao pc with
    | .push k' f _=>
     if k'=k then decide (next=if j==0 then some (f v0) else left)
     else decide (next=cur)
    | .pop k' _ _=>
     if k'=k then decide (next=if j+1==P.S then none else right)
     else decide (next=cur)
    | _=>decide (next=cur)
   | _,_=>false:=by
 have h0:(fun i:Fin (ag P.M)↦
   (an ∘ P.eQ t ht k j hj) ⟨i.1,by have:=i.2;omega⟩)=
   an ∘ P.bG t (Nat.le_of_lt ht):=by
  funext i;simp only [Function.comp_apply,lA];rw [dif_pos i.2]
 have h1:(fun i:Fin (af P.M)↦
   (an ∘ P.eQ t ht k j hj) ⟨ag P.M+i.1,by have:=i.2;omega⟩)=
   an ∘ P.aV t (Nat.le_of_lt ht) k (j-1) (by omega):=by
  funext i;simp only [Function.comp_apply,lA]
  rw [dif_neg (by omega),dif_pos (by omega)]
  exact congrArg (an ∘ P.aV t _ k (j-1) _) (Fin.ext (by simp))
 have h2:(fun i:Fin (af P.M)↦
   (an ∘ P.eQ t ht k j hj)
    ⟨ag P.M+af P.M+i.1,by have:=i.2;omega⟩)=
   an ∘ P.aV t (Nat.le_of_lt ht) k j hj:=by
  funext i;simp only [Function.comp_apply,lA]
  rw [dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
  exact congrArg (an ∘ P.aV t _ k j hj) (Fin.ext (by dsimp only;omega))
 have h3:(fun i:Fin (af P.M)↦
   (an ∘ P.eQ t ht k j hj)
    ⟨ag P.M+2*af P.M+i.1,by have:=i.2;omega⟩)=
   an ∘ P.aV t (Nat.le_of_lt ht) k (if j+1< P.S then j+1 else j)
    (by split_ifs<;>omega):=by
  funext i;simp only [Function.comp_apply,lA]
  rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),
   dif_pos (by omega)]
  exact congrArg (an ∘ P.aV t _ k _ _) (Fin.ext (by dsimp only;omega))
 have h4:(fun i:Fin (af P.M)↦
   (an ∘ P.eQ t ht k j hj)
    ⟨ag P.M+3*af P.M+i.1,by have:=i.2;omega⟩)=
   an ∘ P.aV (t+1) ht k j hj:=by
  funext i;simp only [Function.comp_apply,lA]
  rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),
   dif_neg (by omega)]
  exact congrArg (an ∘ P.aV (t+1) ht k j hj) (Fin.ext (by simp))
 rw [yk,h0,h1,h2,h3,h4];simp only
 rcases cp P.M.nPC P.M.nσ (an ∘ P.bG t (Nat.le_of_lt ht)) with ⟨_ | pc,_ | _⟩
 ·rfl
 ·rfl
 ·rfl
 ·dsimp only;cases P.M.ao pc<;>rfl
lemma wG?_of_mono {Q:ℕ} (f:ℕ→ Z5 Z4)
  (hmono:∀ r,r+1< Q→ f r=none→ f (r+1)=none):
  ∀ r< Q,((List.range Q).filterMap f)[r]?=f r:=by
 have hall_none:∀ a b,a≤ b→ b< Q→ f a=none→ f b=none:=by
  intro a b hab hb ha
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hab;clear hab
  induction d with
  | zero=>exact ha
  | succ d ih=>exact hmono (a+d) (by omega) (ih (by omega))
 have hflt_len:∀ m,(∀ i< m,(f i).isSome=true)→
   ((List.range m).filterMap f).length=m:=by
  intro m;induction m with
  | zero=>intro _;rfl
  | succ m' ihm=>
   intro hm'
   rw [List.range_succ,List.filterMap_append]
   have hs':=hm' m' (Nat.lt_succ_self m')
   rcases hfm':f m' with _ | bm'
   ·rw [hfm'] at hs';cases hs'
   ·simp [hfm',ihm (fun i hi↦hm' i (by omega))]
 have hflt_prefix:∀ m≤ Q,(∀ i< m,(f i).isSome=true)→
   ∀ r< m,((List.range m).filterMap f)[r]?=f r:=by
  intro m _ hall;induction m with
  | zero=>intro r hr;omega
  | succ m ih=>
   intro r hr;rw [List.range_succ,List.filterMap_append]
   rcases hfm:f m with _ | bm
   ·have hs:=hall m (Nat.lt_succ_self m);rw [hfm] at hs;cases hs
   ·have hlen_m:=hflt_len m (fun i hi↦hall i (by omega))
    simp only [List.filterMap_cons_some hfm,List.filterMap_nil]
    by_cases hrm:r< m
    ·rw [List.getElem?_append_left (by omega)]
     exact ih (by omega) (fun i hi↦hall i (by omega)) r hrm
    ·obtain rfl:r=m:=by omega
     rw [List.getElem?_append_right (by omega),hlen_m,Nat.sub_self,hfm];rfl
 by_cases hall:∀ i< Q,(f i).isSome=true
 ·exact hflt_prefix Q le_rfl hall
 ·push Not at hall
  let p:ℕ→ Prop:=fun i↦i< Q∧f i=none
  have hex:∃ i,p i:=by
   rcases hall with ⟨i,hi,hns⟩
   rcases hfi:f i with _ | b
   ·exact ⟨i,hi,hfi⟩
   ·rw [hfi] at hns;exact (hns rfl).elim
  classical
  let m:=Nat.find hex
  have hm_spec:m< Q∧f m=none:=Nat.find_spec hex
  have hm_min:∀ i< m,(f i).isSome=true:=fun i hi↦by
   rcases hfi:f i with _ | _
   ·exact (Nat.find_min hex hi ⟨lt_trans hi hm_spec.1,hfi⟩).elim
   ·rfl
  have hpost_nil:((List.range Q).drop m).filterMap f=[]:=by
   rw [List.filterMap_eq_nil_iff]
   intro x hx
   have hlt:x< Q:=List.mem_range.mp (List.mem_of_mem_drop hx)
   by_cases hxm:m≤ x
   ·exact hall_none m x hxm hlt hm_spec.2
   ·exfalso
    have hdrop:List.drop m (List.range Q)=(List.range (Q-m)).map (m+·):=by
     have hsplit:List.range Q=List.range m++(List.range (Q-m)).map (m+·):=by
      have h1:m+(Q-m)=Q:=by omega
      conv_lhs=>rw [←h1]
      clear h1
      induction (Q-m) with
      | zero=>simp
      | succ d ih=>
       rw [Nat.add_succ,List.range_succ,ih,List.range_succ,
        List.map_append,List.map_singleton,List.append_assoc]
     rw [hsplit,List.drop_left' (List.length_range (n:=m))]
    rw [hdrop] at hx
    rcases List.mem_map.mp hx with ⟨_,_,rfl⟩;omega
  have hw_split:(List.range Q).filterMap f=(List.range m).filterMap f:=by
   rw [←List.take_append_drop m (List.range Q),List.filterMap_append,hpost_nil,
    List.append_nil,List.take_range,min_eq_left (by omega)]
  intro r hr;rw [hw_split]
  by_cases hrm:r< m
  ·exact hflt_prefix m (by omega) hm_min r hrm
  ·rw [hall_none m r (by omega) hr hm_spec.2]
   exact List.getElem?_eq_none ((List.length_filterMap_le _ _).trans (by simp;omega))
lemma Bk (an:Fin P.aZ→ Z4)
  (t:ℕ) (ht0:t< P.T)
  (h_step:∀ g∈P.fK t ht0,g.2.1 (an ∘ g.2.2)=true)
  (cfg:dK (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
  (hlen_t:∀ k:Fin P.M.nK,(cfg.2.2 k).length< P.S)
  (hctrl_t:cp P.M.nPC P.M.nσ (an ∘ P.bG t (Nat.le_of_lt ht0))=
   (cfg.1,some cfg.2.1))
  (hcell_t:∀ (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S),
   a7 P.M.C (an ∘ P.aV t (Nat.le_of_lt ht0) k j hj)=
    (cfg.2.2 k)[j]?):
  let cfg':=bw P.M.ao cfg
  cp P.M.nPC P.M.nσ (an ∘ P.bG (t+1) ht0)=(cfg'.1,some cfg'.2.1)∧
  ∀ (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S),
   a7 P.M.C (an ∘ P.aV (t+1) ht0 k j hj)=(cfg'.2.2 k)[j]?:=by
 let hs_t:=a7 P.M.C (an ∘ P.fc t (Nat.le_of_lt ht0))
 have hctrl_sat:gP P.M (an ∘ P.gd t ht0)=true:=
  h_step ⟨2*ag P.M+af P.M,gP P.M,P.gd t ht0⟩
   (by simp [iL])
 rw [P.rM an t ht0,hctrl_t] at hctrl_sat
 dsimp only at hctrl_sat
 have hctrl_eq:eE P.M.ao cfg.1 cfg.2.1 hs_t=
   eE P.M.ao cfg.1 cfg.2.1 (iA P.M.ao cfg.1 cfg.2.2):=by
  rcases hcfg1:cfg.1 with _ | pc
  ·rfl
  ·have hhead_pc:∀ k:Fin P.M.nK,
     (match P.M.ao pc with
      | .peek k' _ _ | .pop k' _ _=>if k'=k then decide (hs_t=(cfg.2.2 k)[0]?) else true
      | _=>true)=true:=fun k↦by
    have hhd:=h_step
     ⟨ag P.M+2*af P.M,e4 P.M k,
      P.gf t (Nat.le_of_lt ht0) k⟩
     (by simp only [iL,List.cons_append,List.mem_cons,List.mem_append,
        List.mem_map,List.mem_finRange,true_and];exact Or.inr (Or.inl ⟨k,rfl⟩))
    dsimp only at hhd
    rw [P.rN an t (Nat.le_of_lt ht0) k,
     hctrl_t,hcfg1,hcell_t k 0 P.fN] at hhd
    exact hhd
   rw [rR,rR,rJ];dsimp only
   rcases hprog:P.M.ao pc with
    ⟨k,_,_⟩ | ⟨k,_,_⟩ | ⟨k,_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_⟩ | _
   ·rfl
   ·have hhd:=hhead_pc k;rw [hprog] at hhd;dsimp only at hhd ⊢
    rw [if_pos rfl] at hhd;rw [of_decide_eq_true hhd,List.head?_eq_getElem?]
   ·have hhd:=hhead_pc k;rw [hprog] at hhd;dsimp only at hhd ⊢
    rw [if_pos rfl] at hhd;rw [of_decide_eq_true hhd,List.head?_eq_getElem?]
   ·rfl
   ·rfl
   ·rfl
   ·rfl
 refine ⟨?_,fun k j hj↦?_⟩
 ·rcases hc1:cp P.M.nPC P.M.nσ (an ∘ P.bG (t+1) ht0) with ⟨opc1,_ | v1⟩
  ·rw [hc1] at hctrl_sat;cases hctrl_sat
  ·rw [hc1] at hctrl_sat;dsimp only at hctrl_sat
   rcases of_decide_eq_true hctrl_sat with ⟨hopc1,hv1⟩
   rw [hctrl_eq] at hopc1 hv1
   rw [mE,hopc1,hv1]
 ·have hcs:=h_step
   ⟨ag P.M+4*af P.M,d1 P.M k (j==0) (j+1==P.S),
    P.eQ t ht0 k j hj⟩
   (by simp only [iL,List.cons_append,List.mem_cons,List.mem_append,
      List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]; exact Or.inr (Or.inr ⟨k,⟨j,hj⟩,rfl⟩))
  dsimp only at hcs
  rw [P.rL an t ht0 k j hj,hctrl_t] at hcs
  dsimp only at hcs
  rw [mE];dsimp only
  rw [getElem?_microStepStk P.M.ao k cfg.1 cfg.2.1 (cfg.2.2 k) (hlen_t k) j hj]
  rcases hcfg1:cfg.1 with _ | pc
  ·rw [hcfg1] at hcs;dsimp only at hcs ⊢;exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
  ·rw [hcfg1] at hcs;dsimp only at hcs ⊢
   rcases hprog:P.M.ao pc with
    ⟨k',f,_⟩ | ⟨_,_,_⟩ | ⟨k',_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_⟩ | _
   ·rw [hprog] at hcs;dsimp only at hcs ⊢
    by_cases hk':k'=k
    ·rw [if_pos hk'] at hcs ⊢
     have hnx:=of_decide_eq_true hcs
     by_cases hj0:j=0
     ·simpa [hj0] using hnx
     ·have hnx':a7 P.M.C (an ∘ P.aV (t+1) ht0 k j hj)=
        a7 P.M.C
         (an ∘ P.aV t (Nat.le_of_lt ht0) k (j-1) (by omega)):=by
       simpa [hj0] using hnx
      simpa [hj0] using hnx'.trans (hcell_t k (j-1) (by omega))
    ·rw [if_neg hk'] at hcs ⊢;exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
   ·rw [hprog] at hcs;dsimp only at hcs ⊢;exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
   ·rw [hprog] at hcs;dsimp only at hcs ⊢
    by_cases hk':k'=k
    ·rw [if_pos hk'] at hcs ⊢
     have hnx:=of_decide_eq_true hcs
     by_cases hjS:j+1=P.S
     ·simpa [hjS] using hnx
     ·have hjlt:j+1< P.S:=by omega
      have hnx':a7 P.M.C (an ∘ P.aV (t+1) ht0 k j hj)=
        a7 P.M.C (an ∘ P.aV t (Nat.le_of_lt ht0) k
         (if j+1< P.S then j+1 else j) (by rw [if_pos hjlt];exact hjlt)):=by
       simpa [hjS] using hnx
      simpa [hjS] using hnx'.trans ((hcell_t k (if j+1< P.S then j+1 else j)
       (by rw [if_pos hjlt];exact hjlt)).trans (by simp [hjlt]))
    ·rw [if_neg hk'] at hcs ⊢;exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
   ·rw [hprog] at hcs;dsimp only at hcs ⊢;exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
   ·rw [hprog] at hcs;dsimp only at hcs ⊢;exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
   ·rw [hprog] at hcs;dsimp only at hcs ⊢;exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
   ·rw [hprog] at hcs;dsimp only at hcs ⊢;exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
lemma Bj (an:Fin P.aZ→ Z4)
  (hg_mem:∀ g∈P.hU,g.2.1 (an ∘ g.2.2)=true):
  ∃ w:Z9 Z4,w.length≤ P.Q∧
   let initCfg:dK (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C):=
    (some P.M.pcMain,P.M.vInit,
     fun k↦if k=P.M.eK tm.k₀ then P.inSyms++w.map P.inR else [])
   let res:=(bw P.M.ao)^[P.T] initCfg
   res.1=none∧∃ sym,(res.2.2 (P.M.eK tm.k₁)).head?=some sym∧
    P.isAcceptSym sym=true:=by
 have h_initCtrl:g8 P.M (an ∘ P.bG 0 (Nat.zero_le _))=true:=
  hg_mem ⟨ag P.M,g8 P.M,P.bG 0 (Nat.zero_le _)⟩
   (by simp [iM])
 have h_initCell:∀ (k:Fin P.M.nK) (j:Fin P.S),
   (P.em k j.1 j.2).2.1 (an ∘ (P.em k j.1 j.2).2.2)=true:=
  fun k j↦hg_mem _ (by
   simp only [iM,List.mem_append,List.mem_flatMap,List.mem_finRange,
    true_and,List.mem_map]
   exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k,j,rfl⟩))))
 have h_wblank:∀ (r:ℕ) (hr:r+1< P.Q),
   (P.jB r hr).2.1 (an ∘ (P.jB r hr).2.2)=true:=
  fun r hr↦hg_mem _ (by
   have hrm:(⟨r,by omega⟩:Fin (P.Q-1))∈List.finRange (P.Q-1):=List.mem_finRange _
   simp only [iM,List.mem_append,List.mem_pmap]
   exact Or.inl (Or.inl (Or.inr ⟨⟨r,by omega⟩,hrm,rfl⟩)))
 have h_step:∀ (t:Fin P.T) (g:cX P.aZ),g∈P.fK t.1 t.2→
   g.2.1 (an ∘ g.2.2)=true:=fun t g hg↦
  hg_mem _ (by
   simp only [iM,List.mem_append,List.mem_flatMap,List.mem_finRange,true_and]
   exact Or.inl (Or.inr ⟨t,hg⟩))
 have h_acc:gO P.M P.isAcceptSym
   (an ∘ dO (P.bG P.T le_rfl)
    (P.aV P.T le_rfl (P.M.eK tm.k₁) 0 P.fN))=true:=
  hg_mem ⟨ag P.M+af P.M,gO P.M P.isAcceptSym,
   dO (P.bG P.T le_rfl) (P.aV P.T le_rfl (P.M.eK tm.k₁) 0 P.fN)⟩
   (by simp [iM])
 let witOpt (r:ℕ):Z5 Z4:=
  if hr:r< P.Q then
   match a7 P.M.C
     (an ∘ P.aV 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length+r)
      (by have:=P.hS;omega)) with
   | none=>none
   | some c=>some (decide (c=P.inR true))
  else none
 let w:Z9 Z4:=(List.range P.Q).filterMap witOpt
 have hw_len:w.length≤ P.Q:=(List.length_filterMap_le _ _).trans (by simp)
 have hwit_mono:∀ r,r+1< P.Q→ witOpt r=none→ witOpt (r+1)=none:=by
  intro r hr h0
  have hwb:=h_wblank r hr
  rw [pL] at hwb;dsimp only at hwb
  rw [P.rP] at hwb
  dsimp only [witOpt] at h0 ⊢
  rw [dif_pos (by omega:r< P.Q)] at h0
  rw [dif_pos hr]
  rcases hcell0:a7 P.M.C
    (an ∘ P.aV 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length+r)
     (by have:=P.hS;omega)) with _ | _
  ·rw [hcell0] at hwb
   rw [of_decide_eq_true hwb]
  ·rw [hcell0] at h0;cases h0
 have hwit_cell:∀ (r:ℕ) (hr:r< P.Q) (hj:P.inSyms.length+r< P.S),
   (w.map P.inR)[r]?=
    a7 P.M.C (an ∘ P.aV 0 (Nat.zero_le _) (P.M.eK tm.k₀)
     (P.inSyms.length+r) hj):=by
  intro r hr hj
  rw [List.getElem?_map,wG?_of_mono witOpt hwit_mono r hr]
  have hwc:=h_initCell (P.M.eK tm.k₀) ⟨P.inSyms.length+r,hj⟩
  rw [jc] at hwc;dsimp only at hwc
  rw [if_pos rfl,dif_neg (by omega),if_pos (by omega)] at hwc
  dsimp only at hwc;rw [rQ] at hwc
  dsimp only [witOpt];rw [dif_pos hr]
  rcases hcell:a7 P.M.C
    (an ∘ P.aV 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length+r) hj) with _ | c
  ·rfl
  ·rw [hcell] at hwc
   rcases of_decide_eq_true hwc with rfl | rfl
   ·simp [P.inR_injective.ne Bool.false_ne_true]
   ·simp
 let initCfg:dK (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C):=
  (some P.M.pcMain,P.M.vInit,
   fun k↦if k=P.M.eK tm.k₀ then P.inSyms++w.map P.inR else [])
 have hsim:∀ (t:ℕ) (ht:t≤ P.T),
   let cfg:=(bw P.M.ao)^[t] initCfg
   cp P.M.nPC P.M.nσ (an ∘ P.bG t ht)=(cfg.1,some cfg.2.1)∧
   ∀ (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S),
    a7 P.M.C (an ∘ P.aV t ht k j hj)=(cfg.2.2 k)[j]?:=by
  intro t;induction t with
  | zero=>
   intro ht0
   rw [rO] at h_initCtrl
   refine ⟨of_decide_eq_true h_initCtrl,fun k j hj↦?_⟩
   have hic:=h_initCell k ⟨j,hj⟩
   rw [jc] at hic;dsimp only [initCfg,Function.iterate_zero_apply] at hic ⊢
   by_cases hk:k=P.M.eK tm.k₀
   ·subst hk
    rw [if_pos rfl] at hic ⊢
    by_cases h1:j< P.inSyms.length
    ·rw [dif_pos h1] at hic;dsimp only at hic;rw [kg] at hic
     rw [List.getElem?_append_left h1,List.getElem?_eq_getElem h1]
     exact of_decide_eq_true hic
    ·rw [dif_neg h1] at hic
     by_cases h2:j< P.inSyms.length+P.Q
     ·rw [List.getElem?_append_right (by omega)]
      have hr:j-P.inSyms.length< P.Q:=by omega
      have hjeq:P.inSyms.length+(j-P.inSyms.length)=j:=by omega
      have hw':=hwit_cell (j-P.inSyms.length) hr (by omega)
      have hwires:P.aV 0 (Nat.zero_le P.T) (P.M.eK tm.k₀)
        (P.inSyms.length+(j-P.inSyms.length)) (by omega)=
        P.aV 0 ht0 (P.M.eK tm.k₀) j hj:=by
       funext i;exact Fin.ext (by simp [BZ,hjeq])
      rw [hwires] at hw'
      exact hw'.symm
     ·rw [if_neg h2] at hic;dsimp only at hic;rw [kg] at hic
      rw [List.getElem?_eq_none (by simp;omega)]
      exact of_decide_eq_true hic
   ·rw [if_neg hk] at hic ⊢;dsimp only at hic;rw [kg] at hic
    simp only [List.getElem?_nil]
    exact of_decide_eq_true hic
  | succ t ih=>
   intro ht
   obtain ⟨hctrl_t,hcell_t⟩:=ih (Nat.le_of_lt ht)
   have hlen_t:∀ k:Fin P.M.nK,(((bw P.M.ao)^[t] initCfg).2.2 k).length< P.S:=
    fun k↦by
     have h1:=rx P.M.ao initCfg t k
     have h0:(initCfg.2.2 k).length≤ P.inSyms.length+P.Q:=by
      dsimp only [initCfg];split_ifs<;>simp;omega
     have:=P.hS;omega
   simpa only [Function.iterate_succ_apply'] using
    P.Bk an t ht (h_step ⟨t,ht⟩)
     ((bw P.M.ao)^[t] initCfg) hlen_t hctrl_t hcell_t
 obtain ⟨hctrl_T,hcell_T⟩:=hsim P.T le_rfl
 refine ⟨w,hw_len,?_⟩
 rw [P.rK,hctrl_T,hcell_T (P.M.eK tm.k₁) 0 P.fN] at h_acc
 dsimp only at h_acc ⊢
 rcases hres1:((bw P.M.ao)^[P.T] initCfg).1 with _ | _
 ·rw [hres1] at h_acc
  rcases hhd:(((bw P.M.ao)^[P.T] initCfg).2.2 (P.M.eK tm.k₁))[0]? with _ | sym
  ·rw [hhd] at h_acc;cases h_acc
  ·rw [hhd] at h_acc
   exact ⟨rfl,sym,by rwa [List.head?_eq_getElem?],h_acc⟩
 ·rw [hres1] at h_acc;cases h_acc
def i0
  (cfgAt:ℕ→ dK (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
  (u:ℕ):Z4:=
 let t:=u/P.br
 let r:=u%P.br
 let cfg:=cfgAt t
 if hr1:r< ag P.M then
  ia P.M.nPC P.M.nσ cfg.1 cfg.2.1 ⟨r,hr1⟩
 else if hr2:r< ag P.M+af P.M then
  gF P.M.C (iA P.M.ao cfg.1 cfg.2.2)
   ⟨r-ag P.M,by rw [rI] at hr2;omega⟩
 else
  let rem:=r-(ag P.M+af P.M)
  let kj:=rem/af P.M
  let b:=rem%af P.M
  let k:=kj/P.S
  let j:=kj%P.S
  if hk:k< P.M.nK then
   gF P.M.C ((cfg.2.2 ⟨k,hk⟩)[j]?) ⟨b,Nat.mod_lt _ (nA _)⟩
  else false
def kE
  (cfgAt:ℕ→ dK (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
  (u:Fin P.aZ):Z4:=
 P.i0 cfgAt u.1
lemma pj:0< P.br:=by
 have:=nA (P.M.C+1)
 rw [lk,rI]
 omega
lemma jK
  (cfgAt:ℕ→ dK (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
  (t:ℕ) (ht:t≤ P.T):
  P.kE cfgAt ∘ P.bG t ht=
   ia P.M.nPC P.M.nσ (cfgAt t).1 (cfgAt t).2.1:=by
 funext i
 have hi_rs:i.1< P.br:=by have:=i.2;rw [lk];omega
 change P.i0 cfgAt (t*P.br+i.1)=_
 dsimp only [i0]
 have hdiv:(t*P.br+i.1)/P.br=t:=by
  rw [Nat.mul_comm,Nat.mul_add_div P.pj,Nat.div_eq_of_lt hi_rs,Nat.add_zero]
 have hmod:(t*P.br+i.1)%P.br=i.1:=by
  rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hi_rs]
 simp only [hdiv,hmod,i.2,↓reduceDIte]
lemma p7
  (cfgAt:ℕ→ dK (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
  (t:ℕ) (ht:t≤ P.T):
  P.kE cfgAt ∘ P.fc t ht=
   gF P.M.C (iA P.M.ao (cfgAt t).1 (cfgAt t).2.2):=by
 funext i
 have hi_rs:ag P.M+i.1< P.br:=by have:=i.2;rw [lk];omega
 change P.i0 cfgAt (t*P.br+ag P.M+i.1)=_
 dsimp only [i0]
 have hdiv:(t*P.br+ag P.M+i.1)/P.br=t:=by
  rw [Nat.add_assoc,Nat.mul_comm,Nat.mul_add_div P.pj,Nat.div_eq_of_lt hi_rs,
   Nat.add_zero]
 have hmod:(t*P.br+ag P.M+i.1)%P.br=ag P.M+i.1:=by
  rw [Nat.add_assoc,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hi_rs]
 simp only [hdiv,hmod,show ¬ (ag P.M+i.1< ag P.M) by omega,
  Nat.add_lt_add_left i.2 (ag P.M),↓reduceDIte]
 exact congrArg (gF P.M.C _) (Fin.ext (by simp))
lemma fQ
  (cfgAt:ℕ→ dK (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
  (t:ℕ) (ht:t≤ P.T) (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S):
  P.kE cfgAt ∘ P.aV t ht k j hj=
   gF P.M.C (((cfgAt t).2.2 k)[j]?):=by
 funext i
 have hkj:k.1*P.S+j< P.M.nK*P.S:=by
  calc k.1*P.S+j< k.1*P.S+P.S:=Nat.add_lt_add_left hj _
   _=(k.1+1)*P.S:=by rw [Nat.succ_mul]
   _≤ P.M.nK*P.S:=Nat.mul_le_mul_right _ k.2
 have hkjb:(k.1*P.S+j)*af P.M+i.1< P.M.nK*P.S*af P.M:=by
  calc (k.1*P.S+j)*af P.M+i.1
    < (k.1*P.S+j)*af P.M+af P.M:=Nat.add_lt_add_left i.2 _
   _=(k.1*P.S+j+1)*af P.M:=by rw [Nat.succ_mul]
   _≤ P.M.nK*P.S*af P.M:=Nat.mul_le_mul_right _ hkj
 let off:=ag P.M+af P.M+((k.1*P.S+j)*af P.M+i.1)
 have hoff_rs:off< P.br:=by dsimp only [off];rw [lk];omega
 change P.i0 cfgAt
  (t*P.br+ag P.M+af P.M+(k.1*P.S+j)*af P.M+i.1)=_
 have hval:t*P.br+ag P.M+af P.M+
   (k.1*P.S+j)*af P.M+i.1=t*P.br+off:=by dsimp only [off];omega
 rw [hval]
 dsimp only [i0]
 have hdiv:(t*P.br+off)/P.br=t:=by
  rw [Nat.mul_comm,Nat.mul_add_div P.pj,Nat.div_eq_of_lt hoff_rs,Nat.add_zero]
 have hmod:(t*P.br+off)%P.br=off:=by
  rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hoff_rs]
 have hrem:off-(ag P.M+af P.M)=(k.1*P.S+j)*af P.M+i.1:=by
  dsimp only [off];omega
 have hbSym_pos:0< af P.M:=nA _
 have hdiv1:((k.1*P.S+j)*af P.M+i.1)/af P.M=k.1*P.S+j:=by
  rw [Nat.mul_comm _ (af P.M),Nat.mul_add_div hbSym_pos,Nat.div_eq_of_lt i.2,
   Nat.add_zero]
 have hmod1:((k.1*P.S+j)*af P.M+i.1)%af P.M=i.1:=by
  rw [Nat.mul_comm _ (af P.M),Nat.mul_add_mod,Nat.mod_eq_of_lt i.2]
 have hdiv2:(k.1*P.S+j)/P.S=k.1:=by
  rw [Nat.mul_comm k.1 P.S,Nat.mul_add_div P.fN,Nat.div_eq_of_lt hj,Nat.add_zero]
 have hmod2:(k.1*P.S+j)%P.S=j:=by
  rw [Nat.mul_comm k.1 P.S,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
 have hk_eq:(⟨k.1,k.2⟩:Fin P.M.nK)=k:=Fin.ext rfl
 simp only [hdiv,hmod,show ¬ (off< ag P.M) by dsimp only [off];omega,
  show ¬ (off< ag P.M+af P.M) by dsimp only [off];omega,↓reduceDIte,
  hrem,hdiv1,hmod1,hdiv2,hmod2,k.2,hk_eq]
lemma Bi (w:Z9 Z4) (hw_len:w.length≤ P.Q)
  (t:Fin P.T) (g:cX P.aZ) (hg:g∈P.fK t.1 t.2):
  let initCfg:dK (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C):=
   (some P.M.pcMain,P.M.vInit,
    fun k↦if k=P.M.eK tm.k₀ then P.inSyms++w.map P.inR else [])
  let cfgAt:=fun s↦(bw P.M.ao)^[s] initCfg
  g.2.1 (P.kE cfgAt ∘ g.2.2)=true:=by
 intro initCfg cfgAt
 simp only [iL,List.cons_append,List.mem_cons,List.mem_append,List.mem_map,
  List.mem_finRange,true_and,List.mem_flatMap] at hg
 rcases hg with rfl | ⟨k,rfl⟩ | ⟨k,j,rfl⟩
 ·dsimp only
  rw [P.rM,P.jK,P.p7,
   P.jK,jW,eV,
   jW]
  have hstep:cfgAt (t.1+1)=bw P.M.ao (cfgAt t.1):=
   Function.iterate_succ_apply' _ t.1 initCfg
  rw [hstep,mE];simp
 ·dsimp only
  rw [P.rN,P.jK,P.p7,
   P.fQ,jW,eV,
   eV,rJ]
  rcases hpc:(cfgAt t.1).1 with _ | pc
  ·rfl
  ·dsimp only
   rcases P.M.ao pc with ⟨k',_,_⟩ | ⟨k',_,_⟩ | ⟨k',_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_⟩ | _
   ·rfl
   ·by_cases hk':k'=k<;>simp [hk',List.head?_eq_getElem?]
   ·by_cases hk':k'=k<;>simp [hk',List.head?_eq_getElem?]
   ·rfl
   ·rfl
   ·rfl
   ·rfl
 ·dsimp only
  rw [P.rL,P.jK,P.fQ,
   P.fQ,P.fQ,P.fQ,
   jW,eV,
   eV,eV,
   eV]
  have hlen_t:((cfgAt t.1).2.2 k).length< P.S:=by
   dsimp only [cfgAt]
   have h1:=rx P.M.ao initCfg t.1 k
   have h0:(initCfg.2.2 k).length≤ P.inSyms.length+P.Q:=by
    dsimp only [initCfg];split_ifs<;>simp;omega
   have:=P.hS;have:=t.2;omega
  have hstep:(cfgAt (t.1+1)).2.2 k=
    eF P.M.ao k (cfgAt t.1).1 (cfgAt t.1).2.1 ((cfgAt t.1).2.2 k):=by
   dsimp only [cfgAt]
   rw [Function.iterate_succ_apply',mE]
  rw [hstep,getElem?_microStepStk P.M.ao k (cfgAt t.1).1 (cfgAt t.1).2.1
   ((cfgAt t.1).2.2 k) hlen_t j.1 j.2]
  rcases hpc:(cfgAt t.1).1 with _ | pc
  ·simp
  ·dsimp only
   rcases P.M.ao pc with ⟨k',_,_⟩ | ⟨_,_,_⟩ | ⟨k',_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_⟩ | _
   ·by_cases hk':k'=k<;>by_cases hj0:j.1=0<;>simp [hk',hj0]
   ·simp
   ·by_cases hk':k'=k
    ·by_cases hjS:j.1+1=P.S
     ·simp [hk',hjS]
     ·have hjlt:j.1+1< P.S:=by omega
      simp [hk',hjS,hjlt]
    ·simp [hk']
   ·simp
   ·simp
   ·simp
   ·simp
lemma Bh:
  P.lq.iU↔
   ∃ w:Z9 Z4,w.length≤ P.Q∧
    let initCfg:dK (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C):=
     (some P.M.pcMain,P.M.vInit,
      fun k↦if k=P.M.eK tm.k₀ then P.inSyms++w.map P.inR else [])
    let res:=(bw P.M.ao)^[P.T] initCfg
    res.1=none∧∃ sym,(res.2.2 (P.M.eK tm.k₁)).head?=some sym∧
     P.isAcceptSym sym=true:=by
 rw [tq,xA]
 refine ⟨fun ⟨an,hbase⟩↦P.Bj an hbase,?_⟩
 rintro ⟨w,hw_len,hpc_T,sym,hhead_T,hacc_sym⟩
 let initCfg:dK (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C):=
  (some P.M.pcMain,P.M.vInit,
   fun k↦if k=P.M.eK tm.k₀ then P.inSyms++w.map P.inR else [])
 let cfgAt (t:ℕ):=(bw P.M.ao)^[t] initCfg
 refine ⟨P.kE cfgAt,fun g hg↦?_⟩
 simp only [iM,List.mem_append,List.mem_singleton,List.mem_flatMap,
  List.mem_finRange,true_and,List.mem_map,List.mem_pmap] at hg
 rcases hg with (((rfl | ⟨k,j,rfl⟩) | ⟨r,hr,rfl⟩) | ⟨t,hg⟩) | rfl
 ·dsimp only;rw [rO]
  rw [P.jK cfgAt 0 (Nat.zero_le _),jW]
  simp [cfgAt,initCfg]
 ·rw [jc];dsimp only
  by_cases hk:k=P.M.eK tm.k₀
  ·rw [if_pos hk]
   have hstk0:(cfgAt 0).2.2 k=P.inSyms++w.map P.inR:=by simp [cfgAt,initCfg,hk]
   by_cases hj_in:j.1< P.inSyms.length
   ·rw [dif_pos hj_in];dsimp only;rw [kg]
    rw [P.fQ cfgAt 0 (Nat.zero_le _) k j.1 j.2,
     eV,hstk0,
     List.getElem?_append_left hj_in,List.getElem?_eq_getElem hj_in]
    simp
   ·rw [dif_neg hj_in]
    by_cases hj_w:j.1< P.inSyms.length+P.Q
    ·rw [if_pos hj_w];dsimp only;rw [rQ]
     rw [P.fQ cfgAt 0 (Nat.zero_le _) k j.1 j.2,
      eV,hstk0,
      List.getElem?_append_right (by omega),List.getElem?_map]
     rcases w[j.1-P.inSyms.length]? with _ | (_ | _)<;>simp
    ·rw [if_neg hj_w];dsimp only;rw [kg]
     rw [P.fQ cfgAt 0 (Nat.zero_le _) k j.1 j.2,
      eV,hstk0,List.getElem?_eq_none (by simp;omega)]
     simp
  ·rw [if_neg hk];dsimp only;rw [kg]
   rw [P.fQ cfgAt 0 (Nat.zero_le _) k j.1 j.2,
    eV]
   simp [cfgAt,initCfg,hk]
 ·rw [pL];dsimp only
  rw [P.rP,P.fQ,
   P.fQ,eV,
   eV]
  have hstk0:(cfgAt 0).2.2 (P.M.eK tm.k₀)=P.inSyms++w.map P.inR:=by
   simp [cfgAt,initCfg]
  rw [hstk0]
  rcases hprev:(P.inSyms++w.map P.inR)[P.inSyms.length+r.1]? with _ | _
  ·have hlen_le:=List.getElem?_eq_none_iff.mp hprev
   have hnext:(P.inSyms++w.map P.inR)[P.inSyms.length+(r.1+1)]?=none:=
    List.getElem?_eq_none (by omega)
   rw [hnext];rfl
  ·rfl
 ·exact P.Bi w hw_len t g hg
 ·dsimp only
  rw [P.rK,P.jK,P.fQ,
   jW,eV]
  rw [List.head?_eq_getElem?] at hhead_T
  dsimp only [cfgAt]
  rw [hpc_T,hhead_T];exact hacc_sym
end a4
end Computability
end
end PLM50

/- 对计算表的行、栈和单元编号，逐段生成 3-SAT 子句并证明生成过程耗时为多项式。 -/
section PLM51
section
namespace Computability
open Turing
lemma jC {α β:Type*} (L₁ L₂:Z9 α) (k:ℕ)
  (f:α×ℕ→ Z9 β):
  ((L₁++L₂).zipIdx k).flatMap f=
   (L₁.zipIdx k).flatMap f++(L₂.zipIdx (k+L₁.length)).flatMap f:=by
 rw [List.zipIdx_append,List.flatMap_append]
lemma x9 {α:Type*} (g:ℕ→α) (m s k:ℕ):
  (((List.range m).map (fun i↦g (s+i))).zipIdx k)=
   (List.range m).map (fun i↦(g (s+i),k+i)):=by
 refine List.ext_getElem (by simp) fun i h1 _↦?_
 simp
lemma sf {α β:Type*} {n:ℕ} (f:(i:ℕ)→ i< n→α)
  (hmem:∀ i∈List.range n,i< n) (k:ℕ) (F:α×ℕ→ Z9 β)
  (G:ℕ→ Z9 β) (hFG:∀ (i:ℕ) (hi:i< n),F (f i hi,k+i)=G i):
  (((List.range n).pmap f hmem).zipIdx k).flatMap F=(List.range n).flatMap G:=by
 cases n with
 | zero=>rfl
 | succ m=>
  let fTot (i:ℕ):α:=
   if hi:i< m+1 then f i hi else f 0 (Nat.zero_lt_succ m)
  have hpmap:(List.range (m+1)).pmap f hmem=
    (List.range (m+1)).map (fun i↦fTot (0+i)):=by
   refine List.ext_getElem (by simp) fun i h1 _↦?_
   have hi:i< m+1:=by simpa using h1
   simp only [List.getElem_pmap,List.getElem_map,List.getElem_range,Nat.zero_add,
    fTot,dif_pos hi]
  rw [hpmap,x9 fTot (m+1) 0 k,List.flatMap_map]
  refine List.flatMap_congr fun i hi↦?_
  have hi':i< m+1:=List.mem_range.mp hi
  simp only [Nat.zero_add,fTot,dif_pos hi']
  exact hFG i hi'
lemma mu {α β:Type*} {n:ℕ} (f:Fin n→α)
  (k:ℕ) (F:α×ℕ→ Z9 β) (G:ℕ→ Z9 β)
  (hFG:∀ (i:ℕ) (hi:i< n),F (f ⟨i,hi⟩,k+i)=G i):
  (((List.finRange n).map f).zipIdx k).flatMap F=(List.range n).flatMap G:=by
 have heq:(List.finRange n).map f=
   (List.range n).pmap (fun i hi↦f ⟨i,hi⟩) (fun _ h↦List.mem_range.mp h):=
  List.ext_getElem (by simp) fun i _ _↦by simp
 rw [heq]
 exact sf (fun i hi↦f ⟨i,hi⟩) _ k F G hFG
lemma zh {α β:Type*} {n:ℕ} {P:Fin n→ Prop}
  (f:(r:Fin n)→ P r→α) (hmem:∀ r∈List.finRange n,P r)
  (k:ℕ) (F:α×ℕ→ Z9 β) (G:ℕ→ Z9 β)
  (hFG:∀ (i:ℕ) (hi:i< n),F (f ⟨i,hi⟩ (hmem ⟨i,hi⟩ (List.mem_finRange _)),k+i)=
   G i):
  (((List.finRange n).pmap f hmem).zipIdx k).flatMap F=(List.range n).flatMap G:=by
 have heq:(List.finRange n).pmap f hmem=
   (List.range n).pmap (fun i hi↦f ⟨i,hi⟩ (hmem ⟨i,hi⟩ (List.mem_finRange _)))
    (fun _ h↦List.mem_range.mp h):=
  List.ext_getElem (by simp) fun i _ _↦by simp
 rw [heq]
 exact sf _ _ k F G hFG
lemma n8 {α β:Type*} {n c:ℕ}
  (f:Fin n→ Z9 α) (hlen:∀ t:Fin n,(f t).length=c)
  (k:ℕ) (F:α×ℕ→ Z9 β):
  (((List.finRange n).flatMap f).zipIdx k).flatMap F=
   (List.finRange n).flatMap fun t↦((f t).zipIdx (k+t.1*c)).flatMap F:=by
 have hgen:∀ (L:Z9 (Fin n)) (k₀:ℕ),
   ((L.flatMap f).zipIdx k₀).flatMap F=
    (L.zipIdx 0).flatMap fun p↦((f p.1).zipIdx (k₀+p.2*c)).flatMap F:=by
  intro L;induction L with
  | nil=>intro _;rfl
  | cons x xs ih=>
   intro k₀
   rw [List.flatMap_cons,jC,hlen x,ih (k₀+c),
    List.zipIdx_cons,List.flatMap_cons,Nat.zero_mul,Nat.add_zero]
   congr 1
   have hshift:∀ (xs':Z9 (Fin n)) (m:ℕ),
     ((xs'.zipIdx (m+1)).flatMap fun p↦
      ((f p.1).zipIdx (k₀+p.2*c)).flatMap F)=
     ((xs'.zipIdx m).flatMap fun p↦
      ((f p.1).zipIdx (k₀+c+p.2*c)).flatMap F):=by
    intro xs';induction xs' with
    | nil=>intro _;rfl
    | cons _ ys ihy=>
     intro m
     simp only [List.zipIdx_cons,List.flatMap_cons,ihy (m+1)]
     have:k₀+(m+1)*c=k₀+c+m*c:=by rw [Nat.add_one_mul];omega
     rw [this]
   exact (hshift xs 0).symm
 rw [hgen (List.finRange n) k]
 have hfin:(List.finRange n).zipIdx 0=(List.finRange n).map fun t↦(t,t.1):=
  List.ext_getElem (by simp) fun i _ _↦by simp
 rw [hfin,List.flatMap_map]
lemma wM {α β:Type*} {n c:ℕ}
  (f:Fin n→ Z9 α) (hlen:∀ t:Fin n,(f t).length=c)
  (k:ℕ) (F:α×ℕ→ Z9 β) (G:ℕ→ Z9 β)
  (hG:∀ (t:ℕ) (ht:t< n),((f ⟨t,ht⟩).zipIdx (k+t*c)).flatMap F=G t):
  (((List.finRange n).flatMap f).zipIdx k).flatMap F=(List.range n).flatMap G:=by
 rw [n8 f hlen k F,List.flatMap_def,List.flatMap_def]
 congr 1
 exact List.ext_getElem (by simp) fun t h1 _↦by
  have ht:t< n:=by simpa using h1
  simp only [List.getElem_map,List.getElem_finRange,List.getElem_range]
  exact hG t ht
lemma je {α β:Type*} (L:Z9 α) (f:α→ Z9 β) (c:ℕ)
  (hf:∀ a∈L,(f a).length=c):(L.flatMap f).length=L.length*c:=by
 induction L with
 | nil=>simp
 | cons a as ih=>
  rw [List.flatMap_cons,List.length_append,hf a (List.mem_cons_self ..),
   ih (fun x hx↦hf x (List.mem_cons_of_mem _ hx)),List.length_cons,Nat.succ_mul]
  omega
def fx {α αΓ:Type} (ea:α→ Z9 αΓ) {tm:FinTM2}
  (M:bB tm) (inL:αΓ→ Fin M.C) (inR:Z4→ Fin M.C)
  (hinR:Function.Injective inR) (isAcceptSym:Fin M.C→ Z4)
  (q pTime:Z6 ℕ) (x:α):a4 tm where
 M:=M
 inR:=inR
 inR_injective:=hinR
 isAcceptSym:=isAcceptSym
 inSyms:=(ea x).map inL
 Q:=q.eval (ea x).length
 T:=M.maxDepth*pTime.eval ((ea x).length+q.eval (ea x).length)
 S:=(ea x).length+q.eval (ea x).length+
  M.maxDepth*pTime.eval ((ea x).length+q.eval (ea x).length)+1
 hS:=by simp only [List.length_map];exact le_rfl
@[simp] lemma nm {α αΓ:Type} (ea:α→ Z9 αΓ) {tm:FinTM2}
  (M:bB tm) (inL:αΓ→ Fin M.C) (inR:Z4→ Fin M.C)
  (hinR:Function.Injective inR) (isAcceptSym:Fin M.C→ Z4)
  (q pTime:Z6 ℕ) (x:α):
  (fx ea M inL inR hinR isAcceptSym q pTime x).M=M:=rfl
@[simp] lemma Cj {α αΓ:Type} (ea:α→ Z9 αΓ) {tm:FinTM2}
  (M:bB tm) (inL:αΓ→ Fin M.C) (inR:Z4→ Fin M.C)
  (hinR:Function.Injective inR) (isAcceptSym:Fin M.C→ Z4)
  (q pTime:Z6 ℕ) (x:α):
  (fx ea M inL inR hinR isAcceptSym q pTime x).inR=inR:=rfl
@[simp] lemma Ck {α αΓ:Type} (ea:α→ Z9 αΓ) {tm:FinTM2}
  (M:bB tm) (inL:αΓ→ Fin M.C) (inR:Z4→ Fin M.C)
  (hinR:Function.Injective inR) (isAcceptSym:Fin M.C→ Z4)
  (q pTime:Z6 ℕ) (x:α):
  (fx ea M inL inR hinR isAcceptSym q pTime x).isAcceptSym=isAcceptSym:=rfl
@[simp] lemma tE {α αΓ:Type} (ea:α→ Z9 αΓ) {tm:FinTM2}
  (M:bB tm) (inL:αΓ→ Fin M.C) (inR:Z4→ Fin M.C)
  (hinR:Function.Injective inR) (isAcceptSym:Fin M.C→ Z4)
  (q pTime:Z6 ℕ) (x:α):
  (fx ea M inL inR hinR isAcceptSym q pTime x).inSyms=(ea x).map inL:=rfl
@[simp] lemma Cg {α αΓ:Type} (ea:α→ Z9 αΓ) {tm:FinTM2}
  (M:bB tm) (inL:αΓ→ Fin M.C) (inR:Z4→ Fin M.C)
  (hinR:Function.Injective inR) (isAcceptSym:Fin M.C→ Z4)
  (q pTime:Z6 ℕ) (x:α):
  (fx ea M inL inR hinR isAcceptSym q pTime x).Q=q.eval (ea x).length:=rfl
@[simp] lemma Ci {α αΓ:Type} (ea:α→ Z9 αΓ) {tm:FinTM2}
  (M:bB tm) (inL:αΓ→ Fin M.C) (inR:Z4→ Fin M.C)
  (hinR:Function.Injective inR) (isAcceptSym:Fin M.C→ Z4)
  (q pTime:Z6 ℕ) (x:α):
  (fx ea M inL inR hinR isAcceptSym q pTime x).T=
   M.maxDepth*pTime.eval ((ea x).length+q.eval (ea x).length):=rfl
@[simp] lemma Ch {α αΓ:Type} (ea:α→ Z9 αΓ) {tm:FinTM2}
  (M:bB tm) (inL:αΓ→ Fin M.C) (inR:Z4→ Fin M.C)
  (hinR:Function.Injective inR) (isAcceptSym:Fin M.C→ Z4)
  (q pTime:Z6 ℕ) (x:α):
  (fx ea M inL inR hinR isAcceptSym q pTime x).S=
   (ea x).length+q.eval (ea x).length+
    M.maxDepth*pTime.eval ((ea x).length+q.eval (ea x).length)+1:=rfl
section LocalCombinators
variable {α β αΓ βΓ:Type} {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ}
lemma k5 [Finite αΓ] [Finite βΓ]:
  aa (aI ea eb) ea Prod.fst:=fk ea eb
lemma la [Finite αΓ] [Finite βΓ]:
  aa (aI ea eb) eb Prod.snd:=fl ea eb
lemma au [Finite αΓ] [Finite βΓ] (b:β):
  aa ea eb (fun _↦b):=i9 ea eb b
lemma aG {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea ah (fun x↦f x+g x):=
 (hf.bK hg).comp lU
lemma bp {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea ah (fun x↦f x*g x):=
 (hf.bK hg).comp lY
lemma km {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea ah (fun x↦f x-g x):=
 (hf.bK hg).comp nL
lemma oY {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea encodeBool (fun x↦decide (f x< g x)):=
 (hf.bK hg).comp qu
lemma oS {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea encodeBool (fun x↦decide (f x=g x)):=
 (hf.bK hg).comp lV
lemma iD {f g:α→ Z9 Z4} (hf:aa ea id f)
  (hg:aa ea id g):
  aa ea (id:Z9 Z4→ Z9 Z4) (fun x↦f x++g x):=
 (hf.bK hg).comp lX
def ef {arity:ℕ} (R:(Fin arity→ Z4)→ Z4):
  Z9 (fd arity):=
 (bo R).1
lemma vi {arity:ℕ} (R:(Fin arity→ Z4)→ Z4):
  ef R=(bo R).1:=rfl
lemma hC [Finite αΓ] {arity:ℕ} (R:(Fin arity→ Z4)→ Z4)
  (aS:Fin arity→α→ℕ) (auxBase:α→ℕ)
  (hw:∀ i,aa ea ah (aS i))
  (ha:aa ea ah auxBase):
  aa ea (id:Z9 Z4→ Z9 Z4)
   (fun x↦cM (ef R) (fun i↦aS i x) (auxBase x)):=
 vv (ef R) aS auxBase hw ha
lemma mS [Finite αΓ]:
  ∀ {m:ℕ} (f:Fin m→α→ Z9 Z4),
   (∀ k,aa ea (id:Z9 Z4→ Z9 Z4) (f k))→
   aa ea (id:Z9 Z4→ Z9 Z4)
    (fun x↦(List.finRange m).flatMap fun k↦f k x)
 | 0,_,_=>au []
 | _+1,f,hf=>
  (iD (hf 0) (mS (fun k↦f k.succ) (fun k↦hf k.succ))).of_eq fun _↦by
   rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
def kO {C:ℕ} (pred:Fin C→α→ Z4) (branch:Fin C→α→ Z9 Z4):
  (r:ℕ)→ r≤ C→α→ Z9 Z4
 | 0,_,_=>[]
 | r+1,hr,x=>
  if pred ⟨r,hr⟩ x then branch ⟨r,hr⟩ x else kO pred branch r (Nat.le_of_lt hr) x
lemma qU {C:ℕ} (pred:Fin C→α→ Z4) (branch:Fin C→α→ Z9 Z4):
  ∀ (r:ℕ) (hr:r≤ C) (x:α) (c:Fin C),
   c.1< r→(∀ c':Fin C,pred c' x=decide (c=c'))→
   kO pred branch r hr x=branch c x
 | 0,_,_,_,hc,_=>absurd hc (Nat.not_lt_zero _)
 | r+1,hr,x,c,hc,hpred=>by
  dsimp only [kO];rw [hpred ⟨r,hr⟩]
  by_cases hcr:c=⟨r,hr⟩
  ·subst hcr;simp
  ·have hne:c.1≠r:=fun hv↦hcr (Fin.ext hv)
   rw [if_neg (by simp [hcr])]
   exact qU pred branch r (Nat.le_of_lt hr) x c (by omega) hpred
lemma r8 [Finite αΓ] {C:ℕ} (pred:Fin C→α→ Z4)
  (branch:Fin C→α→ Z9 Z4)
  (hpred:∀ c,aa ea encodeBool (pred c))
  (hbr:∀ c,aa ea (id:Z9 Z4→ Z9 Z4) (branch c)):
  ∀ (r:ℕ) (hr:r≤ C),
   aa ea (id:Z9 Z4→ Z9 Z4) (kO pred branch r hr)
 | 0,_=>au []
 | r+1,hr=>
  aa.ite (hpred ⟨r,hr⟩) (hbr ⟨r,hr⟩)
   (r8 pred branch hpred hbr r (Nat.le_of_lt hr))
end LocalCombinators
section TableauPolyTime
lemma Bg {tm:FinTM2} (P:a4 tm):
  P.hU.length=
   1+P.M.nK*P.S+(P.Q-1)+P.T*(1+P.M.nK+P.M.nK*P.S)+1:=by
 have hcell:∀ k:Fin P.M.nK,
   ((List.finRange P.S).map fun j↦P.em k j.1 j.2).length=P.S:=by simp
 have hstep:∀ t:Fin P.T,(P.fK t.1 t.2).length=1+P.M.nK+P.M.nK*P.S:=by
  intro t
  rw [a4.iL,List.cons_append,List.length_cons,List.length_append,
   List.length_map,List.length_finRange,
   je _ _ P.S (fun _ _↦by simp),List.length_finRange]
  omega
 rw [a4.iM,List.length_append,List.length_append,
  List.length_append,List.length_append,List.length_singleton,List.length_singleton,
  je _ _ P.S (fun k _↦hcell k),List.length_finRange,
  List.length_pmap,List.length_finRange,
  je _ _ (1+P.M.nK+P.M.nK*P.S) (fun t _↦hstep t),
  List.length_finRange]
def c3 {N₀:ℕ} (B:ℕ) (p:cX N₀×ℕ):Z9 Z4:=
 cM (ef p.1.2.1) (fun i↦(p.1.2.2 i).1) (N₀+p.2*B)
variable {α αΓ:Type} [Finite αΓ] (ea:α→ Z9 αΓ) {tm:FinTM2}
 (M:bB tm) (inL:αΓ→ Fin M.C) (inR:Z4→ Fin M.C)
 (hinR:Function.Injective inR) (isAcceptSym:Fin M.C→ Z4)
 (q pTime:Z6 ℕ)
abbrev vP (x:α):a4 tm:=
 fx ea M inL inR hinR isAcceptSym q pTime x
lemma k7:
  aa ea ah (fun x↦(vP ea M inL inR hinR isAcceptSym q pTime x).Q):=
 qq ea q
lemma mU:
  aa ea ah (fun x↦(vP ea M inL inR hinR isAcceptSym q pTime x).T):=
 (bp (au M.maxDepth)
  (qq ea (pTime.comp (Polynomial.X+q)))).of_eq fun x↦by
   simp [vP,Polynomial.eval_comp]
lemma k8:
  aa ea ah (fun x↦(vP ea M inL inR hinR isAcceptSym q pTime x).S):=
 aG (aG (aG (jR ea)
  (k7 ea M inL inR hinR isAcceptSym q pTime))
  (mU ea M inL inR hinR isAcceptSym q pTime)) (au 1)
lemma mW:
  aa ea ah
   (fun x↦(vP ea M inL inR hinR isAcceptSym q pTime x).br):=
 (aG (au (ag M+af M))
  (bp (bp (au M.nK) (k8 ea M inL inR hinR isAcceptSym q pTime))
   (au (af M)))).of_eq fun x↦by
    rw [a4.lk];simp [vP]
lemma mV:
  aa ea ah
   (fun x↦(vP ea M inL inR hinR isAcceptSym q pTime x).aZ):=
 (bp (aG (mU ea M inL inR hinR isAcceptSym q pTime) (au 1))
  (mW ea M inL inR hinR isAcceptSym q pTime)).of_eq fun x↦by
   rw [a4.yL]
lemma xp {tm:FinTM2} (P:a4 tm)
  (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S)
  (hk:k=P.M.eK tm.k₀) (hj1:j< P.inSyms.length):
  P.em k j hj=
   ⟨af P.M,d2 P.M (some (P.inSyms[j]'hj1)),
    P.aV 0 (Nat.zero_le _) k j hj⟩:=by
 rw [a4.jc];dsimp only
 rw [if_pos hk,dif_pos hj1]
lemma xt {tm:FinTM2} (P:a4 tm)
  (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S)
  (hk:k=P.M.eK tm.k₀) (hj1:¬ j< P.inSyms.length)
  (hj2:j< P.inSyms.length+P.Q):
  P.em k j hj=
   ⟨af P.M,ji P.M P.inR,
    P.aV 0 (Nat.zero_le _) k j hj⟩:=by
 rw [a4.jc];dsimp only
 rw [if_pos hk,dif_neg hj1,if_pos hj2]
lemma xq {tm:FinTM2} (P:a4 tm)
  (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S)
  (hk:k=P.M.eK tm.k₀) (hj1:¬ j< P.inSyms.length)
  (hj2:¬ j< P.inSyms.length+P.Q):
  P.em k j hj=
   ⟨af P.M,d2 P.M none,
    P.aV 0 (Nat.zero_le _) k j hj⟩:=by
 rw [a4.jc];dsimp only
 rw [if_pos hk,dif_neg hj1,if_neg hj2]
lemma xr {tm:FinTM2} (P:a4 tm)
  (k:Fin P.M.nK) (j:ℕ) (hj:j< P.S) (hk:k≠P.M.eK tm.k₀):
  P.em k j hj=
   ⟨af P.M,d2 P.M none,
    P.aV 0 (Nat.zero_le _) k j hj⟩:=by
 rw [a4.jc];dsimp only
 rw [if_neg hk]
lemma zq:
  aa ea (id:Z9 Z4→ Z9 Z4) fun x↦
   ((((List.finRange M.nK).flatMap fun k↦
    (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j↦
     (vP ea M inL inR hinR isAcceptSym q pTime x).em k j.1 j.2).zipIdx 1).flatMap
    (c3 (dz M inR isAcceptSym))):=by
 let B:=dz M inR isAcceptSym
 have hn:aa ea ah (fun x↦(ea x).length):=
  jR ea
 have hQ:=k7 ea M inL inR hinR isAcceptSym q pTime
 have hS:=k8 ea M inL inR hinR isAcceptSym q pTime
 have hN0:=mV ea M inL inR hinR isAcceptSym q pTime
 refine (mS (m:=M.nK)
  (fun k x↦(((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j↦
   (vP ea M inL inR hinR isAcceptSym q pTime x).em k j.1 j.2).zipIdx
   (1+k.1*(vP ea M inL inR hinR isAcceptSym q pTime x).S)).flatMap (c3 B))
  fun k↦?_).of_eq fun x↦
  (n8 (n:=M.nK)
   (c:=(vP ea M inL inR hinR isAcceptSym q pTime x).S)
   (fun k:Fin M.nK↦(List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j↦
    (vP ea M inL inR hinR isAcceptSym q pTime x).em k j.1 j.2)
   (fun _↦by rw [List.length_map,List.length_finRange]) 1 (c3 B)).symm
 let eaJ:=aI ea ah
 have hx:aa eaJ ea Prod.fst:=k5
 have hj:aa eaJ ah Prod.snd:=la
 let cellWire (p:α×ℕ) (i:Fin (af M)):ℕ:=
  (vP ea M inL inR hinR isAcceptSym q pTime p.1).c7 0 k.1 p.2 i.1
 have hwCell (i:Fin (af M)):
   aa eaJ ah (fun p:α×ℕ↦cellWire p i):=
  (aG (au (ag M+af M))
   (aG (bp (aG (bp (au k.1) (hx.comp hS)) hj)
    (au (af M))) (au i.1))).of_eq fun ⟨x,j⟩↦by
     dsimp only [cellWire]
     rw [a4.kF];simp [vP];omega
 let auxSlot (p:α×ℕ):ℕ:=
  (vP ea M inL inR hinR isAcceptSym q pTime p.1).aZ+
   (1+k.1*(vP ea M inL inR hinR isAcceptSym q pTime p.1).S+p.2)*B
 have haux:aa eaJ ah auxSlot:=
  aG (hx.comp hN0)
   (bp (aG (aG (au 1) (bp (au k.1) (hx.comp hS))) hj) (au B))
 have hNone:=hC (d2 M none) (fun i p↦cellWire p i) auxSlot hwCell haux
 have hWit:=hC (ji M inR) (fun i p↦cellWire p i) auxSlot hwCell haux
 have hInputSym:aa eaJ (id:Z9 Z4→ Z9 Z4)
   (fun p:α×ℕ↦
    kO (fun c q0↦((ea q0.1).map (fun a↦decide (inL a=c))).getD q0.2 false)
     (fun c q0↦cM (ef (d2 M (some c)))
      (fun i↦cellWire q0 i) (auxSlot q0))
     M.C le_rfl p):=by
  refine r8 _ _ (fun c↦?_)
   (fun c↦hC (d2 M (some c)) (fun i p↦cellWire p i) auxSlot hwCell
    haux) M.C le_rfl
  have hmap:aa ea (id:Z9 Z4→ Z9 Z4)
    (fun x↦(ea x).map (fun a↦decide (inL a=c))):=
   ((lW (id:Z9 αΓ→ Z9 αΓ)).comp
    (nJ (fun a:αΓ↦decide (inL a=c)))).lf fun _↦rfl
  exact ((hx.comp hmap).bK hj).comp qs
 have hBody:=aa.ite (au (decide (k=M.eK tm.k₀)))
  (aa.ite (oY hj (hx.comp hn)) hInputSym
   (aa.ite (oY hj (aG (hx.comp hn) (hx.comp hQ))) hWit hNone))
  hNone
 refine (hS.kD hBody).of_eq fun x↦?_
 symm
 refine mu
  (fun j:Fin (vP ea M inL inR hinR isAcceptSym q pTime x).S↦
   (vP ea M inL inR hinR isAcceptSym q pTime x).em k j.1 j.2)
  (1+k.1*(vP ea M inL inR hinR isAcceptSym q pTime x).S) (c3 B) _ fun j hj_lt↦?_
 let P:=vP ea M inL inR hinR isAcceptSym q pTime x
 let kP:Fin P.M.nK:=⟨k.1,k.2⟩
 change c3 B (P.em kP j hj_lt,_)=_
 by_cases hk:k=M.eK tm.k₀
 ·have hk':kP=P.M.eK tm.k₀:=hk
  by_cases hj1:j<(ea x).length
  ·have hj1':j< P.inSyms.length:=by simp [P,vP,hj1]
   rw [xp P kP j hj_lt hk' hj1']
   dsimp only [c3,cellWire,auxSlot,Function.comp_apply]
   rw [if_pos (decide_eq_true hk),if_pos (decide_eq_true hj1)]
   symm
   refine (qU _ _ M.C le_rfl (x,j) (inL ((ea x)[j]'hj1)) (inL ((ea x)[j]'hj1)).2
    fun c'↦?_).trans ?_
   ·simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj1,eq_comm]
   ·have hsym:P.inSyms[j]'hj1'=inL ((ea x)[j]'hj1):=by simp [P,vP]
    rw [hsym]
    exact congrArg (fun w↦cM _ w _)
     (funext fun i↦(a4.jA P 0 (Nat.zero_le _) kP j hj_lt i).symm)
  ·have hj1':¬ (j< P.inSyms.length):=by simp [P,vP,hj1]
   by_cases hj2:j<(ea x).length+q.eval (ea x).length
   ·have hj2':j< P.inSyms.length+P.Q:=by simp [P,vP,hj2]
    rw [xt P kP j hj_lt hk' hj1' hj2']
    dsimp only [c3,cellWire,auxSlot,Function.comp_apply]
    have hnd1:¬ (decide (j<(ea x).length)=true):=by simp [hj1]
    have hd2:decide (j<(ea x).length+P.Q)=true:=by simp [P,vP,hj2]
    rw [if_pos (decide_eq_true hk),if_neg hnd1,if_pos hd2]
    exact congrArg (fun w↦cM _ w _)
     (funext fun i↦a4.jA P 0 (Nat.zero_le _) kP j hj_lt i)
   ·have hj2':¬ (j< P.inSyms.length+P.Q):=by simp [P,vP,hj2]
    rw [xq P kP j hj_lt hk' hj1' hj2']
    dsimp only [c3,cellWire,auxSlot,Function.comp_apply]
    have hnd1:¬ (decide (j<(ea x).length)=true):=by simp [hj1]
    have hnd2:¬ (decide (j<(ea x).length+P.Q)=true):=by simp [P,vP,hj2]
    rw [if_pos (decide_eq_true hk),if_neg hnd1,if_neg hnd2]
    exact congrArg (fun w↦cM _ w _)
     (funext fun i↦a4.jA P 0 (Nat.zero_le _) kP j hj_lt i)
 ·have hk':kP≠P.M.eK tm.k₀:=hk
  rw [xr P kP j hj_lt hk']
  dsimp only [c3,cellWire,auxSlot,Function.comp_apply]
  have hnd:¬ (decide (k=M.eK tm.k₀)=true):=by simp [hk]
  rw [if_neg hnd]
  exact congrArg (fun w↦cM _ w _)
   (funext fun i↦a4.jA P 0 (Nat.zero_le _) kP j hj_lt i)
def d6 (x:α):ℕ:=
 1+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S+
  ((vP ea M inL inR hinR isAcceptSym q pTime x).Q-1)
def ks (k:Fin M.nK) (q0:(α×ℕ)×ℕ)
  (i:Fin (ag M+4*af M)):ℕ:=
 let P:=vP ea M inL inR hinR isAcceptSym q pTime q0.1.1
 let t:=q0.1.2;let j:=q0.2
 let jRight:=if decide (j+1< P.S) then j+1 else j
 if i.1< ag M then P.eU t i.1
 else if i.1< ag M+af M then P.c7 t k.1 (j-1) (i.1-ag M)
 else if i.1< ag M+2*af M then
  P.c7 t k.1 j (i.1-(ag M+af M))
 else if i.1< ag M+3*af M then
  P.c7 t k.1 jRight (i.1-(ag M+2*af M))
 else P.c7 (t+1) k.1 j (i.1-(ag M+3*af M))
def ng (k:Fin M.nK) (p:α×ℕ) (j:ℕ):Z9 Z4:=
 let P:=vP ea M inL inR hinR isAcceptSym q pTime p.1
 let aux:=P.aZ+
  (d6 ea M inL inR hinR isAcceptSym q pTime p.1+
   p.2*(1+M.nK+M.nK*P.S)+1+M.nK+k.1*P.S+j)*
   dz M inR isAcceptSym
 let w:=fun i↦ks ea M inL inR hinR isAcceptSym q pTime k (p,j) i
 if decide (j=0) then
  if decide (j+1=P.S) then
   cM (ef (d1 M k true true)) w aux
  else cM (ef (d1 M k true false)) w aux
 else
  if decide (j+1=P.S) then
   cM (ef (d1 M k false true)) w aux
  else cM (ef (d1 M k false false)) w aux
lemma zu:
  aa (aI ea ah) (id:Z9 Z4→ Z9 Z4)
   (fun p:α×ℕ↦(List.finRange M.nK).flatMap fun k↦
    (List.range (vP ea M inL inR hinR isAcceptSym q pTime p.1).S).flatMap fun j↦
     ng ea M inL inR hinR isAcceptSym q pTime k p j):=by
 let B:=dz M inR isAcceptSym
 have hQ:=k7 ea M inL inR hinR isAcceptSym q pTime
 have hS:=k8 ea M inL inR hinR isAcceptSym q pTime
 have hRS:=mW ea M inL inR hinR isAcceptSym q pTime
 have hN0:=mV ea M inL inR hinR isAcceptSym q pTime
 have hs3:aa ea ah
   (d6 ea M inL inR hinR isAcceptSym q pTime):=
  aG (aG (au 1) (bp (au M.nK) hS)) (km hQ (au 1))
 have hStepLen:aa ea ah
   (fun x↦1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S):=
  aG (au (1+M.nK)) (bp (au M.nK) hS)
 let eaT:=aI ea ah
 have hxT:aa eaT ea Prod.fst:=k5
 have htT:aa eaT ah Prod.snd:=la
 have hSP:aa eaT ah
   (fun p:α×ℕ↦(vP ea M inL inR hinR isAcceptSym q pTime p.1).S):=
  (hxT.comp hS).of_eq fun _↦rfl
 have hSlotT:aa eaT ah
   (fun p:α×ℕ↦d6 ea M inL inR hinR isAcceptSym q pTime p.1+
    p.2*(1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime p.1).S)):=
  aG (hxT.comp hs3) (bp htT (hxT.comp hStepLen))
 let eaTJ:=aI eaT ah
 refine mS _ fun k↦?_
 have hCellBody:aa eaTJ (id:Z9 Z4→ Z9 Z4)
   (fun q0:(α×ℕ)×ℕ↦
    ng ea M inL inR hinR isAcceptSym q pTime k q0.1 q0.2):=by
  have hp:aa eaTJ eaT Prod.fst:=k5
  have hj:aa eaTJ ah Prod.snd:=la
  have hx':aa eaTJ ea (fun q0↦q0.1.1):=hp.comp hxT
  have ht':aa eaTJ ah (fun q0↦q0.1.2):=hp.comp htT
  have hS':aa eaTJ ah
    (fun q0↦(vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S):=hx'.comp hS
  have hRS':aa eaTJ ah
    (fun q0↦(vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).br):=hx'.comp hRS
  have hjR:aa eaTJ ah
    (fun q0:(α×ℕ)×ℕ↦
     if decide (q0.2+1<(vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S) then q0.2+1
     else q0.2):=
   aa.ite (oY (aG hj (au 1)) hS') (aG hj (au 1)) hj
  have hw (i:Fin (ag M+4*af M)):
    aa eaTJ ah
     (fun q0↦ks ea M inL inR hinR isAcceptSym q pTime k q0 i):=by
   dsimp only [ks]
   have mkCell (tF jF:(α×ℕ)×ℕ→ℕ)
     (htF:aa eaTJ ah tF)
     (hjF:aa eaTJ ah jF) (b:ℕ):
     aa eaTJ ah
      (fun q0↦
       (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).c7 (tF q0) k.1 (jF q0) b):=
    (aG (aG (bp htF hRS') (au (ag M+af M)))
     (aG (bp (aG (bp (au k.1) hS') hjF) (au (af M)))
      (au b))).of_eq fun _↦by
       rw [a4.kF]
       dsimp only [vP,fx]
       omega
   split_ifs
   ·exact (aG (bp ht' hRS') (au i.1)).of_eq fun _↦by
     rw [a4.jU]
   ·exact mkCell _ _ ht' (km hj (au 1)) _
   ·exact mkCell _ _ ht' hj _
   ·exact mkCell _ _ ht' hjR _
   ·exact mkCell _ _ (aG ht' (au 1)) hj _
  have haux:aa eaTJ ah
    (fun q0:(α×ℕ)×ℕ↦
     (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).aZ+
      (d6 ea M inL inR hinR isAcceptSym q pTime q0.1.1+
       q0.1.2*(1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S)+
       1+M.nK+k.1*(vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S+q0.2)*B):=
   aG (hx'.comp hN0)
    (bp (aG (aG (aG (aG (hp.comp hSlotT) (au 1)) (au M.nK))
     (bp (au k.1) hS')) hj) (au B))
  let encG (z l:Z4):=
   hC (d1 M k z l)
    (fun i q0↦ks ea M inL inR hinR isAcceptSym q pTime k q0 i) _ hw haux
  exact (aa.ite (oS hj (au 0))
   (aa.ite (oS (aG hj (au 1)) hS')
    (encG true true) (encG true false))
   (aa.ite (oS (aG hj (au 1)) hS')
    (encG false true) (encG false false))).of_eq fun ⟨p,j⟩↦by
     simp [ng,B]
 exact hSP.kD hCellBody
lemma zr:
  aa ea (id:Z9 Z4→ Z9 Z4) fun x↦
   ((((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).T).flatMap fun t↦
    (vP ea M inL inR hinR isAcceptSym q pTime x).fK t.1 t.2).zipIdx
    (d6 ea M inL inR hinR isAcceptSym q pTime x)).flatMap
    (c3 (dz M inR isAcceptSym))):=by
 let B:=dz M inR isAcceptSym
 have hQ:=k7 ea M inL inR hinR isAcceptSym q pTime
 have hT:=mU ea M inL inR hinR isAcceptSym q pTime
 have hS:=k8 ea M inL inR hinR isAcceptSym q pTime
 have hRS:=mW ea M inL inR hinR isAcceptSym q pTime
 have hN0:=mV ea M inL inR hinR isAcceptSym q pTime
 have hs3:aa ea ah
   (d6 ea M inL inR hinR isAcceptSym q pTime):=
  aG (aG (au 1) (bp (au M.nK) hS)) (km hQ (au 1))
 have hStepLen:aa ea ah
   (fun x↦1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S):=
  aG (au (1+M.nK)) (bp (au M.nK) hS)
 let eaT:=aI ea ah
 have hxT:aa eaT ea Prod.fst:=k5
 have htT:aa eaT ah Prod.snd:=la
 have hSlotT:aa eaT ah
   (fun p:α×ℕ↦d6 ea M inL inR hinR isAcceptSym q pTime p.1+
    p.2*(1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime p.1).S)):=
  aG (hxT.comp hs3) (bp htT (hxT.comp hStepLen))
 let wCtrlStepVal (p:α×ℕ) (i:Fin (2*ag M+af M)):ℕ:=
  let P:=vP ea M inL inR hinR isAcceptSym q pTime p.1
  if i.1< ag M then P.eU p.2 i.1
  else if i.1< ag M+af M then P.io p.2 (i.1-ag M)
  else P.eU (p.2+1) (i.1-(ag M+af M))
 have hwCtrlStep (i:Fin (2*ag M+af M)):
   aa eaT ah (fun p↦wCtrlStepVal p i):=by
  dsimp only [wCtrlStepVal]
  split_ifs
  ·exact (aG (bp htT (hxT.comp hRS)) (au i.1)).of_eq fun _↦by
    rw [a4.jU];rfl
  ·exact (aG (aG (bp htT (hxT.comp hRS)) (au (ag M)))
    (au (i.1-ag M))).of_eq fun _↦by
    rw [a4.re];rfl
  ·exact (aG (bp (aG htT (au 1)) (hxT.comp hRS))
    (au (i.1-(ag M+af M)))).of_eq fun _↦by
    rw [a4.jU];rfl
 have hCtrlPart:=hC (gP M) (fun i p↦wCtrlStepVal p i)
  (fun p↦(vP ea M inL inR hinR isAcceptSym q pTime p.1).aZ+
   (d6 ea M inL inR hinR isAcceptSym q pTime p.1+
    p.2*(1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime p.1).S))*B)
  hwCtrlStep (aG (hxT.comp hN0) (bp hSlotT (au B)))
 let wHeadVal (k:Fin M.nK) (p:α×ℕ) (i:Fin (ag M+2*af M)):ℕ:=
  let P:=vP ea M inL inR hinR isAcceptSym q pTime p.1
  if i.1< ag M then P.eU p.2 i.1
  else if i.1< ag M+af M then P.io p.2 (i.1-ag M)
  else P.c7 p.2 k.1 0 (i.1-(ag M+af M))
 have hHeadPart:aa eaT (id:Z9 Z4→ Z9 Z4)
   (fun p:α×ℕ↦(List.finRange M.nK).flatMap fun k↦
    cM (ef (e4 M k)) (fun i↦wHeadVal k p i)
     ((vP ea M inL inR hinR isAcceptSym q pTime p.1).aZ+
      (d6 ea M inL inR hinR isAcceptSym q pTime p.1+
       p.2*(1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime p.1).S)+
       1+k.1)*B)):=by
  refine mS _ fun k↦hC (e4 M k)
   (fun i p↦wHeadVal k p i) _ (fun i↦?_)
   (aG (hxT.comp hN0) (bp (aG (aG hSlotT (au 1)) (au k.1)) (au B)))
  dsimp only [wHeadVal]
  split_ifs
  ·exact (aG (bp htT (hxT.comp hRS)) (au i.1)).of_eq fun _↦by
    rw [a4.jU];rfl
  ·exact (aG (aG (bp htT (hxT.comp hRS)) (au (ag M)))
    (au (i.1-ag M))).of_eq fun _↦by
    rw [a4.re];rfl
  ·exact (aG (aG (bp htT (hxT.comp hRS))
    (au (ag M+af M)))
    (aG (bp (bp (au k.1) (hxT.comp hS)) (au (af M)))
     (au (i.1-(ag M+af M))))).of_eq fun _↦by
    rw [a4.kF];simp [vP];omega
 have hCellPart:=zu ea M inL inR hinR isAcceptSym q pTime
 refine (hT.kD (iD (iD hCtrlPart hHeadPart) hCellPart)).of_eq fun x↦?_
 symm
 have hstep_len:∀ t:Fin (vP ea M inL inR hinR isAcceptSym q pTime x).T,
   ((vP ea M inL inR hinR isAcceptSym q pTime x).fK t.1 t.2).length=
    1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S:=by
  intro t
  rw [a4.iL,List.cons_append,List.length_cons,List.length_append,
   List.length_map,List.length_finRange,
   je _ _ (vP ea M inL inR hinR isAcceptSym q pTime x).S (fun _ _↦by simp),
   List.length_finRange]
  simp only [vP,nm]
  omega
 refine wM
  (fun t:Fin (vP ea M inL inR hinR isAcceptSym q pTime x).T↦
   (vP ea M inL inR hinR isAcceptSym q pTime x).fK t.1 t.2) hstep_len
  (d6 ea M inL inR hinR isAcceptSym q pTime x) (c3 B) _ fun t ht↦?_
 have hsplit:(vP ea M inL inR hinR isAcceptSym q pTime x).fK t ht=
   [⟨2*ag M+af M,gP M,
    (vP ea M inL inR hinR isAcceptSym q pTime x).gd t ht⟩]++
   ((List.finRange M.nK).map fun k↦
    (⟨ag M+2*af M,e4 M k,
     (vP ea M inL inR hinR isAcceptSym q pTime x).gf t (Nat.le_of_lt ht) k⟩:
      cX (vP ea M inL inR hinR isAcceptSym q pTime x).aZ))++
   ((List.finRange M.nK).flatMap fun k↦
    (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j↦
     (⟨ag M+4*af M,d1 M k (j.1==0)
      (j.1+1==(vP ea M inL inR hinR isAcceptSym q pTime x).S),
      (vP ea M inL inR hinR isAcceptSym q pTime x).eQ t ht k j.1 j.2⟩:
       cX (vP ea M inL inR hinR isAcceptSym q pTime x).aZ)):=by
  rw [a4.iL];rfl
 rw [hsplit,jC,jC]
 simp only [List.length_append,List.length_singleton,List.length_map,List.length_finRange]
 congr 1
 ·congr 1
  ·simp only [List.zipIdx_singleton,List.flatMap_singleton,c3]
   congr 2;funext i
   refine (a4.B0 (vP ea M inL inR hinR isAcceptSym q pTime x)
    t ht i).trans ?_
   dsimp only [wCtrlStepVal,vP,fx]
   by_cases h1:i.1< ag M
   ·simp only [h1,↓reduceIte]
   ·simp only [h1,↓reduceIte]
    by_cases h2:i.1< ag M+af M<;>simp only [h2,↓reduceIte]
  ·have hhd:=mu
    (fun k:Fin M.nK↦(⟨ag M+2*af M,e4 M k,
     (vP ea M inL inR hinR isAcceptSym q pTime x).gf t (Nat.le_of_lt ht) k⟩:
      cX (vP ea M inL inR hinR isAcceptSym q pTime x).aZ))
    (d6 ea M inL inR hinR isAcceptSym q pTime x+
     t*(1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S)+1) (c3 B)
    (fun k↦if hk:k< M.nK then
     cM (ef (e4 M ⟨k,hk⟩))
      (fun i↦wHeadVal ⟨k,hk⟩ (x,t) i)
      ((vP ea M inL inR hinR isAcceptSym q pTime x).aZ+
       (d6 ea M inL inR hinR isAcceptSym q pTime x+
        t*(1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S)+
        1+k)*B) else [])
    fun k hk↦by
     simp only [hk,↓reduceDIte,c3]
     congr 2;funext i
     refine (a4.B2 (vP ea M inL inR hinR isAcceptSym q pTime x)
      t (Nat.le_of_lt ht) ⟨k,hk⟩ i).trans ?_
     dsimp only [wHeadVal,vP,fx]
     by_cases h1:i.1< ag M
     ·simp only [h1,↓reduceIte]
     ·simp only [h1,↓reduceIte]
      by_cases h2:i.1< ag M+af M<;>simp only [h2,↓reduceIte]
   rw [hhd]
   have hz:(List.finRange M.nK).zipIdx 0=(List.finRange M.nK).map fun k↦(k,k.1):=
    List.ext_getElem (by simp) fun i _ _↦by simp
   have hfin:(List.finRange M.nK).flatMap (fun k↦
     cM (ef (e4 M k)) (fun i↦wHeadVal k (x,t) i)
      ((vP ea M inL inR hinR isAcceptSym q pTime x).aZ+
       (d6 ea M inL inR hinR isAcceptSym q pTime x+
        t*(1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S)+
        1+k.1)*B))=
     (((List.finRange M.nK).map id).zipIdx 0).flatMap fun q0↦
      cM (ef (e4 M q0.1)) (fun i↦wHeadVal q0.1 (x,t) i)
       ((vP ea M inL inR hinR isAcceptSym q pTime x).aZ+
        (d6 ea M inL inR hinR isAcceptSym q pTime x+
         t*(1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S)+
         1+q0.1.1)*B):=by
    rw [List.map_id,hz,List.flatMap_map]
   rw [hfin]
   symm
   exact mu id 0 _ _ fun k hk↦by simp [hk]
 ·rw [n8 (n:=M.nK)
   (c:=(vP ea M inL inR hinR isAcceptSym q pTime x).S)
   (fun k:Fin M.nK↦
    (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j↦
     (⟨ag M+4*af M,d1 M k (j.1==0)
      (j.1+1==(vP ea M inL inR hinR isAcceptSym q pTime x).S),
      (vP ea M inL inR hinR isAcceptSym q pTime x).eQ t ht k j.1 j.2⟩:
       cX (vP ea M inL inR hinR isAcceptSym q pTime x).aZ))
   (fun _↦by rw [List.length_map,List.length_finRange])
   (d6 ea M inL inR hinR isAcceptSym q pTime x+
    t*(1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S)+(1+M.nK))
   (c3 B)]
  refine List.flatMap_congr fun k _↦?_
  refine mu
   (fun j:Fin (vP ea M inL inR hinR isAcceptSym q pTime x).S↦
    (⟨ag M+4*af M,d1 M k (j.1==0)
     (j.1+1==(vP ea M inL inR hinR isAcceptSym q pTime x).S),
     (vP ea M inL inR hinR isAcceptSym q pTime x).eQ t ht k j.1 j.2⟩:
      cX (vP ea M inL inR hinR isAcceptSym q pTime x).aZ))
   (d6 ea M inL inR hinR isAcceptSym q pTime x+
    t*(1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S)+
    (1+M.nK)+k.1*(vP ea M inL inR hinR isAcceptSym q pTime x).S)
   (c3 B) _ fun j hj↦?_
  dsimp only [c3,ng]
  have haux_eq:
    (vP ea M inL inR hinR isAcceptSym q pTime x).aZ+
     (d6 ea M inL inR hinR isAcceptSym q pTime x+
       t*(1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S)+
       (1+M.nK)+k.1*(vP ea M inL inR hinR isAcceptSym q pTime x).S+j)*B=
    (vP ea M inL inR hinR isAcceptSym q pTime x).aZ+
     (d6 ea M inL inR hinR isAcceptSym q pTime x+
       t*(1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S)+
       1+M.nK+k.1*(vP ea M inL inR hinR isAcceptSym q pTime x).S+j)*
      dz M inR isAcceptSym:=by
   dsimp only [B];congr 2;omega
  have hw_eq:
    (fun i↦(((vP ea M inL inR hinR isAcceptSym q pTime x).eQ t ht k j hj) i).1)=
    fun i↦ks ea M inL inR hinR isAcceptSym q pTime k ((x,t),j) i:=by
   funext i
   refine (a4.BY (vP ea M inL inR hinR isAcceptSym q pTime x)
    t ht k j hj i).trans ?_
   dsimp only [ks,vP,fx]
   by_cases hjr:j+1<(ea x).length+q.eval (ea x).length+
     M.maxDepth*pTime.eval ((ea x).length+q.eval (ea x).length)+1
   ·simp only [hjr,↓reduceIte,decide_true]
   ·simp only [hjr,↓reduceIte,decide_false,Bool.false_eq_true]
  have hc1:∀ (z l:Z4) (w1 w2:Fin (ag M+4*af M)→ℕ) (a1 a2:ℕ),
    w1=w2→ a1=a2→
    cM (ef (d1 M k z l)) w1 a1=
    cM (ef (d1 M k z l)) w2 a2:=by
   rintro z l w1 w2 a1 a2 rfl rfl;rfl
  by_cases hj0:j=0<;>
   by_cases hjS:j+1=(vP ea M inL inR hinR isAcceptSym q pTime x).S
  ·have hb0:(j==0)=true:=beq_iff_eq.mpr hj0
   have hbS:(j+1==(vP ea M inL inR hinR isAcceptSym q pTime x).S)=true:=
    beq_iff_eq.mpr hjS
   rw [hb0,hbS,if_pos (decide_eq_true hj0),if_pos (decide_eq_true hjS)]
   exact hc1 true true _ _ _ _ hw_eq haux_eq
  ·have hb0:(j==0)=true:=beq_iff_eq.mpr hj0
   have hbS:(j+1==(vP ea M inL inR hinR isAcceptSym q pTime x).S)=false:=
    beq_false_of_ne hjS
   have hnd:¬ (decide (j+1=(vP ea M inL inR hinR isAcceptSym q pTime x).S)=true):=
    fun h↦hjS (of_decide_eq_true h)
   rw [hb0,hbS,if_pos (decide_eq_true hj0),if_neg hnd]
   exact hc1 true false _ _ _ _ hw_eq haux_eq
  ·have hb0:(j==0)=false:=beq_false_of_ne hj0
   have hbS:(j+1==(vP ea M inL inR hinR isAcceptSym q pTime x).S)=true:=
    beq_iff_eq.mpr hjS
   have hnd0:¬ (decide (j=0)=true):=fun h↦hj0 (of_decide_eq_true h)
   rw [hb0,hbS,if_neg hnd0,if_pos (decide_eq_true hjS)]
   exact hc1 false true _ _ _ _ hw_eq haux_eq
  ·have hb0:(j==0)=false:=beq_false_of_ne hj0
   have hbS:(j+1==(vP ea M inL inR hinR isAcceptSym q pTime x).S)=false:=
    beq_false_of_ne hjS
   have hnd0:¬ (decide (j=0)=true):=fun h↦hj0 (of_decide_eq_true h)
   have hndS:¬ (decide (j+1=(vP ea M inL inR hinR isAcceptSym q pTime x).S)=true):=
    fun h↦hjS (of_decide_eq_true h)
   rw [hb0,hbS,if_neg hnd0,if_neg hndS]
   exact hc1 false false _ _ _ _ hw_eq haux_eq
lemma vD:
  aa ea bJ
   (fun x↦
    (fx ea M inL inR hinR isAcceptSym q pTime x).lq):=by
 let B:=dz M inR isAcceptSym
 have hn:aa ea ah (fun x↦(ea x).length):=
  jR ea
 have hQ:=k7 ea M inL inR hinR isAcceptSym q pTime
 have hT:=mU ea M inL inR hinR isAcceptSym q pTime
 have hS:=k8 ea M inL inR hinR isAcceptSym q pTime
 have hRS:=mW ea M inL inR hinR isAcceptSym q pTime
 have hN0:=mV ea M inL inR hinR isAcceptSym q pTime
 have hLenGs:aa ea ah
   (fun x↦(vP ea M inL inR hinR isAcceptSym q pTime x).hU.length):=
  (aG (aG (aG (aG (au 1) (bp (au M.nK) hS))
   (km hQ (au 1)))
   (bp hT (aG (au (1+M.nK)) (bp (au M.nK) hS)))) (au 1)).of_eq
   fun x↦(Bg (vP ea M inL inR hinR isAcceptSym q pTime x)).symm
 have hHeader:aa ea (id:Z9 Z4→ Z9 Z4)
   (fun x↦aR ((vP ea M inL inR hinR isAcceptSym q pTime x).aZ+
    (vP ea M inL inR hinR isAcceptSym q pTime x).hU.length*B)):=
  (aG hN0 (bp hLenGs (au B))).comp qp
 have hBlk0:aa ea (id:Z9 Z4→ Z9 Z4)
   (fun x↦cM (ef (g8 M))
    (fun i↦(vP ea M inL inR hinR isAcceptSym q pTime x).eU 0 i.1)
    ((vP ea M inL inR hinR isAcceptSym q pTime x).aZ+0*B)):=
  hC (g8 M)
   (fun i x↦(vP ea M inL inR hinR isAcceptSym q pTime x).eU 0 i.1) _
   (fun i↦(au i.1).of_eq fun _↦by simp [a4.jU])
   (hN0.of_eq fun _↦by simp)
 have hBlk1:=zq ea M inL inR hinR isAcceptSym q pTime
 have hBlk2:aa ea (id:Z9 Z4→ Z9 Z4) fun x↦
   ((((List.finRange ((vP ea M inL inR hinR isAcceptSym q pTime x).Q-1)).pmap
    (fun r hr↦(vP ea M inL inR hinR isAcceptSym q pTime x).jB r.1 hr)
    fun r _↦by have:=r.2;omega).zipIdx
    (1+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S)).flatMap (c3 B)):=by
  let eaR:=aI ea ah
  have hxR:aa eaR ea Prod.fst:=k5
  have hrR:aa eaR ah Prod.snd:=la
  let wWB (p:α×ℕ) (i:Fin (af M+af M)):ℕ:=
   let P:=vP ea M inL inR hinR isAcceptSym q pTime p.1
   if i.1< af M then P.c7 0 (M.eK tm.k₀).1 ((ea p.1).length+p.2) i.1
   else P.c7 0 (M.eK tm.k₀).1 ((ea p.1).length+(p.2+1)) (i.1-af M)
  have hwWB (i:Fin (af M+af M)):
    aa eaR ah (fun p↦wWB p i):=by
   dsimp only [wWB]
   have mkC (jF:α×ℕ→ℕ) (hjF:aa eaR ah jF) (b:ℕ):
     aa eaR ah
      (fun p↦(vP ea M inL inR hinR isAcceptSym q pTime p.1).c7 0 (M.eK tm.k₀).1
       (jF p) b):=
    (aG (au (ag M+af M))
     (aG (bp (aG (bp (au (M.eK tm.k₀).1) (hxR.comp hS)) hjF)
      (au (af M))) (au b))).of_eq fun _↦by
     rw [a4.kF];simp [vP];omega
   split_ifs
   ·exact mkC _ (aG (hxR.comp hn) hrR) i.1
   ·exact mkC _ (aG (hxR.comp hn) (aG hrR (au 1))) (i.1-af M)
  have hauxWB:aa eaR ah
    (fun p:α×ℕ↦(vP ea M inL inR hinR isAcceptSym q pTime p.1).aZ+
     (1+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime p.1).S+p.2)*B):=
   aG (hxR.comp hN0)
    (bp (aG (aG (au 1) (bp (au M.nK) (hxR.comp hS))) hrR) (au B))
  refine ((km hQ (au 1)).kD
   (hC (jh M) (fun i p↦wWB p i) _ hwWB hauxWB)).of_eq fun x↦?_
  symm
  refine zh
   (fun r hr↦(vP ea M inL inR hinR isAcceptSym q pTime x).jB r.1 hr)
   (fun r _↦by have:=r.2;omega)
   (1+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S) (c3 B) _ fun r hr↦?_
  dsimp only [c3];rw [a4.pL];dsimp only
  congr 2;funext i
  rw [a4.pT]
  dsimp only [wWB]
  by_cases hi:i.1< af M
  ·have hi':i.1< af (vP ea M inL inR hinR isAcceptSym q pTime x).M:=hi
   rw [dif_pos hi',if_pos hi]
   refine (a4.jA (vP ea M inL inR hinR isAcceptSym q pTime x)
    0 (Nat.zero_le _) _ _ _ _).trans ?_
   simp only [vP,nm,tE,List.length_map];rfl
  ·have hi':¬ (i.1< af (vP ea M inL inR hinR isAcceptSym q pTime x).M):=hi
   rw [dif_neg hi',if_neg hi]
   refine (a4.jA (vP ea M inL inR hinR isAcceptSym q pTime x)
    0 (Nat.zero_le _) _ _ _ _).trans ?_
   simp only [vP,nm,tE,List.length_map];rfl
 have hBlk3:=zr ea M inL inR hinR isAcceptSym q pTime
 let s4 (x:α):=
  let P:=vP ea M inL inR hinR isAcceptSym q pTime x
  1+M.nK*P.S+(P.Q-1)+P.T*(1+M.nK+M.nK*P.S)
 have hs4:aa ea ah s4:=
  aG (aG (aG (au 1) (bp (au M.nK) hS)) (km hQ (au 1)))
   (bp hT (aG (au (1+M.nK)) (bp (au M.nK) hS)))
 let wAcc (x:α) (i:Fin (ag M+af M)):ℕ:=
  let P:=vP ea M inL inR hinR isAcceptSym q pTime x
  if i.1< ag M then P.eU P.T i.1
  else P.c7 P.T (M.eK tm.k₁).1 0 (i.1-ag M)
 have hBlk4:aa ea (id:Z9 Z4→ Z9 Z4)
   (fun x↦cM (ef (gO M isAcceptSym))
    (wAcc x) ((vP ea M inL inR hinR isAcceptSym q pTime x).aZ+s4 x*B)):=by
  refine hC (gO M isAcceptSym)
   (fun i x↦wAcc x i) _ (fun i↦?_) (aG hN0 (bp hs4 (au B)))
  dsimp only [wAcc]
  split_ifs
  ·exact (aG (bp hT hRS) (au i.1)).of_eq fun _↦by
    rw [a4.jU]
  ·exact (aG (aG (bp hT hRS) (au (ag M+af M)))
    (aG (bp (bp (au (M.eK tm.k₁).1) hS) (au (af M)))
     (au (i.1-ag M)))).of_eq fun _↦by
    rw [a4.kF];simp [vP];omega
 have hAll:=iD hHeader (iD (iD (iD (iD hBlk0 hBlk1) hBlk2) hBlk3) hBlk4)
 refine hAll.rY fun x↦?_
 change bJ (vP ea M inL inR hinR isAcceptSym q pTime x).lq=_
 rw [a4.tq,wp]
 congr 1
 have hslot_fn:(fun p:cX (vP ea M inL inR hinR isAcceptSym q pTime x).aZ×ℕ↦
   cM (bo p.1.2.1).1 (fun i↦(p.1.2.2 i).1)
    ((vP ea M inL inR hinR isAcceptSym q pTime x).aZ+
     p.2*dz (vP ea M inL inR hinR isAcceptSym q pTime x).M
      (vP ea M inL inR hinR isAcceptSym q pTime x).inR
      (vP ea M inL inR hinR isAcceptSym q pTime x).isAcceptSym))=c3 B:=by
  funext p;dsimp only [c3];rw [vi];rfl
 rw [hslot_fn,a4.iM,jC,jC,
  jC,jC]
 have hcell_len:((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).M.nK).flatMap
   fun k↦(List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j↦
    (vP ea M inL inR hinR isAcceptSym q pTime x).em k j.1 j.2).length=
   M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S:=by
  rw [je _ _ (vP ea M inL inR hinR isAcceptSym q pTime x).S (fun _ _↦by simp),
   List.length_finRange];rfl
 have hstep_len:((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).T).flatMap fun t↦
   (vP ea M inL inR hinR isAcceptSym q pTime x).fK t.1 t.2).length=
   (vP ea M inL inR hinR isAcceptSym q pTime x).T*
    (1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S):=by
  refine (je _ _
   (1+M.nK+M.nK*(vP ea M inL inR hinR isAcceptSym q pTime x).S) fun t _↦?_).trans
   (by rw [List.length_finRange])
  rw [a4.iL,List.cons_append,List.length_cons,List.length_append,
   List.length_map,List.length_finRange,
   je _ _ (vP ea M inL inR hinR isAcceptSym q pTime x).S (fun _ _↦by simp),
   List.length_finRange]
  simp only [vP,nm]
  omega
 simp only [List.length_append,List.length_singleton,hcell_len,List.length_pmap,
  List.length_finRange,hstep_len,Nat.zero_add]
 congr 1
 ·congr 1
  ·congr 1
   simp only [List.zipIdx_singleton,List.flatMap_singleton,c3]
   congr 2
 ·simp only [List.zipIdx_singleton,List.flatMap_singleton,c3]
  congr 2
  funext i
  rw [a4.pT]
  dsimp only [wAcc]
  by_cases hi:i.1< ag M
  ·have hi':i.1< ag (vP ea M inL inR hinR isAcceptSym q pTime x).M:=hi
   rw [dif_pos hi',if_pos hi]
   exact a4.B1 (vP ea M inL inR hinR isAcceptSym q pTime x)
    (vP ea M inL inR hinR isAcceptSym q pTime x).T le_rfl ⟨i.1,hi'⟩
  ·have hi':¬ (i.1< ag (vP ea M inL inR hinR isAcceptSym q pTime x).M):=hi
   rw [dif_neg hi',if_neg hi]
   exact a4.jA (vP ea M inL inR hinR isAcceptSym q pTime x)
    (vP ea M inL inR hinR isAcceptSym q pTime x).T le_rfl _ 0 _ _
end TableauPolyTime
end Computability
end
end PLM51
section PLM54
section
namespace Computability
open Turing StateTransition
lemma zp {α αΓ:Type} [Finite αΓ]
  {ea:α→ Z9 αΓ} {L:Set α} (hL:InNP ea L):
  iX ea bJ L pE:=by
 rcases xj.mp hL with ⟨q,V,hVP,hVL⟩
 rcases kK.mp hVP with ⟨MV⟩
 let M:bB MV.tm:=u7 MV.tm
 let inL:αΓ→ Fin M.C:=fun a↦M.inSym (MV.inputAlphabet.symm (.inl a))
 let inR:Z4→ Fin M.C:=fun b↦M.inSym (MV.inputAlphabet.symm (.inr b))
 have hinR:Function.Injective inR:=
  M.inSym_injective.comp (MV.inputAlphabet.symm.injective.comp Sum.inr_injective)
 let isAcceptSym:Fin M.C→ Z4:=fun c↦
  match M.ev MV.tm.k₁ c with
  | some s=>MV.outputAlphabet s
  | none=>false
 let f:α→ bf:=fun x↦
  (fx ea M inL inR hinR isAcceptSym q MV.time x).lq
 refine zo.mpr
  ⟨f,vD ea M inL inR hinR isAcceptSym q MV.time,?_⟩
 have hrun:∀ (x:α) (w:Z9 Z4),w.length≤ q.eval (ea x).length→
   let initCfg:dK (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C):=
    (some M.pcMain,M.vInit,
     fun k↦if k=M.eK MV.tm.k₀ then (ea x).map inL++w.map inR else [])
   let res:=
    (bw M.ao)^[M.maxDepth*MV.time.eval ((ea x).length+q.eval (ea x).length)]
     initCfg
   res.1=none∧∃ sym,(res.2.2 (M.eK MV.tm.k₁)).head?=some sym∧
    (isAcceptSym sym=true↔V (x,w)=true):=by
  intro x w hw initCfg res
  have hlen_le:
    (aI ea id (x,w)).length≤(ea x).length+q.eval (ea x).length:=by
   simp only [nZ,id_eq,List.length_append,List.length_map]
   omega
  have hout_t:Z8 MV.tm
    ((aI ea id (x,w)).map MV.inputAlphabet.invFun)
    (some ((encodeBool (V (x,w))).map MV.outputAlphabet.invFun))
    (MV.time.eval ((ea x).length+q.eval (ea x).length)):=
   (MV.outputsFun (x,w)).mono (MV.time.yu hlen_le)
  have hmap:((aI ea id (x,w)).map MV.inputAlphabet.invFun).map M.inSym=
    (ea x).map inL++w.map inR:=by
   rw [nZ,id_eq,List.map_append,List.map_append,List.map_map,
    List.map_map,List.map_map,List.map_map]
   simp [inL,inR,Function.comp_def]
  let initCfg0:dK (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C):=
   (some M.pcMain,M.vInit,fun k↦if k=M.eK MV.tm.k₀ then
    ((aI ea id (x,w)).map MV.inputAlphabet.invFun).map M.inSym else [])
  let res0:=
   (bw M.ao)^[M.maxDepth*MV.time.eval ((ea x).length+q.eval (ea x).length)]
    initCfg0
  have hsim:res0.1=none∧(res0.2.2 (M.eK MV.tm.k₁)).head?.bind (M.ev MV.tm.k₁)=
    ((encodeBool (V (x,w))).map MV.outputAlphabet.invFun).head?:=
   M.simulate_outputsInTime hout_t
  have hout_head:((encodeBool (V (x,w))).map MV.outputAlphabet.invFun).head?=
    some (MV.outputAlphabet.invFun (V (x,w))):=by
   simp [encodeBool]
  rw [hout_head] at hsim
  have hres_eq:res0=res:=by
   have hm1:initCfg0=initCfg:=by
    dsimp only [initCfg0,initCfg];rw [hmap]
   dsimp only [res0,res];rw [hm1]
  rw [hres_eq] at hsim
  rcases hhead:(res.2.2 (M.eK MV.tm.k₁)).head? with _ | sym
  ·have hs:=hsim.2;rw [hhead] at hs;cases hs
  ·have hs:M.ev MV.tm.k₁ sym=some (MV.outputAlphabet.invFun (V (x,w))):=by
    have hs0:=hsim.2;rw [hhead] at hs0;exact hs0
   refine ⟨hsim.1,sym,rfl,?_⟩
   dsimp only [isAcceptSym]
   rw [hs]
   simp [Equiv.apply_symm_apply]
 intro x
 rw [hVL x,rH]
 dsimp only [f]
 rw [a4.Bh]
 constructor
 ·rintro ⟨w,hw,hV⟩
  obtain ⟨hpc,sym,hhd,hacc⟩:=hrun x w hw
  exact ⟨w,hw,hpc,sym,hhd,hacc.mpr hV⟩
 ·rintro ⟨w,hw,hpc,sym,hhd,hacc⟩
  obtain ⟨_,sym',hhd',hacc'⟩:=hrun x w hw
  have hsym:sym=sym':=Option.some.inj (hhd.symm.trans hhd')
  exact ⟨w,hw,hacc'.mp (hsym ▸ hacc)⟩
end Computability
end
end PLM54
namespace be
open Computability Turing
section Comb
variable {α β αΓ βΓ:Type} {ea:α→ Z9 αΓ} {eb:β→ Z9 βΓ}
lemma zG [Finite αΓ] [Finite βΓ]:
  aa (aI ea eb) ea Prod.fst:=fk ea eb
lemma zK [Finite αΓ] [Finite βΓ]:
  aa (aI ea eb) eb Prod.snd:=fl ea eb
lemma dA [Finite αΓ] [Finite βΓ] (b:β):
  aa ea eb (fun _=>b):=i9 ea eb b
lemma f4 {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea ah (fun x=>f x+g x):=
 (hf.bK hg).comp lU
lemma m0 {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea ah (fun x=>f x*g x):=
 (hf.bK hg).comp lY
lemma zL {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea ah (fun x=>f x-g x):=
 (hf.bK hg).comp nL
lemma su {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea ah (fun x=>f x/g x):=
 (hf.bK hg).comp qo
lemma sw {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea ah (fun x=>f x%g x):=
 (hf.bK hg).comp vA
lemma zH {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea encodeBool (fun x=>decide (f x< g x)):=
 (hf.bK hg).comp qu
lemma iH {f g:α→ℕ} (hf:aa ea ah f)
  (hg:aa ea ah g):
  aa ea encodeBool (fun x=>decide (f x=g x)):=
 (hf.bK hg).comp lV
end Comb
section Leq
variable {α αΓ:Type} [Finite αΓ] {ea:α→ Z9 αΓ}
end Leq
end be
namespace be
open Computability Turing
lemma zt {α β:Type} {ea:α→ Z9 Z4} {eb:β→ Z9 Z4} {f:α→β}
  (h:aa ea eb f):OMA.S_mo_267038.PolyTime ea eb f:=by
 obtain ⟨M⟩:=h
 exact ae.FiniteAlphabet.sh.mpr ⟨M⟩
lemma v2 {α β:Type} {ea:α→ Z9 Z4} {eb:β→ Z9 Z4} {f:α→β}
  (h:OMA.S_mo_267038.PolyTime ea eb f):aa ea eb f:=
 let ⟨M,_⟩:=h;⟨M⟩
end be
namespace be
open Computability Turing
lemma vX:
  aa (aI (id:Z9 Z4→ Z9 Z4) (id:Z9 Z4→ Z9 Z4))
   OMA.S_mo_267038.encodePair id:=by
 have h1:aa (aI (id:Z9 Z4→ Z9 Z4) (id:Z9 Z4→ Z9 Z4))
   (id:Z9 Z4→ Z9 Z4) Prod.fst:=fk _ _
 have h2:aa (aI (id:Z9 Z4→ Z9 Z4) (id:Z9 Z4→ Z9 Z4))
   (id:Z9 Z4→ Z9 Z4) Prod.snd:=fl _ _
 have hlen:aa (aI (id:Z9 Z4→ Z9 Z4) (id:Z9 Z4→ Z9 Z4))
   ah (fun p:Z9 Z4×Z9 Z4=>p.1.length):=
  h1.comp (jR (id:Z9 Z4→ Z9 Z4))
 have hrep:=PaperLib.Computability.sg hlen
  (i9 _ encodeBool true)
 have hf:=PaperLib.Computability.jq
  (PaperLib.Computability.jq
   (PaperLib.Computability.jq hrep
    (i9 _ (id:Z9 Z4→ Z9 Z4) [false])) h1) h2
 exact hf.rY fun p=>rfl
lemma xk {P:Z9 Z4→ Prop} (h:OMA.S_mo_267038.InNP P):
  Computability.InNP (id:Z9 Z4→ Z9 Z4) {x | P x}:=by
 obtain ⟨bound,verify,hV,hiff⟩:=h
 refine ⟨bound,verify,?_,fun x=>hiff x⟩
 have hV':aa OMA.S_mo_267038.encodePair encodeBool verify:=v2 hV
 exact (vX.comp hV').of_eq fun p=>rfl
lemma yG {L:Z9 Z4→ Prop}
  (h:iX bJ (id:Z9 Z4→ Z9 Z4) pE
   {x | L x}):OMA.S_mo_267038.NPHard L:=by
 intro P hP
 obtain ⟨f,hf,hfL⟩:=(zp (xk hP)).trans h
 exact ⟨f,zt hf,fun x=>hfL x⟩
end be
namespace be
structure ky where
 numVars:ℕ
 ak:Z9 (Fin numVars×Fin numVars×Fin numVars)
def ky.lD (Φ:ky):Prop:=
 ∃ τ:Fin Φ.numVars→ Z4,∀ c∈Φ.ak,¬ (τ c.1=τ c.2.1∧τ c.2.1=τ c.2.2)
section Ring
variable (Φ:ky)
abbrev nc:ℕ:=Φ.ak.length
end Ring
end be
namespace be
structure S3 where
 numVars:ℕ
 ak:Z9 ((Fin numVars×Z4)×(Fin numVars×Z4)×(Fin numVars×Z4))
def S3.lI (F:S3):Prop:=
 ∃ τ:Fin F.numVars→ Z4,∀ c∈F.ak,τ c.1.1=c.1.2∨τ c.2.1.1=c.2.1.2∨τ c.2.2.1=c.2.2.2
section
variable (F:S3)
abbrev nv:ℕ:=2*F.numVars+2*F.ak.length+1
def mP (x:Fin F.numVars):Fin (nv F):=⟨x.val,by unfold nv;omega⟩
def vN (x:Fin F.numVars):Fin (nv F):=⟨F.numVars+x.val,by unfold nv;omega⟩
def vY (j:Fin F.ak.length):Fin (nv F):=⟨2*F.numVars+j.val,by unfold nv;omega⟩
def dJ (j:Fin F.ak.length):Fin (nv F):=⟨2*F.numVars+F.ak.length+j.val,by unfold nv;omega⟩
def vZ:Fin (nv F):=⟨2*F.numVars+2*F.ak.length,by unfold nv;omega⟩
def vL (l:Fin F.numVars×Z4):Fin (nv F):=if l.2 then mP F l.1 else vN F l.1
def eT (j:Fin F.ak.length):Z9 (Fin (nv F)×Fin (nv F)×Fin (nv F)):=
 [(vL F (F.ak.get j).1,vL F (F.ak.get j).2.1,vY F j),
  (dJ F j,vL F (F.ak.get j).2.2,vZ F),(vY F j,dJ F j,dJ F j)]
def dW:ky where
 numVars:=nv F
 ak:=(List.finRange F.numVars).map (fun x=>(mP F x,vN F x,vN F x))++
  (List.finRange F.ak.length).flatMap (eT F)
end
lemma yx {a b c:Z4}:¬ ((!a)=(!b)∧(!b)=(!c))↔¬ (a=b∧b=c):=by
 cases a<;>cases b<;>cases c<;>decide
lemma oI (F:S3) (j:Fin F.ak.length) {c} (hc:c∈eT F j):c∈(dW F).ak:=
 List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,hc⟩)
lemma mem_cons (F:S3) (x:Fin F.numVars):(mP F x,vN F x,vN F x)∈(dW F).ak:=
 List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_finRange x,rfl⟩)
lemma By (F:S3) (h:(dW F).lD):F.lI:=by
 obtain ⟨σ0,hσ0⟩:=h
 obtain ⟨σ,hσ,hz⟩:∃ σ:Fin (nv F)→ Z4,
   (∀ c∈(dW F).ak,¬ (σ c.1=σ c.2.1∧σ c.2.1=σ c.2.2))∧σ (vZ F)=false:=by
  by_cases hz:σ0 (vZ F)=false
  ·exact ⟨σ0,hσ0,hz⟩
  ·exact ⟨fun v=>!σ0 v,fun c hc=>yx.mpr (hσ0 c hc),by simpa using hz⟩
 have hN:∀ x,σ (vN F x)=!σ (mP F x):=by
  intro x
  have:=hσ _ (mem_cons F x)
  revert this;cases σ (mP F x)<;>cases σ (vN F x)<;>simp
 have hL:∀ l:Fin F.numVars×Z4,σ (vL F l)=(σ (mP F l.1)==l.2):=by
  rintro ⟨x,s⟩
  cases s<;>simp [vL,hN]
 refine ⟨fun x=>σ (mP F x),fun c hc=>?_⟩
 obtain ⟨j,rfl⟩:=List.mem_iff_get.mp hc
 have h1:=hσ _ (oI F j
  (c:=(vL F (F.ak.get j).1,vL F (F.ak.get j).2.1,vY F j)) (by simp [eT]))
 have h2:=hσ _ (oI F j (c:=(dJ F j,vL F (F.ak.get j).2.2,vZ F)) (by simp [eT]))
 have h3:=hσ _ (oI F j (c:=(vY F j,dJ F j,dJ F j)) (by simp [eT]))
 simp only [hL,hz] at h1 h2 h3
 show σ (mP F _)=_∨σ (mP F _)=_∨σ (mP F _)=_
 revert h1 h2 h3
 cases σ (mP F (F.ak.get j).1.1)<;>cases (F.ak.get j).1.2<;>
  cases σ (mP F (F.ak.get j).2.1.1)<;>cases (F.ak.get j).2.1.2<;>
  cases σ (mP F (F.ak.get j).2.2.1)<;>cases (F.ak.get j).2.2.2<;>
  cases σ (vY F j)<;>cases σ (dJ F j)<;>simp
def gx (F:S3) (τ:Fin F.numVars→ Z4) (v:ℕ):Z4:=
 if h:v< F.numVars then τ ⟨v,h⟩
 else if h2:v<2*F.numVars then !τ ⟨v-F.numVars,by omega⟩
 else if h3:v<2*F.numVars+F.ak.length then
  !((τ (F.ak.get ⟨v-2*F.numVars,by omega⟩).1.1==(F.ak.get ⟨v-2*F.numVars,by omega⟩).1.2)||
   (τ (F.ak.get ⟨v-2*F.numVars,by omega⟩).2.1.1==(F.ak.get ⟨v-2*F.numVars,by omega⟩).2.1.2))
 else if h4:v<2*F.numVars+2*F.ak.length then
  ((τ (F.ak.get ⟨v-2*F.numVars-F.ak.length,by omega⟩).1.1==
    (F.ak.get ⟨v-2*F.numVars-F.ak.length,by omega⟩).1.2)||
   (τ (F.ak.get ⟨v-2*F.numVars-F.ak.length,by omega⟩).2.1.1==
    (F.ak.get ⟨v-2*F.numVars-F.ak.length,by omega⟩).2.1.2))
 else false
def df (F:S3) (τ:Fin F.numVars→ Z4) (v:Fin (nv F)):Z4:=gx F τ v.val
lemma Bw (F:S3) (h:F.lI):(dW F).lD:=by
 obtain ⟨τ,hτ⟩:=h
 have sP:∀ x,df F τ (mP F x)=τ x:=by
  intro x
  show gx F τ x.val=_
  rw [gx,dif_pos x.isLt]
 have sN:∀ x,df F τ (vN F x)=!τ x:=by
  intro x
  have hx:=x.isLt
  show gx F τ (F.numVars+x.val)=_
  rw [gx,dif_neg (by omega),dif_pos (by omega)]
  congr 2
  ext;simp
 have sL:∀ l:Fin F.numVars×Z4,df F τ (vL F l)=(τ l.1==l.2):=by
  rintro ⟨x,b⟩
  cases b<;>simp [vL,sP,sN]
 have sY:∀ j:Fin F.ak.length,df F τ (vY F j)=
   !((τ (F.ak.get j).1.1==(F.ak.get j).1.2)||(τ (F.ak.get j).2.1.1==(F.ak.get j).2.1.2)):=by
  intro j
  have hj:=j.isLt
  show gx F τ (2*F.numVars+j.val)=_
  rw [gx,dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
  have:(⟨2*F.numVars+j.val-2*F.numVars,by omega⟩:Fin F.ak.length)=j:=by ext;simp
  rw [this]
 have sY':∀ j:Fin F.ak.length,df F τ (dJ F j)=
   ((τ (F.ak.get j).1.1==(F.ak.get j).1.2)||(τ (F.ak.get j).2.1.1==(F.ak.get j).2.1.2)):=by
  intro j
  have hj:=j.isLt
  show gx F τ (2*F.numVars+F.ak.length+j.val)=_
  rw [gx,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
  have:(⟨2*F.numVars+F.ak.length+j.val-2*F.numVars-F.ak.length,by omega⟩:
    Fin F.ak.length)=j:=by ext;simp only;omega
  rw [this]
 have sZ:df F τ (vZ F)=false:=by
  show gx F τ (2*F.numVars+2*F.ak.length)=_
  rw [gx,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
 refine ⟨df F τ,fun c hc=>?_⟩
 rcases List.mem_append.mp hc with hc | hc
 ·obtain ⟨x,-,rfl⟩:=List.mem_map.mp hc
  show ¬ (df F τ (mP F x)=df F τ (vN F x)∧df F τ (vN F x)=df F τ (vN F x))
  rw [sP,sN]
  cases τ x<;>simp
 ·obtain ⟨j,-,hj⟩:=List.mem_flatMap.mp hc
  have hsat:=hτ _ (List.get_mem F.ak j)
  have hj':c=(vL F (F.ak.get j).1,vL F (F.ak.get j).2.1,vY F j)∨
    c=(dJ F j,vL F (F.ak.get j).2.2,vZ F)∨c=(vY F j,dJ F j,dJ F j):=by
   unfold eT at hj
   rcases List.mem_cons.mp hj with h | hj
   ·exact Or.inl h
   rcases List.mem_cons.mp hj with h | hj
   ·exact Or.inr (Or.inl h)
   exact Or.inr (Or.inr (List.mem_singleton.mp hj))
  rcases hj' with rfl | rfl | rfl
  ·show ¬ (df F τ (vL F _)=df F τ (vL F _)∧df F τ (vL F _)=df F τ (vY F j))
   rw [sL,sL,sY]
   cases τ (F.ak.get j).1.1<;>cases (F.ak.get j).1.2<;>
    cases τ (F.ak.get j).2.1.1<;>cases (F.ak.get j).2.1.2<;>simp
  ·show ¬ (df F τ (dJ F j)=df F τ (vL F _)∧df F τ (vL F _)=df F τ (vZ F))
   rw [sL,sY',sZ]
   revert hsat
   cases τ (F.ak.get j).1.1<;>cases (F.ak.get j).1.2<;>
    cases τ (F.ak.get j).2.1.1<;>cases (F.ak.get j).2.1.2<;>
    cases τ (F.ak.get j).2.2.1<;>cases (F.ak.get j).2.2.2<;>simp
  ·show ¬ (df F τ (vY F j)=df F τ (dJ F j)∧df F τ (dJ F j)=df F τ (dJ F j))
   rw [sY,sY']
   cases (τ (F.ak.get j).1.1==(F.ak.get j).1.2)<;>
    cases (τ (F.ak.get j).2.1.1==(F.ak.get j).2.1.2)<;>simp
lemma Bx (F:S3):(dW F).lD↔F.lI:=⟨By F,Bw F⟩
end be
namespace be
open Computability Turing
def bt (F:bf):S3:=⟨F.numVars,F.ak⟩
def lv (F:bf) (p:Z4) (v:ℕ):ℕ:=if p then v else F.numVars+v
def iP (F:bf) (o:ℕ):ℕ:=
 if decide (o/3< F.numVars) then
  (if decide (o%3=0) then o/3 else F.numVars+o/3)
 else if decide ((o/3-F.numVars)%3=0) then
  (if decide (o%3=0) then
   lv F (i3 F ((o/3-F.numVars)/3)) (jM F ((o/3-F.numVars)/3))
   else if decide (o%3=1) then
   lv F (i4 F ((o/3-F.numVars)/3)) (jN F ((o/3-F.numVars)/3))
   else 2*F.numVars+(o/3-F.numVars)/3)
 else if decide ((o/3-F.numVars)%3=1) then
  (if decide (o%3=0) then 2*F.numVars+F.ak.length+(o/3-F.numVars)/3
   else if decide (o%3=1) then
   lv F (i5 F ((o/3-F.numVars)/3)) (jO F ((o/3-F.numVars)/3))
   else 2*F.numVars+2*F.ak.length)
 else
  (if decide (o%3=0) then 2*F.numVars+(o/3-F.numVars)/3
   else 2*F.numVars+F.ak.length+(o/3-F.numVars)/3)
end be
namespace be
open Computability Turing
lemma Bz (F:bf):F.iU↔(bt F).lI:=Iff.rfl
lemma rT (G:S3):nc (dW G)=G.numVars+3*G.ak.length:=by
 have h3:∀ j,(eT G j).length=3:=fun j=>rfl
 simp only [nc,dW,List.length_append,List.length_map,List.length_finRange,List.length_flatMap,h3,
  List.map_const',List.sum_replicate,smul_eq_mul]
 ring
lemma getElem?_flatMap3 {β γ:Type} (f:β→ Z9 γ) (hf:∀ b,(f b).length=3):
  ∀ (L:Z9 β) (d:ℕ),(L.flatMap f)[d]?=(L[d/3]?).bind (fun b=>(f b)[d%3]?)
 | [],d=>by simp
 | b::L,d=>by
  rw [List.flatMap_cons]
  by_cases hd:d<3
  ·rw [List.getElem?_append_left (by rw [hf];exact hd)]
   have h1:d/3=0:=by omega
   have h2:d%3=d:=by omega
   simp [h1,h2]
  ·rw [List.getElem?_append_right (by rw [hf];omega),hf,getElem?_flatMap3 f hf L (d-3)]
   have h1:d/3=(d-3)/3+1:=by omega
   have h2:d%3=(d-3)%3:=by omega
   rw [h1,h2,List.getElem?_cons_succ]
section V
variable (F:bf)
lemma tA (l:Fin (bt F).numVars×Z4):(vL (bt F) l).val=lv F l.2 l.1.val:=by
 unfold vL lv;split<;>rfl
lemma tw (G:S3) (c:ℕ):(dW G).ak[c]?=
  ((List.finRange G.numVars).map (fun x=>(mP G x,vN G x,vN G x))++
   (List.finRange G.ak.length).flatMap (eT G))[c]?:=rfl
lemma uG (c:ℕ) (hc:c<(dW (bt F)).ak.length):
  ((dW (bt F)).ak[c].1.val=iP F (3*c)∧(dW (bt F)).ak[c].2.1.val=iP F (3*c+1)∧
   (dW (bt F)).ak[c].2.2.val=iP F (3*c+2)):=by
 have e0:3*c/3=c:=by omega
 have e1:(3*c+1)/3=c:=by omega
 have e2:(3*c+2)/3=c:=by omega
 have f0:3*c%3=0:=by omega
 have f1:(3*c+1)%3=1:=by omega
 have f2:(3*c+2)%3=2:=by omega
 simp only [iP,e0,e1,e2,f0,f1,f2]
 have hlen:(dW (bt F)).ak.length=F.numVars+3*F.ak.length:=rT (bt F)
 by_cases hcn:c< F.numVars
 ·have hT:(dW (bt F)).ak[c]?=
    some (mP (bt F) ⟨c,hcn⟩,vN (bt F) ⟨c,hcn⟩,vN (bt F) ⟨c,hcn⟩):=by
   rw [tw,List.getElem?_append_left]
   ·rw [List.getElem?_eq_getElem (by simpa [bt] using hcn)]
    simp [bt];rfl
   ·simpa [bt] using hcn
  obtain ⟨_,hT'⟩:=List.getElem?_eq_some_iff.mp hT
  simp only [hT']
  simp [mP,vN,hcn,bt]
 ·have hj:(c-F.numVars)/3< F.ak.length:=by omega
  have hB:(dW (bt F)).ak[c]?=
    (eT (bt F) ⟨(c-F.numVars)/3,hj⟩)[(c-F.numVars)%3]?:=by
   rw [tw,List.getElem?_append_right]
   ·simp only [List.length_map,List.length_finRange]
    rw [getElem?_flatMap3 _ (fun _=>rfl),List.getElem?_eq_getElem (by simpa [bt] using hj)]
    simp [bt];rfl
   ·simp [bt];omega
  have g1:=uJ (Φ:=F) hj
  have g2:=uM (Φ:=F) hj
  have g3:=uP (Φ:=F) hj
  have p1:=uI (Φ:=F) hj
  have p2:=uL (Φ:=F) hj
  have p3:=uO (Φ:=F) hj
  let jj:Fin (bt F).ak.length:=⟨(c-F.numVars)/3,hj⟩
  rcases (by omega:(c-F.numVars)%3=0∨(c-F.numVars)%3=1∨(c-F.numVars)%3=2)
   with hs | hs | hs
  ·rw [hs] at hB
   have hc3:(eT (bt F) jj)[0]?=some (vL (bt F) ((bt F).ak.get jj).1,
     vL (bt F) ((bt F).ak.get jj).2.1,vY (bt F) jj):=by simp [eT]
   obtain ⟨_,hT'⟩:=List.getElem?_eq_some_iff.mp (hB.trans hc3)
   simp only [hT',tA]
   simp [vY,hcn,hs,g1,g2,p1,p2,bt,jj]
  ·rw [hs] at hB
   have hc3:(eT (bt F) jj)[1]?=some (dJ (bt F) jj,
     vL (bt F) ((bt F).ak.get jj).2.2,vZ (bt F)):=by simp [eT]
   obtain ⟨_,hT'⟩:=List.getElem?_eq_some_iff.mp (hB.trans hc3)
   simp only [hT',tA]
   simp [dJ,vZ,hcn,hs,g3,p3,bt,jj]
  ·rw [hs] at hB
   have hc3:(eT (bt F) jj)[2]?=some (vY (bt F) jj,dJ (bt F) jj,dJ (bt F) jj):=by
    simp [eT]
   obtain ⟨_,hT'⟩:=List.getElem?_eq_some_iff.mp (hB.trans hc3)
   simp only [hT']
   simp [vY,dJ,hcn,hs,bt,jj]
end V
end be
namespace be
open Computability Turing
section M
variable {α αΓ:Type} [Finite αΓ] {ea:α→ Z9 αΓ} {F:α→ bf}
omit [Finite αΓ] in
lemma nH (hF:aa ea bJ F):
  aa ea ah (fun x=>(F x).numVars):=
 hF.comp vC
omit [Finite αΓ] in
lemma qj (hF:aa ea bJ F):
  aa ea ah (fun x=>(F x).ak.length):=
 hF.comp vB
omit [Finite αΓ] in
lemma nG {p:α→ Z4} {v:α→ℕ} (hF:aa ea bJ F)
  (hp:aa ea encodeBool p) (hv:aa ea ah v):
  aa ea ah (fun x=>lv (F x) (p x) (v x)):=
 (aa.ite hp hv (f4 (nH hF) hv)).of_eq fun _=>rfl
section Lits
variable {j:α→ℕ} (hF:aa ea bJ F) (hj:aa ea ah j)
include hF hj
omit [Finite αΓ] in
lemma un:aa ea ah (fun x=>jM (F x) (j x)):=
 (hF.bK hj).comp vo
omit [Finite αΓ] in
lemma up:aa ea ah (fun x=>jN (F x) (j x)):=
 (hF.bK hj).comp vq
omit [Finite αΓ] in
lemma ut:aa ea ah (fun x=>jO (F x) (j x)):=
 (hF.bK hj).comp vu
omit [Finite αΓ] in
lemma um:aa ea encodeBool (fun x=>i3 (F x) (j x)):=
 (hF.bK hj).comp vm
omit [Finite αΓ] in
lemma uo:aa ea encodeBool (fun x=>i4 (F x) (j x)):=
 (hF.bK hj).comp vp
omit [Finite αΓ] in
lemma ur:aa ea encodeBool (fun x=>i5 (F x) (j x)):=
 (hF.bK hj).comp vr
end Lits
lemma nR {o:α→ℕ} (hF:aa ea bJ F)
  (ho:aa ea ah o):
  aa ea ah (fun x=>iP (F x) (o x)):=by
 have hn:=nH hF
 have hm:=qj hF
 have hc:=su ho (dA 3)
 have hr:=sw ho (dA 3)
 have hd:=zL hc hn
 have hj:=su hd (dA 3)
 have hs:=sw hd (dA 3)
 have h2n:=m0 (dA 2) hn
 exact (aa.ite (zH hc hn) (aa.ite (iH hr (dA 0)) hc (f4 hn hc))
  (aa.ite (iH hs (dA 0))
   (aa.ite (iH hr (dA 0)) (nG hF (um hF hj) (un hF hj))
    (aa.ite (iH hr (dA 1)) (nG hF (uo hF hj) (up hF hj)) (f4 h2n hj)))
   (aa.ite (iH hs (dA 1))
    (aa.ite (iH hr (dA 0)) (f4 (f4 h2n hm) hj)
     (aa.ite (iH hr (dA 1)) (nG hF (ur hF hj) (ut hF hj))
      (f4 h2n (m0 (dA 2) hm))))
    (aa.ite (iH hr (dA 0)) (f4 h2n hj) (f4 (f4 h2n hm) hj))))).of_eq
  fun _=>rfl
end M
end be
end
section

/- 直接组合两个带类型的归约。3-SAT 生成的 NAE 三元组有合法编码，因此图构造只需在这些编码上正确。 -/
namespace ae.pN
open Computability dX
noncomputable section
def eJ (i:ℕ):fe:=(i,true)
def bR {n:ℕ} (c:Fin n×Fin n×Fin n):a6:=
 (eJ c.1,eJ c.2.1,eJ c.2.2)
def count (F:bf):=F.numVars+3*F.ak.length
def lQ (F:bf) (j:ℕ):a6:=
 (eJ (be.iP F (3*j)),eJ (be.iP F (3*j+1)),eJ (be.iP F (3*j+2)))
def ak (F:bf):=(List.range (count F)).map (lQ F)
lemma BN (F:bf):ak F=(be.dW (be.bt F)).ak.map bR:=by
 have size:(be.dW (be.bt F)).ak.length=count F:=be.rT _
 apply List.ext_getElem
 ·simp [ak,size]
 ·intro i h₁ h₂
  have hi:i<(be.dW (be.bt F)).ak.length:=by simpa using h₂
  obtain ⟨a,b,c⟩:=be.uG F i hi
  simp [ak,lQ,bR,a,b,c]
lemma sn {n:ℕ} (σ:ℕ→ Z4) (c:Fin n×Fin n×Fin n):
  bF.kd σ (bR c)↔¬(σ c.1=σ c.2.1∧σ c.2.1=σ c.2.2):=by
 simp [bF.kd,bR,eJ,bF.gA,dg.iB]
 tauto
lemma BJ (Φ:be.ky):
  Φ.lD↔Au (Φ.ak.map bR):=by
 constructor
 ·rintro ⟨τ,h⟩
  let σ (n:ℕ):=if hv:n<Φ.numVars then τ ⟨n,hv⟩ else false
  refine ⟨σ,?_⟩
  intro t ht
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp ht
  apply (sn _ _).mpr
  simpa [σ] using h c hc
 ·rintro ⟨σ,h⟩
  refine ⟨fun v=>σ v.val,?_⟩
  intro c hc
  exact (sn σ c).mp (h _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
def write (F:bf):=encode (ak F)
lemma nY {α Γ:Type} [Finite Γ] {ea:α→ Z9 Γ} {v:α→ℕ}
  (cv:aa ea ah v):
  aa ea (id:Z9 Z4→ Z9 Z4) (fun x=>eY (eJ (v x))):=by
 have cG:=PaperLib.Computability.sg cv (be.dA true)
 exact (PaperLib.Computability.jq (be.dA [true])
  (PaperLib.Computability.jq cG (be.dA [false]))).of_eq (fun _=>rfl)
lemma wn:
  aa (aI bJ ah) (id:Z9 Z4→ Z9 Z4)
   (fun p:bf×ℕ=>dE (lQ p.1 p.2)):=by
 let enc:=aI bJ ah
 have F:aa enc bJ Prod.fst:=be.zG
 have j:aa enc ah Prod.snd:=be.zK
 have a:=be.m0 (be.dA 3) j
 have h₀:=nY (be.nR F a)
 have h₁:=nY (be.nR F (be.f4 a (be.dA 1)))
 have h₂:=nY (be.nR F (be.f4 a (be.dA 2)))
 apply (PaperLib.Computability.jq h₀
  (PaperLib.Computability.jq h₁ h₂)).of_eq
 intro p
 simp [lQ,dE,gM]
lemma lB:aa bJ (id:Z9 Z4→ Z9 Z4) write:=by
 have F:=lW bJ
 have bound:aa bJ ah count:=
  be.f4 (be.nH F) (be.m0 (be.dA 3) (be.qj F))
 apply (bound.kD wn).of_eq
 intro x
 simp [write,ak,encode,List.flatMap_map]
theorem recognition_npHard : OMA.S_mo_267038.NPHard OMA.S_mo_267038.Recognition:=by
 apply be.yG
 have fw:aa bJ encode ak:=by
  obtain ⟨M⟩:=lB
  exact ⟨{M with outputsFun:=M.outputsFun}⟩
 have gg:aa encode (id:List Bool → List Bool) bF.mF := ⟨pM.ob⟩
 refine ⟨bF.mF ∘ ak,fw.comp gg,?_⟩
 intro F
 change F∈pE ↔ OMA.S_mo_267038.Recognition (bF.mF (ak F))
 rw [bF.yy,BN]
 exact rH.trans ((be.Bz F).trans ((be.Bx (be.bt F)).symm.trans (BJ _)))
end
end ae.pN
end
end

theorem OMA.solution : type_of% @OMA.S_mo_267038.main :=
 ⟨ae.pO.recognition_inNP,ae.pN.recognition_npHard⟩
