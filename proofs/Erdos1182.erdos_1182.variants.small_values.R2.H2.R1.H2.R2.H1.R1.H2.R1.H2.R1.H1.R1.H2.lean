import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! Separate five concrete six-double-class configurations from
the remaining twelve-class quotient graphs. A weight-three class
makes six double classes impossible, so it remains in the first
hypothesis, not a repeated triple-fiber problem. If six doubled
classes occur, weighting and total size force exactly six single
classes. Relabel the quotient and use the finite canonical blow-up
certificate of the second hypothesis; equal fiber sizes transfer
the embedding to any original labeling. -/
open Finset SimpleGraph
open scoped Classical BigOperators
open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n ≤ 12 → ∀ Q : SimpleGraph (Fin n),
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
  (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i=j) →
  ∀ f : Fin 18 → Fin n, Function.Surjective f →
  (∀ z, ((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤3) →
  (∀ A : Finset (Fin n), Q.IsIndepSet (A:Set (Fin n)) →
    (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7) →
  (∃ A : Finset (Fin n), Q.IsIndepSet (A:Set (Fin n)) ∧
    (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)=7) →
  let P := Q.comap f
  Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤7) →
  (∃ S:Finset (Fin 18),S.card=7 ∧ P.IsIndepSet (S:Set (Fin 18))) →
  (∀ m∈([1184,5792,13057,17568,7672]:List Nat),∀ u:Fin 6↪Fin n,
    (∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=u i)).card=2)→
    ¬(∀ i j:Fin 6,Q.Adj (u i) (u j)↔
      i≠j ∧ m.testBit (max i.val j.val*(max i.val j.val-1)/2+min i.val j.val)=true))→
  False

def H2 : Prop :=
  let w (i:Fin 12):Nat:=if i.val<6 then 2 else 1
  let b (x:Fin 18):Fin 12:=⟨if x.val<12 then x.val/2 else x.val-6,by split <;> omega⟩
  ∀ Q:SimpleGraph (Fin 12),Maximal (fun D:SimpleGraph (Fin 12)=>D.CliqueFree 3) Q→
  (∀ A:Finset (Fin 12),Q.IsIndepSet (A:Set (Fin 12))→(∑ i∈A,w i)≤7)→
  ∀ m∈([1184,5792,13057,17568,7672]:List Nat),
  (∀ i j:Fin 6,Q.Adj ⟨i.val,by omega⟩ ⟨j.val,by omega⟩↔
    i≠j ∧ m.testBit (max i.val j.val*(max i.val j.val-1)/2+min i.val j.val)=true)→
  ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap b).Adj (e i) (e j)


theorem fixedBlowCard :
  let b (x:Fin 18):Fin 12:=⟨if x.val<12 then x.val/2 else x.val-6,by split <;> omega⟩
  ∀ i:Fin 12,((univ:Finset (Fin 18)).filter (fun x=>b x=i)).card=(if i.val<6 then 2 else 1):=by decide

theorem fiveCoreTransfer (hcert:H2) (n:Nat)(hn:n=12)
 (Q:SimpleGraph (Fin n))(hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 (f:Fin 18→Fin n)(hsurj:Function.Surjective f)(hfib:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card≤3)
 (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7)
 (m:Nat)(hM:m∈([1184,5792,13057,17568,7672]:List Nat))
 (u:Fin 6↪Fin n)(hu:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=u i)).card=2)
 (hD:∀ i j:Fin 6,Q.Adj (u i) (u j)↔i≠j ∧ m.testBit (max i.val j.val*(max i.val j.val-1)/2+min i.val j.val)=true):
 ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j):=by
 classical
 let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
 have hw (i:Fin n):1≤w i∧w i≤3:=by
   obtain ⟨x,hx⟩:=hsurj i
   exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩,hfib i⟩
 have hs:(∑ i:Fin n,w i)=18:=by
   simpa [w] using (card_eq_sum_card_fiberwise (f:=f) (s:=(univ:Finset (Fin 18))) (t:=(univ:Finset (Fin n))) (by simp)).symm
 let D:Finset (Fin n):=univ.filter (fun i=>w i=2)
 let C:Finset (Fin n):=univ.filter (fun i=>w i=1)
 let T:Finset (Fin n):=univ.filter (fun i=>w i=3)
 obtain ⟨hcnt,hsum⟩:=weight_counts w hw
 change C.card+D.card+T.card=n at hcnt
 change C.card+2*D.card+3*T.card=∑ i:Fin n,w i at hsum
 rw [hs] at hsum
 have hsub:univ.image u⊆D:=by intro z hz;obtain ⟨i,_,rfl⟩:=mem_image.mp hz;exact mem_filter.mpr ⟨mem_univ _,hu i⟩
 have h6:=card_le_card hsub
 rw [card_image_of_injective _ u.injective,card_univ,Fintype.card_fin] at h6
 have hDc:D.card=6:=by omega
 have hCc:C.card=6:=by omega
 have hTc:T.card=0:=by omega
 have hU:univ.image u=D:=eq_of_subset_of_card_le hsub (by rw [hDc,card_image_of_injective _ u.injective,card_univ,Fintype.card_fin])
 let V:Fin 6≃C:=Fintype.equivOfCardEq (by simp [hCc])
 let v:Fin 6↪Fin n:=V.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
 have hv (i:Fin 6):w (v i)=1:=(mem_filter.mp (V i).property).2
 have hdis (i j:Fin 6):u i≠v j:=fun h=>by have H:=hu i;change w (u i)=2 at H;rw [h,hv] at H;omega
 let l (i:Fin 12):Fin n:=if h:i.val<6 then u ⟨i.val,h⟩ else v ⟨i.val-6,by omega⟩
 have hli:Function.Injective l:=by
   intro i j h
   unfold l at h
   by_cases hi:i.val<6 <;> by_cases hj:j.val<6 <;> simp only [dif_pos,dif_neg,hi,hj] at h
   · exact Fin.ext (congrArg (fun x:Fin 6=>x.val) (u.injective h))
   · exact (hdis _ _ h).elim
   · exact (hdis _ _ h.symm).elim
   · have H:=congrArg Fin.val (v.injective h);apply Fin.ext;change i.val-6=j.val-6 at H;omega
 have hls:Function.Surjective l:=by
   intro z
   rcases show w z=1∨w z=2 by
     have H:=hw z
     have H':w z≠3:=fun h=>by
       have hz:z∈T:=mem_filter.mpr ⟨mem_univ _,h⟩
       have hc:=card_pos.mpr ⟨z,hz⟩
       omega
     omega with h1|h2
   · let j:=V.symm ⟨z,mem_filter.mpr ⟨mem_univ _,h1⟩⟩
     have hj:v j=z:=by exact congrArg Subtype.val (V.apply_symm_apply _)
     refine ⟨⟨6+j.val,by omega⟩,?_⟩
     have H:¬6+j.val<6:=by omega
     simp only [l,dif_neg H]
     convert hj using 2
     apply Fin.ext
     simp
   · have hz:z∈univ.image u:=hU.symm ▸ mem_filter.mpr ⟨mem_univ _,h2⟩
     obtain ⟨i,_,rfl⟩:=mem_image.mp hz
     exact ⟨⟨i.val,by omega⟩,by simp [l,i.isLt]⟩
 let E:=Equiv.ofBijective l ⟨hli,hls⟩
 let Q':=Q.comap E.toEmbedding
 have hwE (i:Fin 12):w (E i)=(if i.val<6 then 2 else 1):=by
   change w (l i)=(if i.val<6 then 2 else 1)
   by_cases hi:i.val<6
   · simpa [l,hi] using hu ⟨i.val,hi⟩
   · simpa [l,hi] using hv ⟨i.val-6,by omega⟩
 have hQ't:Q'.CliqueFree 3:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=Q) E.toEmbedding).isContained hm.1
 have hQ'm:Maximal (fun D:SimpleGraph (Fin 12)=>D.CliqueFree 3) Q':=by
   refine ⟨hQ't,?_⟩
   intro A hA hle i j hij
   by_contra hno
   have hne:E i≠E j:=E.injective.ne hij.ne
   obtain ⟨S,hi,hj,hI,hJ⟩:=Q.exists_of_maximal_cliqueFree_not_adj (n:=2) hm hne hno
   have hS:S.card=1:=by have H:=hI.card_eq;rw [card_insert_of_notMem hi] at H;omega
   obtain ⟨x,hx⟩:=card_pos.mp (show 0<S.card by omega)
   have hix:Q.Adj (E i) x:=hI.isClique (mem_insert_self _ _) (mem_insert_of_mem hx) (fun he=>hi (he.symm ▸ hx))
   have hjx:Q.Adj (E j) x:=hJ.isClique (mem_insert_self _ _) (mem_insert_of_mem hx) (fun he=>hj (he.symm ▸ hx))
   have hi':Q'.Adj i (E.symm x):=by change Q.Adj (E i) (E (E.symm x));simpa
   have hj':Q'.Adj j (E.symm x):=by change Q.Adj (E j) (E (E.symm x));simpa
   exact A.isIndepSet_neighborSet_of_triangleFree hA (E.symm x) (hle hi').symm (hle hj').symm hij.ne hij
 have hQ'α (A:Finset (Fin 12))(hA:Q'.IsIndepSet (A:Set (Fin 12))):
     (∑ i∈A,(if i.val<6 then 2 else 1 : Nat))≤7:=by
   have hI:Q.IsIndepSet (A.map E.toEmbedding:Set (Fin n)):=by
     intro i hi j hj hne had
     obtain ⟨x,hx,rfl⟩:=mem_map.mp hi
     obtain ⟨y,hy,rfl⟩:=mem_map.mp hj
     exact hA hx hy (fun he=>hne (congrArg E he)) had
   simpa only [sum_map,Equiv.toEmbedding_apply,←hwE,w] using hα _ hI
 have hD' (i j:Fin 6):Q'.Adj ⟨i.val,by omega⟩ ⟨j.val,by omega⟩↔
    i≠j ∧ m.testBit (max i.val j.val*(max i.val j.val-1)/2+min i.val j.val)=true:=by
   change Q.Adj (l ⟨i.val,by omega⟩) (l ⟨j.val,by omega⟩)↔_
   simpa [l,i.isLt,j.isLt] using hD i j
 let b (x:Fin 18):Fin 12:=⟨if x.val<12 then x.val/2 else x.val-6,by split <;> omega⟩
 obtain ⟨g,hg⟩:=hcert Q' hQ'm hQ'α m hM hD'
 let B (x:Fin 18):Fin n:=E (b x)
 have hB (i:Fin n):((univ:Finset (Fin 18)).filter (fun x=>B x=i)).card=w i:=by
   have H:((univ:Finset (Fin 18)).filter (fun x=>B x=i))=univ.filter (fun x=>b x=E.symm i):=by
     ext x;simp only [mem_filter,mem_univ,true_and,B];exact E.apply_eq_iff_eq_symm_apply
   rw [H,fixedBlowCard,←hwE,E.apply_symm_apply]
 let F (i:Fin n):{x:Fin 18 // B x=i}≃{x:Fin 18 // f x=i}:=Fintype.equivOfCardEq (by
   simpa only [Fintype.card_subtype,hB,w] using (show w i=w i from rfl))
 let L:=Equiv.ofFiberEquiv F
 have hL (x:Fin 18):f (L x)=B x:=Equiv.ofFiberEquiv_map F x
 refine ⟨g.trans L.toEmbedding,?_⟩
 intro i j hij hbit had
 change Q.Adj (f (L (g i))) (f (L (g j))) at had
 rw [hL,hL] at had
 exact hg i j hij hbit had

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
 classical
 intro h1 h2 n hlo hhi Q hm htwin f hsurj hfib hα h7 P hP hn hPα hP7
 by_cases hgate:∀ m∈([1184,5792,13057,17568,7672]:List Nat),∀ u:Fin 6↪Fin n,
    (∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=u i)).card=2)→
    ¬(∀ i j:Fin 6,Q.Adj (u i) (u j)↔
      i≠j ∧ m.testBit (max i.val j.val*(max i.val j.val-1)/2+min i.val j.val)=true)
 · exact h1 n hlo hhi Q hm htwin f hsurj hfib hα h7 hP hn hPα hP7 hgate
 · push_neg at hgate
   obtain ⟨m,hM,u,hu,hD⟩:=hgate
   exact hn (fiveCoreTransfer h2 n (by omega) Q hm f hsurj hfib hα m hM u hu hD)
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

namespace Child0
open _root_.OMA

-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/368303

/-
# The twelve-class case for the ten-vertex Ramsey template

In fact the independent-set assumptions and the five exclusions are unnecessary.
A vertex of maximum degree has at least four neighbours. The graph on the
remaining non-neighbours has at most seven vertices. Classify that graph by
adding one vertex at a time, checking every possible neighbourhood. Each
neighbour of the centre then selects a maximal independent set on the outside,
and the absence of twins makes all the selected sets distinct.

After sorting these sets, 1077 choices remain across the catalogue. For each,
the certificate exhibits a degree violation, an uncovered nonedge, twins or
an explicit relabelling to one of eight graphs. On these graphs a decision
tree uses just the constraints on the fibre sizes. Its leaves check a map of
the ten labels or a contradiction to total size 18. The map lifts through
the original surjection using distinct representatives in each fibre.

Masks use full adjacency rows of width 7 or 12. The fixed ten-vertex template
uses the upper triangle with row width 10, as in the parent declaration.
The checks below are kernel reductions of finite decisions.
-/

namespace Small12

def cats : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0]
  | 2 => [0, 130]
  | 3 => [0, 33280, 49668]
  | 4 => [0, 8519680, 12715008, 2130440, 10650120, 14812168, 6342156]
  | 5 => [0, 2181038080, 3255042048, 545392640, 2726430720, 3791915008, 1623591936, 1355154448, 813828112, 2994866192, 4060350480, 1892027408, 815958552, 1894124568]
  | 6 => [0, 558345748480, 833290764288, 139620515840, 697966264320, 970730242048, 415639535616, 346919538688, 208339996672, 766685745152, 1039449722880, 484359016448, 208885389312, 484895889408, 415639535746, 764785857552, 34905131040, 593250879520, 868195895328, 174525646880, 732871395360, 450536146976, 869274094624, 106334261280, 664680009760, 381279277088, 242699735072, 801045483552, 1073809461280, 518718754848, 243245127712, 519255627808, 664682140200, 450271938096, 104434373680, 243513563184, 519524063280, 242412821560]
  | 7 => [0, 142936511610880, 213322435657728, 35742852055040, 178679363665920, 248506941964288, 106403721117696, 88811401904128, 53335039148032, 196271550758912, 266099129057280, 123995908210688, 53474659663872, 124133347688448, 106403721150976, 195785179533312, 8935713546240, 151872225157120, 222258149203968, 44678565601280, 187615077212160, 115337253625856, 222534168223744, 27221570887680, 170158082498560, 97607494934528, 62131132178432, 205067643789312, 274895222087680, 132792001241088, 62270752694272, 132929440718848, 170158627891200, 115269616152576, 26735199662080, 62339472175104, 132998160199680, 62057682319360, 53474659664002, 124133347688578, 97540892012552, 132440082886672, 132998428635152, 248541847095328, 169361877903392, 61679120691232, 110801767662144, 165760581371968, 58146007025728, 75411044307008, 110313215365184, 110871561113664, 110871569633344, 22337153142848, 165273664753728, 200183226044480, 200741571792960, 57941425655872, 128600113680448, 217929367558208, 57659635800128, 13333760057408, 156270271668288, 13892105805888, 156828617416768, 226656195715136, 84550793830464, 49076612112448, 192013123723328, 119735300137024, 13609779077184, 156546290688064, 226932214734912, 31619617398848, 174556129009728, 102005541445696, 66529178689600, 209465690300480, 279293268598848, 137190047752256, 66668799205440, 137327487230016, 174556674402368, 119667662663744, 84346757853248, 84064422604864, 31133246173248, 66737518686272, 137396206710848, 66455728830528, 165271223539792, 110836672793184, 13368665188448, 49111517243488, 48829181995104, 31654522529888, 66421369088096, 31655600729184, 119702022402144, 101835865206880, 31167605911648, 66077167202400, 66635512950880, 66771878424672, 137430566449248, 66490088568928, 66490357004400]
  | _ => []

-- An extension is the old graph followed by the extra vertex, of tag p.
private def extensionBit (k m p i j : ℕ) : Bool :=
  if i = k then (if j = k then false else p.testBit j)
  else if j = k then p.testBit i else m.testBit (i*7+j)

private def newNumber (k c : ℕ) (i : Fin (k+1)) : Fin (k+1) :=
  Fin.ofNat (k+1) (((c-64) >>> (3*i.val)) % 8)

-- Below 64 record an edge in the tag. Otherwise pack a destination and
-- the local-to-canonical permutation into one integer using three-bit digits.
private def validStep (k m p c : ℕ) : Prop :=
  if c < 64 then
    c%8 < k ∧ c/8 < k ∧ p.testBit (c%8) = true ∧ p.testBit (c/8) = true ∧
      m.testBit ((c%8)*7+c/8) = true
  else
    match (cats (k+1))[(c-64) >>> (3*(k+1))]? with
    | none => False
    | some b =>
      ∀ i j : Fin (k+1),
        (newNumber k c i = newNumber k c j → i = j) ∧
        extensionBit k m p i.val j.val =
          b.testBit ((newNumber k c i).val*7+(newNumber k c j).val)

private instance (k m p c : ℕ) : Decidable (validStep k m p c) := by
  unfold validStep
  by_cases h : c < 64
  · rw [if_pos h]
    infer_instance
  · rw [if_neg h]
    split <;> infer_instance

private def localRow (k m : ℕ) (cs : List ℕ) : Prop :=
  ∀ p : Fin (2^k), validStep k m p.val (cs[p.val]?.getD 0)

private instance (k m : ℕ) (cs : List ℕ) : Decidable (localRow k m cs) := by
  unfold localRow
  infer_instance


section
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl0_0 : localRow 0 0 [64] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem rows0 (m : ℕ) (hm : m ∈ cats 0) : ∃ cs, localRow 0 m cs := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact ⟨_, cl0_0⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl1_0 : localRow 1 0 [72,136] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem rows1 (m : ℕ) (hm : m ∈ cats 1) : ∃ cs, localRow 1 m cs := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact ⟨_, cl1_0⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl2_0 : localRow 2 0 [200,705,712,1224] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl2_1 : localRow 2 130 [593,1154,1168,1] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem rows2 (m : ℕ) (hm : m ∈ cats 2) : ∃ cs, localRow 2 m cs := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨_, cl2_0⟩
  · exact ⟨_, cl2_1⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl3_0 : localRow 3 0 [1736,5762,5776,9809,5832,9921,9928,22216] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl3_1 : localRow 3 33280 [4880,14024,9368,18064,9480,18120,10,10] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl3_2 : localRow 3 49668 [8465,17154,17168,26312,21768,2,10,2] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem rows3 (m : ℕ) (hm : m ∈ cats 3) : ∃ cs, localRow 3 m cs := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨_, cl3_0⟩
  · exact ⟨_, cl3_1⟩
  · exact ⟨_, cl3_2⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl4_0 : localRow 4 0 [18120,50307,50328,82522,50440,82690,82704,180497,50888,83586,83600,181841,83656,181953,181960,345800] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl4_1 : localRow 4 8519680 [43272,116417,116424,280264,79176,148737,148744,312584,80072,149185,149192,313032,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl4_2 : localRow 4 12715008 [71952,276610,141464,247440,141576,247496,214728,378568,178376,309378,11,11,19,19,11,11] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl4_3 : localRow 4 2130440 [100625,266516,267874,238179,268098,238403,10,10,268560,3,239768,3,239880,3,10,10] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl4_4 : localRow 4 10650120 [133393,234819,235736,411336,300866,369475,10,10,301328,3,370840,3,19,3,10,10] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl4_5 : localRow 4 14812168 [166161,305283,305304,374865,305416,374977,374984,444104,342216,3,11,3,19,3,11,3] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl4_6 : localRow 4 6342156 [198929,361628,361635,434787,362321,2,10,2,362769,3,11,3,436488,2,10,2] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem rows4 (m : ℕ) (hm : m ∈ cats 4) : ∃ cs, localRow 4 m cs := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, cl4_0⟩
  · exact ⟨_, cl4_1⟩
  · exact ⟨_, cl4_2⟩
  · exact ⟨_, cl4_3⟩
  · exact ⟨_, cl4_4⟩
  · exact ⟨_, cl4_5⟩
  · exact ⟨_, cl4_6⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_0 : localRow 5 0 [181960,439428,439456,696931,439624,697155,697176,1479002,440520,698499,698520,1480794,698632,1480962,1480976,2787601,444104,705667,705688,1491546,705800,1491714,1491728,2801937,706248,1492610,1492624,2803281,1492680,2803393,2803400,7521992] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_1 : localRow 5 2181038080 [383176,968322,968336,2278993,968392,2279105,2279112,6997704,670408,1226882,1226896,2537553,1226952,2537665,2537672,7256264,677576,1230466,1230480,2541137,1230536,2541249,2541256,7259848,28,28,28,28,28,28,28,28] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_2 : localRow 5 3255042048 [612616,2249859,2249880,6211272,1168712,2016513,2016520,6735112,1169608,2016961,2016968,6735560,1754824,3065537,3065544,7784136,1464008,2512003,2512024,6473416,20,20,20,20,28,28,28,28,20,20,20,20] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_3 : localRow 5 545392640 [842000,4376264,2169128,4626144,2179992,4633424,1942432,4891480,2181784,4634768,1944224,4892824,19,19,19,19,2185480,4638408,12,12,1955144,4900104,12,12,1956040,4900552,12,12,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_4 : localRow 5 2726430720 [1104144,4577410,1915552,5159056,1922888,5162696,3327688,8046280,2443928,4864593,2992800,5421200,19,19,19,19,2447624,4871873,12,12,3003720,5424840,12,12,28,28,12,12,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_5 : localRow 5 3791915008 [1366288,6968451,2479264,6705754,2479432,6705922,3035920,5686032,2480328,6706818,3036816,5686928,3036872,5686984,3589832,8308424,2774728,7230595,12,12,20,20,12,12,28,28,12,12,20,20,12,12] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_6 : localRow 5 1623591936 [1628432,3725584,2930024,4072232,2930080,4072344,3515296,5940056,2935568,4078280,11,11,19,19,11,11,2939152,4085448,12,12,20,20,12,12,3528904,5949128,11,11,19,19,11,11] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_7 : localRow 5 1355154448 [1857809,5028548,5035744,9094856,4736913,4004227,4015000,8566088,6605570,7948931,11,11,19,19,11,11,6609168,4,7952536,4,20,4,20,4,5626056,4,11,11,19,19,11,11] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_8 : localRow 5 813828112 [2119953,4511428,4511456,3850842,6149448,5100354,5100368,4108625,6150344,5101698,5101712,4110417,19,19,19,19,6904072,4,12,4,6673736,4,12,4,6674632,4,12,4,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_9 : localRow 5 2994866192 [2382097,4806787,4806808,4053073,6641480,8017153,8017160,9357000,6412488,5363842,5363856,5913169,19,19,19,19,7166216,4,12,4,7722312,4,12,4,28,4,12,4,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_10 : localRow 5 4060350480 [2644241,7197828,7197856,7754330,7198024,7754498,7754512,8278289,7198920,7755394,7755408,8279633,7755464,8279745,8279752,9619144,7493320,4,12,4,20,4,12,4,28,4,12,4,20,4,12,4] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_11 : localRow 5 1892027408 [2906385,3954380,5297888,8508576,5298000,8508744,5854040,8831760,5560592,9296002,11,11,19,19,11,11,7657744,4,12,4,20,4,12,4,8247496,4,11,11,19,19,11,11] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_12 : localRow 5 815958552 [3168529,7873373,7874731,9209580,7882123,9220500,10,10,7883481,3,9222754,3,19,3,10,10,7887121,4,12,4,9230146,4,10,10,9230608,3,12,3,19,3,10,10] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_13 : localRow 5 1894124568 [3430673,5785293,5785321,8706138,5785489,8706306,8706320,9881288,8145681,3,11,3,19,3,11,3,8149265,4,12,4,20,4,12,4,9558216,3,11,3,19,3,11,3] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem rows5 (m : ℕ) (hm : m ∈ cats 5) : ∃ cs, localRow 5 m cs := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, cl5_0⟩
  · exact ⟨_, cl5_1⟩
  · exact ⟨_, cl5_2⟩
  · exact ⟨_, cl5_3⟩
  · exact ⟨_, cl5_4⟩
  · exact ⟨_, cl5_5⟩
  · exact ⟨_, cl5_6⟩
  · exact ⟨_, cl5_7⟩
  · exact ⟨_, cl5_8⟩
  · exact ⟨_, cl5_9⟩
  · exact ⟨_, cl5_10⟩
  · exact ⟨_, cl5_11⟩
  · exact ⟨_, cl5_12⟩
  · exact ⟨_, cl5_13⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_0 : localRow 6 0 [1754824,3814533,3814568,5874284,3814792,5874564,5874592,12128675,3816136,5876356,5876384,12130915,5876552,12131139,12131160,22580058,3823304,5887108,5887136,12145251,5887304,12145475,12145496,22597978,5888200,12146819,12146840,22599770,12146952,22599938,22599952,60315921,3851976,5944452,5944480,12231267,5944648,12231491,12231512,22712666,5945544,12232835,12232856,22714458,12232968,22714626,22714640,60459281,5949128,12240003,12240024,22725210,12240136,22725378,22725392,60473617,12240584,22726274,22726288,60474961,22726344,60475073,60475080,165332680] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_1 : localRow 6 558345748480 [3364552,8045699,8045720,18530906,8045832,18531074,18531088,56279313,8046280,18531970,18531984,56280657,18532040,56280769,56280776,161138376,5662408,10114179,10114200,20599386,10114312,20599554,20599568,58347793,10114760,20600450,20600464,58349137,20600520,58349249,58349256,163206856,5719752,10142851,10142872,20628058,10142984,20628226,20628240,58376465,10143432,20629122,20629136,58377809,20629192,58377921,58377928,163235528,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_2 : localRow 6 833290764288 [5200072,18297988,18298016,49989201,18298184,49989313,49989320,154846920,9648840,16431234,16431248,54179921,16431304,54180033,54180040,159037640,9656008,16434818,16434832,54183505,16434888,54183617,54183624,159041224,14337736,24823426,24823440,62572113,24823496,62572225,62572232,167429832,12011208,20395140,20395168,52086353,20395336,52086465,52086472,156944072,29,29,29,29,29,29,29,29,37,37,37,37,37,37,37,37,29,29,29,29,29,29,29,29] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_3 : localRow 6 139620515840 [7035144,35309249,35309256,129681096,17652168,37308289,37308296,131680136,17739080,37366529,37366536,131738376,15838600,39430977,39430984,137997128,17753416,37377281,37377288,131749128,15852936,39441729,39441736,138007880,28,28,28,28,28,28,28,28,17782984,37406401,37406408,131778248,21,21,21,21,15940296,39499969,39499976,138066120,21,21,21,21,15947464,39503553,39503560,138069704,21,21,21,21,28,28,28,28,28,28,28,28] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_4 : localRow 6 697966264320 [9132296,36918403,36918424,133875400,15623560,41571585,41571592,142234888,15682248,41600705,41600712,142264008,26920648,64669377,64669384,169526984,19850568,39215874,39215888,135943432,24241544,43668737,43668744,144332040,28,28,28,28,28,28,28,28,19880136,39274114,39274128,135972552,21,21,21,21,24328904,43697857,43697864,144361160,21,21,21,21,37,37,37,37,21,21,21,21,28,28,28,28,28,28,28,28] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_5 : localRow 6 970730242048 [11229448,56046724,56046752,154608227,20133256,53945155,53945176,140162376,20134600,53946499,53946520,140163272,24586504,45787393,45787400,146450696,20141768,53953667,53953688,140166856,24593672,45794561,45794568,146457864,24594120,45795009,45795016,146458312,29017800,66766529,66766536,171624136,22496968,58143876,58143904,156705379,21,21,21,21,29,29,29,29,21,21,21,21,37,37,37,37,21,21,21,21,29,29,29,29,21,21,21,21] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_6 : localRow 6 415639535616 [13326600,30103809,30103816,148555464,23739336,32876993,32877000,150579592,23739784,32877889,32877896,150580040,28421512,47819585,47819592,152677192,23783688,32925377,32925384,150623944,20,20,20,20,28,28,28,28,20,20,20,20,23812360,32982721,32982728,150652616,21,21,21,21,29,29,29,29,21,21,21,21,28530376,47892161,47892168,152749768,20,20,20,20,28,28,28,28,20,20,20,20] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_7 : localRow 6 346919538688 [15161616,103766146,40527528,112875152,40585096,112903880,73057992,182109896,38194448,91634888,32332960,100256400,32419144,100285128,68827848,173685448,53143704,106096202,63890592,114972304,20,20,20,20,28,28,28,28,20,20,20,20,53172488,106124930,13,13,63919432,115001032,13,13,29,29,13,13,29,29,13,13,45307592,108222082,13,13,20,20,20,20,28,28,28,28,20,20,20,20] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_8 : localRow 6 208339996672 [17258768,129451650,36390568,104510624,36390792,104510792,31105880,98214744,49494728,133642370,41101976,106604696,41102088,106604808,33168144,117054224,49501896,133645954,41112728,106611864,41112840,106611976,33182480,117068560,28,28,28,28,28,28,28,28,55531720,131548802,13,13,21,21,13,13,53689032,135739522,13,13,21,21,13,13,53696200,135743106,13,13,21,21,13,13,28,28,28,28,28,28,28,28] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_9 : localRow 6 766685745152 [19355920,131290243,38753440,106382425,38753608,106382593,32723728,102417168,53430984,142030978,64436368,121292432,64436424,121292488,75155144,184207048,51599048,135484547,43209880,108709016,43209992,108709128,47604496,119165712,28,28,28,28,28,28,28,28,57628872,137840258,13,13,21,21,13,13,62077640,144128130,13,13,21,21,13,13,37,37,13,13,21,21,13,13,28,28,28,28,28,28,28,28] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_10 : localRow 6 1039449722880 [21453072,160904324,57881768,158802531,57881992,158802755,62333784,146215258,57883336,158804099,62335128,146217050,62335240,146217218,66525456,123377936,57890504,158811267,62342296,146227802,62342408,146227970,66536208,123388688,62342856,146228866,66537104,123389584,66537160,123389640,77252296,186304200,60245704,163001476,13,13,21,21,13,13,29,29,13,13,21,21,13,13,37,37,13,13,21,21,13,13,29,29,13,13,21,21,13,13] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_11 : localRow 6 484359016448 [23550224,97212673,31934184,95897288,42682248,99825025,68367752,177911112,42683144,99826369,68369096,177912008,47131464,110799112,70953224,175810824,44783880,101930689,74667160,180012744,20,20,20,20,28,28,28,28,20,20,20,20,61561096,116868801,13,13,21,21,13,13,29,29,13,13,21,21,13,13,66279112,118965953,13,13,20,20,20,20,28,28,28,28,20,20,20,20] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_12 : localRow 6 208885389312 [25647376,80173328,63286128,93657392,63296992,93668312,73975784,125351328,63356128,93727896,74063144,125410016,19,19,19,19,63366992,93742344,12,12,74081176,125424464,12,12,28,28,12,12,19,19,19,19,63396112,93800136,13,13,21,21,13,13,74140312,125483152,13,13,19,19,19,19,74144008,125486792,12,12,21,21,12,12,28,28,12,12,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_13 : localRow 6 484895889408 [27744528,82270480,46581488,84890784,46581712,84890952,69948248,127582992,46583056,84891848,69949592,127583888,69949704,127583944,79349448,188401352,65464592,87221960,12,12,20,20,12,12,28,28,12,12,20,20,12,12,65493264,87250632,13,13,21,21,13,13,29,29,13,13,21,21,13,13,76764872,89347784,12,12,20,20,12,12,28,28,12,12,20,20,12,12] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_14 : localRow 6 415639535746 [29579537,147244742,147244784,1,96615377,94742981,94743016,1,96615825,94743877,94743912,1,82947464,85007747,85007768,1,96659729,94791365,94791400,1,20,20,20,1,28,28,28,1,20,20,20,1,96688401,94848709,94848744,1,21,21,21,1,29,29,29,1,21,21,21,1,83056328,85152899,85152920,1,20,20,20,1,28,28,28,1,20,20,20,1] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_15 : localRow 6 764785857552 [31676689,94574869,98747697,189204204,98747865,189204372,84554728,191996393,100846865,210709124,11,11,19,19,11,11,149350672,4,176579880,4,176579992,4,126706592,4,178678544,4,11,11,19,19,11,11,115562769,212806276,13,13,21,21,13,13,86985416,208874115,11,11,19,19,11,11,37,4,13,4,21,4,13,4,37,4,11,11,19,19,11,11] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_16 : localRow 6 34905131040 [33773841,128211222,128354610,103843573,128369114,103854549,103911914,91820451,128371802,103857237,103914602,91822691,19,19,19,19,128379138,103868101,12,12,103932802,91837251,12,12,103934594,91838595,12,12,19,19,19,19,128407824,5,104011496,5,104018832,5,91923288,5,104020624,5,91924632,5,19,19,19,19,104027848,5,12,12,91931912,5,12,12,91932360,5,12,12,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_17 : localRow 6 593250879520 [35870993,103179973,103237352,81445466,132563418,112026500,112141216,93991313,132566106,112028292,112143008,93993553,19,19,19,19,130476290,97641605,12,12,105800578,99967811,12,12,105802370,99969155,12,12,19,19,19,19,130504976,5,97727656,5,105857936,5,100082520,5,105859728,5,100083864,5,19,19,19,19,37,5,12,12,37,5,12,12,37,5,12,12,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_18 : localRow 6 868195895328 [37968145,90921091,105330920,93530713,105334672,93541633,181347232,200984264,134663258,99273803,114240160,125189201,19,19,19,19,134670594,99281027,12,12,114251080,125200065,12,12,107899522,110226050,12,12,19,19,19,19,136796432,5,116337312,5,116348232,5,173482840,5,29,5,29,5,19,19,19,19,37,5,12,12,37,5,12,12,29,5,12,12,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_19 : localRow 6 174525646880 [40065297,111535429,111622376,194692808,105011146,95245252,92980184,190432130,105041169,92953731,95333536,190462608,19,19,19,19,140961602,181003140,12,12,101606785,177300355,12,12,28,28,12,12,19,19,19,19,140990736,5,181090976,5,21,5,21,5,101665480,5,177416856,5,19,19,19,19,120281352,5,12,12,21,5,12,12,28,28,12,12,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_20 : localRow 6 732871395360 [42162449,99017988,99047136,190011080,107374466,176841603,124736336,196760833,107432720,124708994,176900760,196789960,19,19,19,19,143058754,172680003,12,12,118416705,175235970,12,12,28,28,12,12,19,19,19,19,143087888,5,172710040,5,21,5,21,5,118446280,5,175323792,5,19,19,19,19,37,5,12,12,21,5,12,12,28,28,12,12,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_21 : localRow 6 450536146976 [44259601,101115588,101144288,210981466,107697992,177136450,177165136,198886664,107698440,177137794,177166480,198887112,109795592,127297217,127354568,203081416,145156354,183428228,12,12,20,20,12,12,28,28,12,12,20,20,12,12,145185040,5,183456928,5,21,5,21,5,29,5,29,5,21,5,21,5,122902216,5,12,12,20,20,12,12,28,28,12,12,20,20,12,12] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_22 : localRow 6 869274094624 [46356753,84044491,109528808,191523417,109528976,191523585,126301600,205178568,117624081,208297091,11,11,19,19,11,11,117631249,208300675,12,12,20,20,12,12,89025224,206695042,11,11,19,19,11,11,151476496,5,174540520,5,174540688,5,187638688,5,29,5,11,11,19,19,11,11,37,5,12,12,20,20,12,12,29,5,11,11,19,19,11,11] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_23 : localRow 6 106334261280 [48453905,133096020,133096034,148267610,133125448,112415490,112415504,96096410,133126344,112416386,112416400,96096858,148326088,96126657,96126664,213567176,153805411,141484628,141484642,150364762,20,20,20,20,28,28,28,28,20,20,20,20,153835784,5,13,5,141514056,5,13,5,141514952,5,13,5,150423240,5,13,5,139679432,5,13,5,20,20,20,20,28,28,28,28,20,20,20,20] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_24 : localRow 6 664680009760 [50551057,135193172,135193186,150135386,135222600,114512642,114512656,179724442,135223496,114513538,114513552,179724890,150165192,179783361,179783368,215664328,155902563,143581780,143581794,152461914,20,20,20,20,28,28,28,28,20,20,20,20,155932936,5,13,5,143611208,5,13,5,143612104,5,13,5,152520392,5,13,5,37,5,13,5,20,20,20,20,28,28,28,28,20,20,20,20] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_25 : localRow 6 381279277088 [52648209,105600644,105600672,95638106,141248392,181880065,181880072,211470024,134957832,99568258,99568272,85637201,149891912,177682625,177682632,209369288,139417800,120804483,120804504,179495514,20,20,20,20,28,28,28,28,20,20,20,20,158030088,5,13,5,168777032,5,13,5,29,5,13,5,29,5,13,5,145970888,5,13,5,20,20,20,20,28,28,28,28,20,20,20,20] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_26 : localRow 6 242699735072 [54745361,130762373,130762408,97985123,130762632,97985347,97985368,83530074,154352328,141765251,141765272,102176858,141765384,102177026,102177040,87722257,154359496,141776003,141776024,102187610,141776136,102187778,102187792,87736593,28,28,28,28,28,28,28,28,160389320,5,13,5,21,5,13,5,158546632,5,13,5,21,5,13,5,158553800,5,13,5,21,5,13,5,28,28,28,28,28,28,28,28] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_27 : localRow 6 801045483552 [56842513,137319556,137319584,116609626,137319752,116609794,116609808,87507217,158288584,169293954,169293968,183973969,169294024,183974081,183974088,217761480,156456648,143873155,143873176,118706778,143873288,118706946,118706960,89833745,28,28,28,28,28,28,28,28,162486472,5,13,5,21,5,13,5,166935240,5,13,5,21,5,13,5,37,5,13,5,21,5,13,5,28,28,28,28,28,28,28,28] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_28 : localRow 6 1073809461280 [58939665,162739333,162739368,167191139,162739592,167191363,167191384,171381082,162740936,167192707,167192728,171382874,167192840,171383042,171383056,186059025,162748104,167199875,167199896,171393626,167200008,171393794,171393808,186073361,167200456,171394690,171394704,186074705,171394760,186074817,186074824,219858632,165103304,5,13,5,21,5,13,5,29,5,13,5,21,5,13,5,37,5,13,5,21,5,13,5,29,5,13,5,21,5,13,5] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_29 : localRow 6 518718754848 [61036817,115820229,115820264,213337800,143345544,173225345,173225352,209139016,143346440,173226689,173226696,209139912,151989064,175581441,175581448,207268104,145447176,183719043,183719064,215434952,20,20,20,20,28,28,28,28,20,20,20,20,166418696,5,13,5,21,5,13,5,29,5,13,5,21,5,13,5,171136712,5,13,5,20,20,20,20,28,28,28,28,20,20,20,20] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_30 : localRow 6 243245127712 [63133969,92489421,113719528,189732970,113723280,189744002,124204448,192586584,120015576,200489553,179251872,196291161,19,19,19,19,120019216,200496833,12,12,179262792,196302081,12,12,28,28,12,12,19,19,19,19,168253712,5,13,5,21,5,13,5,183192216,5,13,5,19,19,19,19,183195912,5,12,12,21,5,12,12,28,28,12,12,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_31 : localRow 6 519255627808 [65231121,86202060,117917416,208622178,117917584,208622402,174805848,202851088,117918480,208623746,174807192,202851984,174807304,202852040,188171976,221955784,122116368,217273475,12,12,20,20,12,12,28,28,12,12,20,20,12,12,170350864,5,13,5,21,5,13,5,29,5,13,5,21,5,13,5,185816776,5,12,12,20,20,12,12,28,28,12,12,20,20,12,12] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_32 : localRow 6 664682140200 [67328273,176313054,176313523,197780076,176342986,195179981,10,10,176344337,3,195181801,3,197868360,3,10,10,172156067,208036061,208036971,202203756,20,20,10,10,28,3,28,3,20,3,10,10,172185873,5,13,5,208095106,5,10,10,208096016,3,13,3,202320712,3,10,10,37,5,13,5,20,20,10,10,28,3,28,3,20,3,10,10] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_33 : localRow 6 450271938096 [69425425,125938510,126011121,203568309,174209994,201698244,10,10,174210442,201698692,11,11,205929858,221060484,10,10,174254353,4,201778912,4,20,4,10,10,28,4,11,11,20,4,10,10,174283025,5,201807584,5,21,5,10,10,29,5,11,11,21,5,10,10,206002448,4,221205664,4,20,4,10,10,28,4,11,11,20,4,10,10] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_34 : localRow 6 104434373680 [71522577,180426662,180433844,209991029,180462572,210077157,210084332,197988844,180538571,199376077,11,11,19,19,11,11,180545753,4,199386857,4,20,4,20,4,210135642,4,11,11,19,19,11,11,180574481,5,13,5,199444369,5,13,5,210193154,5,11,11,19,19,11,11,210196752,4,13,4,20,4,20,4,198138056,4,11,11,19,19,11,11] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_35 : localRow 6 243513563184 [73619729,123913934,123913969,190985397,178410458,195715467,195715481,204595601,178441370,195775051,195775065,204683857,19,19,19,19,182642513,4,12,4,214885704,4,12,4,28,4,12,4,19,19,19,19,182671633,5,13,5,21,5,13,5,214915272,5,13,5,19,19,19,19,216750344,4,12,4,21,4,12,4,28,4,12,4,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_36 : localRow 6 519524063280 [75716881,88299212,88299233,206262883,88299345,206263107,206263128,221466897,88299793,206264451,206264472,221468241,206264584,221468353,221468360,224052936,184740113,4,12,4,20,4,12,4,28,4,12,4,20,4,12,4,184768785,5,13,5,21,5,13,5,29,5,13,5,21,5,13,5,219371208,4,12,4,20,4,12,4,28,4,12,4,20,4,12,4] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl6_37 : localRow 6 242412821560 [77814033,186753958,186753972,220308341,186754028,220308453,220308460,223154668,186830097,3,11,3,19,3,11,3,186837265,4,12,4,20,4,12,4,220359441,3,11,3,19,3,11,3,186865937,5,13,5,21,5,13,5,220416785,3,11,3,19,3,11,3,220420369,4,12,4,20,4,12,4,223303880,3,11,3,19,3,11,3] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem rows6 (m : ℕ) (hm : m ∈ cats 6) : ∃ cs, localRow 6 m cs := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, cl6_0⟩
  · exact ⟨_, cl6_1⟩
  · exact ⟨_, cl6_2⟩
  · exact ⟨_, cl6_3⟩
  · exact ⟨_, cl6_4⟩
  · exact ⟨_, cl6_5⟩
  · exact ⟨_, cl6_6⟩
  · exact ⟨_, cl6_7⟩
  · exact ⟨_, cl6_8⟩
  · exact ⟨_, cl6_9⟩
  · exact ⟨_, cl6_10⟩
  · exact ⟨_, cl6_11⟩
  · exact ⟨_, cl6_12⟩
  · exact ⟨_, cl6_13⟩
  · exact ⟨_, cl6_14⟩
  · exact ⟨_, cl6_15⟩
  · exact ⟨_, cl6_16⟩
  · exact ⟨_, cl6_17⟩
  · exact ⟨_, cl6_18⟩
  · exact ⟨_, cl6_19⟩
  · exact ⟨_, cl6_20⟩
  · exact ⟨_, cl6_21⟩
  · exact ⟨_, cl6_22⟩
  · exact ⟨_, cl6_23⟩
  · exact ⟨_, cl6_24⟩
  · exact ⟨_, cl6_25⟩
  · exact ⟨_, cl6_26⟩
  · exact ⟨_, cl6_27⟩
  · exact ⟨_, cl6_28⟩
  · exact ⟨_, cl6_29⟩
  · exact ⟨_, cl6_30⟩
  · exact ⟨_, cl6_31⟩
  · exact ⟨_, cl6_32⟩
  · exact ⟨_, cl6_33⟩
  · exact ⟨_, cl6_34⟩
  · exact ⟨_, cl6_35⟩
  · exact ⟨_, cl6_36⟩
  · exact ⟨_, cl6_37⟩

end

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem smallRows (k m : ℕ) (hk : k ≤ 6) (hm : m ∈ cats k) :
    ∃ cs, localRow k m cs := by
  interval_cases k
  · exact rows0 m hm
  · exact rows1 m hm
  · exact rows2 m hm
  · exact rows3 m hm
  · exact rows4 m hm
  · exact rows5 m hm
  · exact rows6 m hm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem neighborCode {k : ℕ} (p : Fin k → Bool) :
    ∃ n : Fin (2^k), ∀ i : Fin k, n.val.testBit i.val = p i := by
  induction k with
  | zero =>
    exact ⟨⟨0, by decide⟩, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨n, he⟩ := ih (fun i => p i.succ)
    let a := 2*n.val + (p 0).toNat
    have hb : (p 0).toNat ≤ 1 := by cases p 0 <;> decide
    have ha : a < 2^(k+1) := by
      unfold a
      rw [pow_succ]
      omega
    refine ⟨⟨a, ha⟩, ?_⟩
    intro i
    induction i using Fin.cases with
    | zero =>
      change a.testBit 0 = p 0
      rw [Nat.testBit_zero]
      unfold a
      cases p 0 <;> simp
    | succ i =>
      change a.testBit i.val.succ = p i.succ
      rw [Nat.testBit_succ, show a/2 = n.val by unfold a; omega]
      exact he i

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem checkExtension {k m p c : ℕ} (h : validStep k m p c)
    (hi : ∀ i j : Fin k, p.testBit i.val = true → p.testBit j.val = true →
        m.testBit (i.val*7+j.val) = true → False) :
    ∃ b ∈ cats (k+1), ∃ e : Fin (k+1) ≃ Fin (k+1), ∀ i j,
      extensionBit k m p i.val j.val = b.testBit ((e i).val*7+(e j).val) := by
  unfold validStep at h
  split at h
  · obtain ⟨h₁,h₂,u,v,w⟩ := h
    exact (hi ⟨_, h₁⟩ ⟨_, h₂⟩ u v w).elim
  · split at h
    · contradiction
    · next b he =>
      have inj : Function.Injective (newNumber k c) := fun i j => (h i j).1
      exact ⟨b, List.mem_of_getElem? he, Equiv.ofBijective _ inj.bijective_of_finite,
        fun i j => (h i j).2⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem classify {k : ℕ} (hk : k ≤ 7) (G : SimpleGraph (Fin k)) (hg : G.CliqueFree 3) :
    ∃ m ∈ cats k, ∃ e : Fin k ≃ Fin k, ∀ i j,
      G.Adj (e i) (e j) ↔ m.testBit (i.val * 7 + j.val) = true := by
  classical
  induction k with
  | zero => exact ⟨0, by simp [cats], Equiv.refl _, fun i => Fin.elim0 i⟩
  | succ k ih =>
    let H := G.comap (Fin.castSuccEmb : Fin k ↪ Fin (k+1))
    have ht : H.CliqueFree 3 :=
      SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap Fin.castSuccEmb G).isContained hg
    obtain ⟨m, hm, e, he⟩ := ih (by omega) H ht
    obtain ⟨cs, hc⟩ := smallRows k m (by omega) hm
    obtain ⟨p, hp⟩ := neighborCode fun i : Fin k => decide (G.Adj (Fin.last k) (e i).castSucc)
    have tag (i : Fin k) : G.Adj (Fin.last k) (e i).castSucc ↔ p.val.testBit i.val = true := by
      rw [hp, decide_eq_true_eq]
    have old (i j : Fin k) :
        G.Adj (e i).castSucc (e j).castSucc ↔ m.testBit (i.val*7+j.val) = true := he i j
    obtain ⟨b, hb, d, hd⟩ := checkExtension (hc p) (by
      intro i j hi hj ha
      have had := (old i j).mpr ha
      exact G.isIndepSet_neighborSet_of_triangleFree hg (Fin.last k)
        ((tag i).mpr hi) ((tag j).mpr hj) had.ne had)
    let w : Fin (k+1) → Fin (k+1) :=
      Fin.lastCases (Fin.last k) (fun i => (e i).castSucc)
    have inj : Function.Injective w := by
      intro i j
      have hlast (a : Fin k) : Fin.last k ≠ a.castSucc := by
        intro h
        exact a.isLt.ne (congrArg Fin.val h.symm)
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [w, hlast]
    let W := Equiv.ofBijective w inj.bijective_of_finite
    have whole (i j : Fin (k+1)) :
        G.Adj (W i) (W j) ↔ extensionBit k m p i.val j.val = true := by
      change G.Adj (w i) (w j) ↔ _
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => simp [w,extensionBit]
        | cast j => simpa [w,extensionBit,j.isLt.ne] using tag j
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa [w,extensionBit,i.isLt.ne] using ((G.adj_comm _ _).trans (tag i))
        | cast j => simpa [w,extensionBit,i.isLt.ne,j.isLt.ne] using old i j
    refine ⟨b, hb, d.symm.trans W, ?_⟩
    intro i j
    change G.Adj (W (d.symm i)) (W (d.symm j)) ↔ _
    rw [whole, hd, d.apply_symm_apply, d.apply_symm_apply]

end Small12

namespace Small12

def cores : List ℕ := [6231260026156885831025469454673490759255616,
  4257633604409739958294976750687055520728832,
  168919678116674751369662823176564063341696,
  473900440081264165508339146232263034801664,
  168996823667273460843342459689084627717632,
  81698374393406189442099979252063388962560,
  125281092832681347616004974954578023550720,
  168842554655438085573268881707572306382592]

/- A node asks whether the indicated fiber has a second copy (bits
0 through 11) or a third copy (bits 12 through 23). A successful leaf
gives the ten images, encoded as base-12 digits, low digit first. A
failure leaf certifies that the remaining capacity is less than 18. -/
private inductive CoverPlan where
  | S (bit : ℕ) (yes no : CoverPlan)
  | H (code : ℕ)
  | F
open CoverPlan

private def dst (c i : ℕ) : ℕ := c / 12^i % 12

private def need (a i : ℕ) : ℕ :=
  if a.testBit (i+12) then 3 else if a.testBit i then 2 else 1

private def room (b i : ℕ) : ℕ :=
  if b.testBit i then 1 else if b.testBit (i+12) then 2 else 3

private def total (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total p n + p n

private def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every p n && p n

private def allowed (m c : ℕ) : Bool :=
  every (fun j => every (fun i =>
    (618970019714747783169716278 : ℕ).testBit (i*10+j) ||
    !(m.testBit (dst c i * 12 + dst c j))) j) 10

private def fits (a c : ℕ) : Bool :=
  every (fun i => decide (total (fun x => if dst c x = i then 1 else 0) 10 ≤ need a i)) 12

private def checkPlan (m : ℕ) : CoverPlan → ℕ → ℕ → Bool
  | .F, _, b => decide (total (room b) 12 < 18)
  | .H c, a, _ => allowed m c && fits a c
  | .S i l r, a, b =>
    checkPlan m l (a ||| 2^i) b && checkPlan m r a (b ||| 2^i)



set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem total_sum (p : ℕ → ℕ) (n : ℕ) :
    total p n = ∑ i : Fin n, p i := by
  rw [Fin.sum_univ_eq_sum_range p]
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem every_true {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    (i : ℕ) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h.1 hi
    · exact h.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def ask (w : Fin 12 → ℕ) (i : ℕ) : Prop :=
  (if i < 12 then 2 else 3) ≤ w ⟨i%12, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ask_low (w : Fin 12 → ℕ) (i : Fin 12) :
    ask w i.val ↔ 2 ≤ w i := by
  have e : (⟨i.val%12, Nat.mod_lt _ (by decide)⟩ : Fin 12) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [ask, if_pos i.isLt, e]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ask_high (w : Fin 12 → ℕ) (i : Fin 12) :
    ask w (i.val+12) ↔ 3 ≤ w i := by
  have e : (⟨(i.val+12)%12, Nat.mod_lt _ (by decide)⟩ : Fin 12) = i := by
    apply Fin.ext
    change (i.val+12)%12 = i.val
    omega
  simp only [ask, if_neg (by omega : ¬ i.val + 12 < 12), e]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem addBit {p : ℕ → Prop} {a i : ℕ}
    (known : ∀ j, a.testBit j = true → p j) (yes : p i) :
    ∀ j, (a ||| 2^i).testBit j = true → p j := by
  intro j h
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | rfl
  · exact known j h
  · exact yes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def HasMap (m : ℕ) (w : Fin 12 → ℕ) : Prop :=
  ∃ c : Fin 10 → Fin 12,
    (∀ i, ((Finset.univ : Finset (Fin 10)).filter (fun x => c x = i)).card ≤ w i) ∧
    ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
      m.testBit ((c i).val * 12 + (c j).val) = false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem resolvePlan (m : ℕ) (w : Fin 12 → ℕ)
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ 3) (hs : ∑ i, w i = 18)
    (p : CoverPlan) (a b : ℕ) (h : checkPlan m p a b = true)
    (ha : ∀ j, a.testBit j = true → ask w j)
    (hb : ∀ j, b.testBit j = true → ¬ ask w j) : HasMap m w := by
  induction p generalizing a b with
  | S i l r il ir =>
    rw [checkPlan, Bool.and_eq_true] at h
    by_cases hi : ask w i
    · exact il _ _ h.1 (addBit ha hi) hb
    · exact ir _ _ h.2 ha (addBit hb hi)
  | F =>
    rw [checkPlan, decide_eq_true_eq, total_sum] at h
    have le : ∑ i, w i ≤ ∑ i : Fin 12, room b i := by
      apply Finset.sum_le_sum
      intro i _
      unfold room
      split
      · next hi => exact Nat.le_of_not_gt (fun top => hb _ hi ((ask_low w i).mpr top))
      · split
        · next hi => exact Nat.le_of_not_gt (fun top => hb _ hi ((ask_high w i).mpr top))
        · exact (hw i).2
    exact (not_lt_of_ge (hs ▸ le) h).elim
  | H c =>
    rw [checkPlan, Bool.and_eq_true] at h
    let u : Fin 10 → Fin 12 := fun i => ⟨dst c i, Nat.mod_lt _ (by decide)⟩
    refine ⟨u, ?_, ?_⟩
    · intro i
      have cnt := every_true h.2 i.val i.isLt
      rw [decide_eq_true_eq, total_sum] at cnt
      rw [Finset.card_filter]
      refine le_trans (le_trans (le_of_eq ?_) cnt) ?_
      · apply Finset.sum_congr rfl
        intro x _
        simp only [Fin.ext_iff, u]
      · unfold need
        split
        · next hi => exact (ask_high w i).mp (ha _ hi)
        · split
          · next hi => exact (ask_low w i).mp (ha _ hi)
          · exact (hw i).1
    · intro i j lt no
      have e := every_true (every_true h.1 j.val j.isLt) i.val lt
      change m.testBit (dst c i * 12 + dst c j) = false
      simpa only [no, Bool.false_or, Bool.not_eq_true'] using e


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def plan0 : CoverPlan :=
  S 0 (S 1 (S 2 (H 5196165016) (S 11 (H 5198585355) (S 4 (H 5196710486) (S 3 (H 16960904214) (S 9 (H 37047120213) (S 5 (H 21508321829) (S 7 (H 5197505954) (S 6 (H 21543885666) (S 8 (H 37011556376) (S 12 (H 4311967) F)))))))))) (S 2 (S 11 (H 10394199375) (S 5 (H 10392592357) (S 3 (H 16960904214) (S 7 (H 41741622871) (S 6 (H 26309515998) (S 8 (H 10393387693) (S 4 (H 26238388324) (S 9 (H 41812750545) (S 14 (H 11252762660) F))))))))) (S 3 (H 16960904214) (S 11 (S 9 (H 37377569529) (S 7 (H 41961534132) (S 5 (H 294605273) (S 8 (H 37267567152) (S 4 (H 256034728) (S 23 (H 41782375860) (S 12 (H 4311967) (S 6 (S 18 (H 21610935720) F) F)))))))) (S 5 (S 4 (H 22547182674) (S 8 (H 186202580) (S 6 (H 21687212370) (S 17 (H 21608179404) (S 12 (H 4311967) (S 9 (S 7 (H 41991908925) (S 21 (H 37377740412) F)) (S 10 (S 22 (H 56090932911) F) F))))))) (S 12 (H 4311967) (S 9 (S 7 (H 41991908925) (S 8 (H 37297941945) (S 21 (H 37377740412) (S 6 (S 18 (H 21610935720) (S 4 (H 26381179350) F)) (S 4 (S 16 (H 26337958896) F) F))))) (S 4 (S 6 (H 26381179350) (S 7 (H 147632023) (S 16 (H 26337958896) (S 10 (S 22 (H 56057838387) F) F)))) (S 7 (S 19 (H 41961527220) (S 8 (S 20 (H 37267561968) (S 10 (H 39442108282) F)) (S 6 (S 18 (H 21610935720) F) F))) (S 6 (S 18 (H 21610935720) (S 8 (S 20 (H 37267561968) F) F)) F)))))))))) (S 2 (S 1 (S 11 (H 5663000483) (S 6 (H 10825829748) (S 3 (H 16996756625) (S 8 (H 46542817040) (S 4 (H 31004018656) (S 7 (H 46507253203) (S 5 (H 31039582493) (S 9 (H 10826624952) (S 14 (H 11252762660) F))))))))) (S 3 (H 16999514524) (S 11 (S 9 (H 11507230794) (S 8 (H 11468660249) (S 5 (H 11468655065) (S 7 (H 42104669071) (S 6 (H 11507225610) (S 14 (H 11252762660) (S 23 (H 41782375763) (S 4 (S 16 (H 26337958898) F) F)))))))) (S 5 (S 6 (H 28173315532) (S 8 (H 11360252372) (S 4 (H 31147345360) (S 17 (H 11360252369) (S 14 (H 11252762660) (S 9 (S 7 (H 42064107955) (S 21 (H 11507230770) F)) (S 10 (S 22 (H 56090932911) F) F))))))) (S 14 (H 11252762660) (S 9 (S 7 (H 42064107955) (S 6 (H 11398822929) (S 21 (H 11507230770) (S 8 (S 20 (H 11468660213) (S 10 (H 45062227702) F)) (S 4 (S 16 (H 26337958898) F) F))))) (S 4 (S 6 (H 26453378380) (S 16 (H 26337958898) (S 7 (S 19 (H 42104763590) (S 8 (H 46758074935) F)) (S 8 (S 20 (H 11468660213) F) F)))) (S 8 (S 7 (H 46758074935) (S 20 (H 11468660213) (S 6 (S 18 (H 11398822926) F) F))) (S 6 (S 18 (H 11398822926) (S 10 (S 22 (H 56127011835) F) F)) F))))))))) (S 1 (S 3 (H 16996756625) (S 11 (S 7 (H 5843064808) (S 9 (H 37306135981) (S 4 (H 5843059624) (S 8 (H 37374851396) (S 6 (H 5920200714) (S 13 (H 5627168671) (S 23 (H 37016745431) (S 5 (S 17 (H 21608179405) F) F)))))))) (S 4 (S 6 (H 22583283917) (S 7 (H 5734656919) (S 5 (H 31111245845) (S 16 (H 5734656916) (S 13 (H 5627168671) (S 9 (S 8 (H 37334041460) (S 21 (H 37306132525) F)) (S 8 (S 20 (H 37374984097) F) F))))))) (S 13 (H 5627168671) (S 9 (S 8 (H 37334041460) (S 6 (H 5811798033) (S 21 (H 37306132525) (S 7 (S 19 (H 5843064760) (S 10 (H 39475202806) F)) (S 5 (S 17 (H 21608179405) F) F))))) (S 5 (S 6 (H 21723311885) (S 17 (H 21608179405) (S 8 (S 20 (H 37374984097) (S 7 (H 46721975420) F)) (S 10 (S 22 (H 56090932911) F) F)))) (S 7 (S 8 (H 46721975420) (S 19 (H 5843064760) (S 6 (S 18 (H 21610937448) F) F))) (S 6 (S 18 (H 21610937448) (S 10 (S 22 (H 56127011835) F) F)) F)))))))) (S 10 (S 8 (S 9 (H 45062227702) (S 7 (H 39442108282) (S 11 (H 45062227726) (S 5 (S 17 (H 28022043524) (S 20 (H 44792175161) (S 4 (H 27250211290) (S 6 (H 32440369750) (S 3 (H 16960904274) F))))) (S 20 (H 45026397082) (S 6 (S 4 (H 32407275226) (S 3 (H 16996756685) F)) (S 4 (S 3 (H 16927809750) F) F))))))) (S 4 (S 6 (H 32407275226) (S 5 (H 27250211290) (S 3 (H 16927809750) (S 16 (H 22513928616) (S 22 (H 56057838387) (S 7 (S 11 (H 39166641928) (S 19 (H 39166558984) F)) (S 9 (S 11 (H 50616158110) F) F))))))) (S 6 (S 5 (H 32440369750) (S 3 (H 16996756685) (S 18 (H 33765097309) (S 22 (H 56127011835) (S 9 (S 11 (H 50384738298) (S 21 (H 50384696826) F)) (S 7 (S 11 (H 39475202830) F) F)))))) (S 7 (S 9 (H 39475202806) (S 11 (H 39475202830) (S 19 (H 39438606060) (S 5 (S 3 (H 16960904274) F) F)))) (S 5 (S 3 (H 16960904274) (S 22 (H 56090932911) (S 17 (H 28139503464) (S 9 (S 11 (H 50616158110) F) F)))) (S 9 (S 11 (H 50616158110) (S 21 (H 50616116638) F)) (S 3 (S 15 (H 16923170136) F) F))))))) (S 8 (S 11 (S 9 (H 61781766585) (S 7 (H 61740479612) (S 5 (H 44792237369) (S 20 (H 37267567160) (S 23 (H 37267567163) (S 3 (S 6 (H 16996756685) (S 4 (H 16927809750) F)) (S 6 (S 4 (S 18 (H 33757871666) F) F) F))))))) (S 5 (S 3 (H 16960904274) (S 20 (H 44792175161) (S 17 (H 28022043524) (S 7 (S 9 (H 45062227699) (S 19 (H 39381570961) (S 4 (S 16 (H 22503943501) (S 6 (H 22548791496) F)) F))) (S 6 (S 4 (H 22548791496) (S 18 (H 33760608973) F)) (S 9 (S 21 (H 50638236433) F) F)))))) (S 9 (S 7 (H 45062227699) (S 21 (H 50638236433) (S 20 (H 45012661596) (S 3 (S 6 (H 16996756685) (S 4 (H 16927809750) F)) (S 6 (S 18 (H 33614544465) F) F))))) (S 3 (S 4 (H 16927809750) (S 6 (H 16996756685) (S 15 (H 16923170136) F))) (S 7 (S 19 (H 39381570961) (S 20 (H 45007145798) (S 4 (S 16 (H 22396448071) F) F))) (S 4 (S 6 (S 16 (H 22506680808) F) F) F)))))) (S 3 (S 6 (H 16996756685) (S 4 (H 16927809750) (S 5 (H 16960904274) (S 15 (H 16923170136) (S 9 (S 11 (S 7 (H 61743197757) F) F) F))))) (S 7 (S 11 (S 9 (H 61743197757) (S 4 (H 39166641928) (S 23 (H 41961534143) (S 19 (H 41961534139) (S 5 (S 6 (S 17 (H 28135013544) F) F) F))))) (S 4 (S 16 (H 22396448071) (S 19 (H 39166558984) (S 6 (S 5 (H 22548791496) (S 18 (H 33757871666) F)) (S 9 (S 21 (H 50635478534) F) F)))) (S 9 (S 21 (H 50635478534) (S 19 (H 39384328860) (S 6 (S 18 (H 33614544465) F) F))) (S 5 (S 6 (S 17 (H 28135013544) F) F) F)))) (S 6 (S 4 (S 5 (H 22548791496) (S 18 (H 33757871666) (S 16 (H 22506680808) (S 9 (S 11 (H 50384738298) F) F)))) (S 9 (S 11 (H 50384738298) (S 18 (H 33614544465) F)) (S 5 (S 18 (H 33760608973) F) F))) (S 9 (S 11 (S 23 (H 37306135991) (S 21 (H 37306135989) (S 5 (S 4 (S 17 (H 28129538930) F) F) F))) (S 4 (S 5 (S 17 (H 28129538930) F) F) F)) (S 4 (S 5 (S 16 (H 22503943501) F) F) F)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check0 : checkPlan 6231260026156885831025469454673490759255616 plan0 0 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def plan1 : CoverPlan :=
  S 11 (S 6 (S 4 (H 22576090403) (S 7 (H 61705018024) (S 0 (H 33684620532) (S 10 (H 33910821644) (S 8 (H 33910818188) (S 5 (H 61740827213) (S 2 (H 33684620534) (S 18 (H 33767492258) (S 23 (H 61705026652) (S 3 (S 1 (H 16832110334) (S 9 (H 17096617838) F)) (S 1 (S 13 (H 5666721072) F) F))))))))))) (S 7 (S 5 (H 28201953839) (S 0 (H 39310215972) (S 10 (H 39503320845) (S 9 (H 39503319117) (S 4 (H 61705014568) (S 3 (H 39310215975) (S 19 (H 39395824995) (S 23 (H 61705026664) (S 2 (S 1 (H 11239343151) (S 8 (H 11470756131) F)) (S 1 (S 13 (H 5666721072) F) F)))))))))) (S 0 (S 5 (H 27970043483) (S 4 (H 22377274571) (S 12 (H 146193397) (S 23 (H 61705014612) (S 1 (S 8 (H 10862181036) (S 9 (H 15986399280) (S 2 (H 11239343151) (S 3 (H 16832110334) (S 13 (H 5666721072) F))))) (S 2 (S 3 (H 11184092355) (S 8 (H 11470756131) (S 14 (H 11255766339) (S 9 (S 21 (H 50639834333) (S 10 (S 22 (H 56180749314) F) F)) F)))) (S 3 (S 9 (H 17096617838) (S 15 (H 16881628178) (S 10 (S 22 (H 56275259320) (S 8 (S 20 (H 45011501752) F) F)) F))) (S 10 (S 22 (H 56275259320) (S 9 (S 21 (H 50516593429) (S 8 (S 20 (H 45046228718) F) F)) F)) (S 9 (S 8 (S 21 (H 50600179826) F) F) F))))))))) (S 10 (S 4 (H 61865012860) (S 5 (H 61867731005) (S 22 (H 56275259320) (S 23 (H 61865024956) (S 1 (S 3 (H 16832110334) (S 2 (H 11239343151) (S 13 (H 5666721072) (S 8 (S 20 (H 44761990191) (S 9 (H 5919540596) F)) F)))) (S 8 (S 2 (H 11470756131) (S 20 (H 44888011993) (S 9 (S 21 (H 50600179826) (S 3 (H 17096617838) F)) F))) (S 9 (S 3 (H 17096617838) (S 21 (H 50516593429) F)) (S 2 (S 14 (H 11255766339) F) F)))))))) (S 1 (S 2 (H 11239343151) (S 3 (H 16832110334) (S 13 (H 5666721072) (S 8 (S 9 (H 5919540596) (S 4 (H 11040276771) (S 20 (H 44761990191) (S 5 (S 17 (H 28149202522) F) F)))) (S 5 (S 9 (H 16236156782) (S 23 (H 61740827273) (S 17 (H 28149202522) F))) (S 4 (S 23 (H 61705014616) (S 16 (H 22520601802) F)) F)))))) (S 5 (S 3 (H 17096617790) (S 23 (H 61740827273) (S 17 (H 28149202522) (S 2 (S 4 (H 11470756083) (S 8 (H 11470756131) (S 14 (H 11255766339) F))) (S 9 (S 21 (H 48055301198) (S 8 (S 20 (H 45046228718) (S 4 (S 16 (H 22520601802) F) F)) F)) (S 4 (S 16 (H 22520601802) F) F)))))) (S 4 (S 2 (H 11470756083) (S 23 (H 61705014616) (S 16 (H 22520601802) (S 3 (S 9 (H 17096617838) (S 15 (H 16881628178) F)) (S 8 (S 20 (H 42429439347) F) F))))) (S 2 (S 8 (H 11470756131) (S 14 (H 11255766339) (S 3 (S 9 (H 17096617838) F) F))) (S 3 (S 9 (H 17096617838) (S 15 (H 16881628178) F)) (S 8 (S 9 (S 20 (H 45046228718) F) F) F)))))))))) (S 1 (S 2 (H 11239343151) (S 3 (H 16832110334) (S 13 (H 5666721072) (S 0 (S 5 (H 5599766597) (S 4 (H 5597048596) (S 8 (H 10862181036) (S 9 (H 15986399280) (S 12 (H 36878127) (S 6 (S 18 (H 33767492258) (S 10 (S 22 (H 33910821632) (S 7 (S 19 (H 39395824995) F) F)) F)) (S 7 (S 19 (H 39395824995) F) F))))))) (S 9 (S 8 (H 5919540596) (S 5 (H 16236156782) (S 21 (H 5919542324) (S 10 (S 7 (H 39503319105) (S 22 (H 56180749314) (S 4 (S 6 (H 41427822438) F) F))) (S 4 (S 6 (H 41427822438) (S 16 (H 22520601802) F)) (S 6 (S 18 (H 33767492258) F) F)))))) (S 4 (S 8 (H 11040276771) (S 6 (H 41427822438) (S 16 (H 22520601802) (S 7 (S 5 (H 46626422179) (S 19 (H 39395824995) F)) (S 10 (S 22 (H 56323219445) F) F))))) (S 7 (S 5 (H 46626422179) (S 19 (H 39395824995) (S 8 (S 20 (H 44761990191) (S 10 (S 22 (H 39503320833) (S 6 (H 33910818176) F)) F)) (S 10 (S 22 (H 39503320833) F) F)))) (S 8 (S 20 (H 44761990191) (S 10 (S 6 (H 33910818176) (S 22 (H 56144648071) F)) (S 5 (S 17 (H 28149202522) F) F))) (S 6 (S 18 (H 33767492258) (S 5 (S 17 (H 28149202522) F) F)) F))))))))) (S 10 (S 9 (S 5 (H 28292526838) (S 7 (H 39503319105) (S 3 (H 17096617838) (S 22 (H 56180749314) (S 21 (H 50516593429) (S 8 (S 20 (H 45046228718) (S 4 (H 22663926250) (S 2 (H 11470756131) (S 6 (H 33910818176) F)))) (S 4 (S 6 (H 32908244496) (S 2 (H 11470756083) (S 16 (H 22520601802) F))) (S 2 (S 14 (H 11255766339) (S 0 (S 6 (H 11192246790) F) F)) (S 6 (S 18 (H 33767492258) F) F))))))))) (S 4 (S 6 (H 32908244496) (S 8 (H 22663926250) (S 2 (H 11470756083) (S 22 (H 56323219445) (S 16 (H 22520601802) (S 5 (S 7 (H 38536826076) (S 3 (H 17096617790) (S 17 (H 28149202522) F))) (S 0 (S 12 (H 36878163) (S 3 (S 7 (H 16784747863) F) F)) (S 3 (S 15 (H 16881628178) F) F)))))))) (S 5 (S 7 (H 38536826076) (S 3 (H 17096617790) (S 22 (H 56323487440) (S 17 (H 28149202522) (S 8 (S 6 (H 33910818176) (S 2 (H 11470756131) (S 20 (H 44888011993) F))) (S 0 (S 12 (H 37146158) (S 6 (S 2 (H 11192246790) F) F)) (S 6 (S 18 (H 33767492258) F) F))))))) (S 8 (S 6 (H 33910818176) (S 2 (H 11470756131) (S 20 (H 44888011993) (S 22 (H 56144648071) (S 3 (S 15 (H 16881628178) (S 7 (S 0 (H 16784747863) F) F)) (S 7 (S 19 (H 39395824995) F) F)))))) (S 7 (S 22 (H 39503320833) (S 19 (H 39395824995) (S 0 (S 3 (H 16784747863) (S 12 (H 109346053) (S 6 (S 2 (H 11192246790) F) F))) (S 6 (S 18 (H 33767492258) (S 3 (S 15 (H 16881628178) (S 2 (S 14 (H 11255766339) F) F)) F)) (S 3 (S 15 (H 16881628178) F) F))))) (S 6 (S 22 (H 33910821632) (S 18 (H 33767492258) (S 0 (S 2 (H 11192246790) (S 12 (H 73246393) F)) (S 3 (S 15 (H 16881628178) F) F)))) (S 3 (S 15 (H 16881628178) (S 2 (S 0 (H 11184092355) F) F)) (S 2 (S 14 (H 11255766339) F) F)))))))) (S 3 (S 5 (H 17096617790) (S 9 (H 17096617838) (S 15 (H 16881628178) (S 0 (S 2 (H 11184092355) (S 7 (H 16784747863) (S 12 (H 37146134) (S 4 (S 6 (H 22576090392) (S 16 (H 22520601802) F)) (S 8 (S 20 (H 45011501752) F) F))))) (S 8 (S 2 (H 11470756131) (S 20 (H 45011501752) (S 6 (S 4 (H 32907720696) (S 18 (H 33767492258) F)) (S 4 (S 16 (H 22520601802) F) F)))) (S 4 (S 2 (H 11470756083) (S 16 (H 22520601802) (S 6 (S 7 (H 51847534876) F) F))) (S 7 (S 19 (H 39395824995) (S 6 (S 18 (H 33767492258) F) F)) F))))))) (S 2 (S 4 (H 11470756083) (S 8 (H 11470756131) (S 14 (H 11255766339) (S 0 (S 6 (H 11192246790) (S 12 (H 36878139) (S 7 (S 5 (H 28201953828) (S 19 (H 39395824995) F)) (S 5 (S 17 (H 28149202522) F) F)))) (S 5 (S 17 (H 28149202522) (S 7 (S 9 (H 38536570116) (S 6 (H 51883098713) F)) (S 9 (S 21 (H 50639834333) F) F))) (S 7 (S 19 (H 39395824995) (S 9 (S 21 (H 50639834333) F) F)) F)))))) (S 7 (S 19 (H 39395824995) (S 5 (S 6 (H 51883098713) (S 9 (H 38536570116) (S 0 (H 28201953828) (S 17 (H 28149202522) (S 4 (S 16 (H 22520601802) F) F))))) (S 4 (S 6 (H 51847534876) (S 16 (H 22520601802) (S 0 (S 12 (H 36878163) (S 8 (S 20 (H 42429439347) (S 9 (S 21 (H 50641899205) F) F)) F)) (S 9 (S 21 (H 50641899205) F) F)))) (S 9 (S 21 (H 50641899205) (S 6 (S 18 (H 33767492258) (S 0 (S 12 (H 73246393) (S 8 (S 20 (H 45013300201) F) F)) F)) (S 0 (S 12 (H 109346053) F) F))) (S 6 (S 18 (H 33767492258) (S 0 (S 12 (H 73246393) F) F)) F))))) (S 4 (S 16 (H 22520601802) (S 6 (S 8 (H 32907720696) (S 0 (H 22576090392) (S 18 (H 33767492258) (S 5 (S 17 (H 28149202522) F) F)))) (S 5 (S 17 (H 28149202522) (S 0 (S 12 (H 36878163) (S 8 (S 20 (H 42429439347) (S 9 (S 21 (H 48055301198) F) F)) F)) (S 9 (S 21 (H 48055301198) F) F))) (S 8 (S 20 (H 42429439347) (S 9 (S 21 (H 50600179826) F) F)) F)))) (S 5 (S 17 (H 28149202522) (S 9 (S 21 (H 48055301198) (S 6 (S 18 (H 33767492258) (S 0 (S 12 (H 37146158) (S 8 (S 20 (H 45013300201) F) F)) F)) (S 8 (S 20 (H 45046228718) F) F))) (S 6 (S 18 (H 33767492258) (S 0 (S 12 (H 37146158) F) F)) F))) (S 6 (S 18 (H 33767492258) (S 8 (S 20 (H 45013300201) (S 9 (S 21 (H 50600179826) F) F)) F)) (S 9 (S 8 (S 21 (H 50600179826) F) F) F)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check1 : checkPlan 4257633604409739958294976750687055520728832 plan1 0 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def plan2 : CoverPlan :=
  S 0 (S 2 (S 1 (H 5196414557) (S 3 (H 16773876722) (S 4 (H 22364446178) (S 6 (H 10392849973) (S 10 (H 21540907198) (S 8 (H 20675507516) (S 7 (H 16381121239) (S 9 (H 10393656529) (S 5 (H 15515721557) (S 12 (H 36883769) F)))))))))) (S 1 (S 8 (H 5197774658) (S 3 (H 16773876722) (S 4 (H 22364446178) (S 7 (H 15983985223) (S 9 (H 20711071341) (S 6 (H 15551285382) (S 5 (H 5196968102) (S 10 (H 21143771182) (S 13 (H 5627412460) F))))))))) (S 3 (H 16773876722) (S 4 (H 22364446178) (S 12 (H 36883769) (S 5 (S 6 (H 190139394) (S 8 (H 183714404) (S 7 (H 31576793251) (S 17 (H 15516528542) (S 9 (S 10 (H 42472653958) (S 21 (H 20713217581) F)) (S 10 (S 22 (H 42286967832) F) F)))))) (S 9 (S 10 (H 42472653958) (S 6 (H 222284961) (S 8 (H 299879385) (S 21 (H 20713217581) (S 7 (S 19 (H 26770985796) F) F))))) (S 10 (S 8 (H 47166620938) (S 22 (H 42286967832) (S 7 (S 19 (H 26770985796) (S 6 (H 26882826271) F)) (S 6 (S 18 (H 15552629785) F) F)))) (S 6 (S 7 (H 26882826271) (S 18 (H 15552629785) (S 8 (S 20 (H 20677116338) F) F))) (S 7 (S 19 (H 26770985796) (S 8 (S 20 (H 20677116338) F) F)) F)))))))))) (S 2 (S 1 (S 4 (H 22397540702) (S 3 (H 16806971246) (S 7 (H 10826087364) (S 9 (H 21505343373) (S 5 (H 15912857573) (S 8 (H 21072643532) (S 10 (H 10826893920) (S 6 (H 16345557414) (S 13 (H 5627412460) F))))))))) (S 4 (H 22433393113) (S 3 (H 16842823657) (S 14 (H 11253008176) (S 10 (S 9 (H 11515465126) (S 7 (H 11434905310) (S 8 (H 47238819968) (S 22 (H 21576187992) (S 5 (S 6 (H 36342959261) (S 17 (H 31498008974) F)) (S 6 (S 18 (H 16412842153) F) F)))))) (S 6 (S 5 (H 36342959261) (S 9 (H 11396334753) (S 7 (H 11405725135) (S 18 (H 16412842153) (S 8 (S 20 (H 47013991010) F) F))))) (S 5 (S 7 (H 31648992281) (S 17 (H 31498008974) (S 8 (S 20 (H 47013991010) (S 9 (H 51932786948) F)) (S 9 (S 21 (H 21573429949) F) F)))) (S 9 (S 8 (H 51932786948) (S 21 (H 21573429949) (S 7 (S 19 (H 16415600196) F) F))) (S 7 (S 19 (H 16415600196) (S 8 (S 20 (H 47013991010) F) F)) F))))))))) (S 1 (S 4 (H 22397540702) (S 3 (H 16806971246) (S 13 (H 5627412460) (S 7 (S 5 (H 5779882435) (S 10 (H 5847880414) (S 6 (H 26918925786) (S 19 (H 15985867044) (S 9 (S 8 (H 51896687433) (S 21 (H 42284211517) F)) (S 8 (S 20 (H 21107595554) F) F)))))) (S 8 (S 9 (H 51896687433) (S 5 (H 5770739300) (S 10 (H 5889622426) (S 20 (H 21107595554) (S 6 (S 18 (H 26768229481) F) F))))) (S 9 (S 10 (H 42508753473) (S 21 (H 42284211517) (S 6 (S 18 (H 26768229481) (S 5 (H 36306859746) F)) (S 5 (S 17 (H 15947007758) F) F)))) (S 5 (S 6 (H 36306859746) (S 17 (H 15947007758) (S 10 (S 22 (H 21146454840) F) F))) (S 6 (S 18 (H 26768229481) (S 10 (S 22 (H 21146454840) F) F)) F)))))))) (S 9 (S 4 (H 22433393197) (S 11 (S 10 (H 50690664131) (S 8 (H 45070544711) (S 21 (H 50654833643) (S 6 (S 18 (H 33612056289) (S 7 (H 33804903839) (S 5 (H 28184784419) (S 3 (H 16842823705) F)))) (S 5 (S 7 (H 28217878943) (S 3 (H 16806971294) F)) (S 3 (S 7 (H 16845581604) F) F)))))) (S 6 (S 3 (H 16842823705) (S 18 (H 33612056289) (S 21 (H 50382104946) (S 5 (S 7 (H 33804903833) (S 17 (H 28129788073) (S 8 (S 20 (H 44756509493) (S 10 (H 50690664128) F)) F))) (S 10 (S 8 (H 50690664128) (S 22 (H 56263997629) F)) (S 8 (S 20 (H 45007332157) F) F)))))) (S 10 (S 8 (H 50690664128) (S 22 (H 56263997629) (S 21 (H 50638402200) (S 3 (S 7 (H 16845581604) (S 5 (H 16806971294) F)) (S 7 (S 19 (H 39204557230) F) F))))) (S 3 (S 5 (H 16806971294) (S 7 (H 16845581604) (S 15 (H 16806929822) F))) (S 8 (S 20 (H 45007332157) (S 21 (H 50632927586) (S 5 (S 17 (H 27986460836) F) F))) (S 5 (S 7 (S 17 (H 28132525380) F) F) F))))))) (S 7 (S 3 (H 16845581604) (S 5 (S 6 (H 33804903833) (S 11 (H 28217878943) (S 17 (H 28132525380) (S 19 (H 39383716238) (S 4 (S 8 (H 22397540786) (S 10 (H 22436151096) F)) (S 10 (S 22 (H 55974605887) F) F)))))) (S 10 (S 4 (H 22436151096) (S 19 (H 39204557230) (S 22 (H 55974605887) (S 11 (S 8 (H 45103639235) (S 6 (H 33804903839) F)) (S 6 (S 18 (H 33760858116) F) F))))) (S 6 (S 11 (H 33804903839) (S 19 (H 39386453545) (S 18 (H 33760858116) (S 4 (S 8 (H 22397540786) F) F)))) (S 4 (S 8 (H 22397540786) (S 16 (H 22397457842) F)) (S 11 (S 19 (H 39358834223) F) F)))))) (S 3 (S 5 (H 16806971294) (S 6 (H 16842823705) (S 15 (H 16806929822) (S 4 (S 8 (H 22397540786) (S 10 (H 22436151096) F)) (S 10 (S 8 (S 11 (H 45103639235) F) F) F))))) (S 4 (S 8 (H 22397540786) (S 10 (H 22436151096) (S 16 (H 22397457842) (S 6 (S 5 (S 11 (H 28184784419) F) F) F)))) (S 8 (S 5 (S 17 (H 27986460836) (S 20 (H 44756509493) (S 11 (S 10 (H 45103639235) (S 6 (H 28184784419) F)) (S 6 (S 18 (H 33755383502) F) F)))) (S 10 (S 11 (H 45103639235) (S 22 (H 56261260322) F)) (S 11 (S 20 (H 45067443528) F) F))) (S 5 (S 6 (S 11 (H 28184784419) (S 18 (H 33755383502) F)) (S 11 (S 17 (H 28181702676) F) F)) (S 11 (S 6 (S 18 (H 33769072955) F) F) F)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check2 : checkPlan 168919678116674751369662823176564063341696 plan2 0 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def plan3 : CoverPlan :=
  S 8 (S 2 (S 6 (H 31892930017) (S 3 (H 11468797155) (S 4 (H 31825711028) (S 0 (H 76713868) (S 10 (H 11484858490) (S 1 (H 11394798824) (S 20 (H 31892971489) (S 14 (H 11253806833) (S 7 (S 11 (H 39533799452) (S 5 (H 39138655556) (S 19 (H 39390473532) F))) (S 11 (S 23 (H 61773224585) (S 5 (S 9 (H 28293233591) F) F)) (S 5 (S 17 (H 28133845812) F) F))))))))))) (S 7 (S 11 (H 39533799452) (S 5 (H 39138655556) (S 0 (H 15732329269) (S 3 (H 37518795169) (S 20 (H 37662143137) (S 19 (H 39390473532) (S 6 (S 10 (H 33905198864) (S 4 (H 33545637812) (S 18 (H 33761872812) (S 9 (S 1 (H 21289510296) F) F)))) (S 9 (S 1 (H 26485124052) (S 21 (H 38525109948) (S 10 (S 22 (H 56144644876) (S 4 (H 22700732662) F)) F))) (S 4 (S 1 (H 5735443874) (S 16 (H 22507984104) F)) (S 1 (S 13 (H 5627922398) F) F)))))))))) (S 6 (S 10 (H 33905198864) (S 4 (H 33545637812) (S 0 (H 10536715513) (S 20 (H 32036298721) (S 18 (H 33761872812) (S 3 (S 5 (H 37418728772) (S 11 (H 17077359419) (S 1 (H 17020392548) (S 15 (H 16879668541) F)))) (S 9 (S 1 (H 21289510296) (S 21 (H 32899265532) (S 11 (S 23 (H 61773224585) (S 5 (H 28293233591) F)) F))) (S 5 (S 1 (H 5735443886) (S 17 (H 28133845812) F)) (S 1 (S 13 (H 5627922398) F) F))))))))) (S 3 (S 5 (H 37418728772) (S 11 (H 17077359419) (S 1 (H 17020392548) (S 0 (H 76713880) (S 20 (H 37518815905) (S 15 (H 16879668541) (S 10 (S 22 (H 56144644876) (S 9 (S 4 (H 22700732662) F) F)) (S 4 (S 16 (H 22507984104) F) F)))))))) (S 1 (S 5 (H 5735443886) (S 0 (H 43619344) (S 4 (H 5735443874) (S 13 (H 5627922398) (S 11 (S 20 (H 44852449908) (S 23 (H 61773224585) (S 9 (S 21 (H 21289510332) (S 10 (S 22 (H 56144644876) F) F)) F))) (S 10 (S 22 (H 56144644876) (S 20 (H 44816350392) F)) F)))))) (S 9 (S 4 (S 5 (H 22687142225) (S 10 (H 22700732662) (S 0 (H 22577041329) (S 21 (H 32827601916) (S 16 (H 22507984104) (S 11 (S 23 (H 61773224585) F) F)))))) (S 11 (S 23 (H 61773224585) (S 5 (H 28293233591) (S 20 (H 44852449908) (S 21 (H 50516865013) (S 10 (S 22 (H 56144644876) (S 0 (S 12 (H 37376115) F) F)) F))))) (S 10 (S 22 (H 56144644876) (S 21 (H 50480765497) (S 20 (H 44816350392) (S 5 (S 0 (H 28202635053) F) F)))) (S 5 (S 0 (H 28202635053) (S 21 (H 38453446332) F)) (S 0 (S 12 (H 37376115) F) F))))) (S 20 (S 10 (H 44816350392) (S 11 (H 44852449908) (S 0 (H 10536715537) (S 4 (S 16 (H 22507984104) F) F)))) (S 5 (S 17 (H 28133845812) (S 4 (S 0 (H 5304466274) (S 16 (H 22507984104) (S 10 (S 22 (H 32830358232) (S 11 (S 23 (H 38458958964) F) F)) F))) (S 11 (S 23 (H 38458958964) (S 0 (S 12 (H 37376115) (S 10 (S 22 (H 56144644876) F) F)) F)) (S 0 (S 12 (H 37376115) F) F)))) (S 10 (S 22 (H 56144644876) (S 11 (S 23 (H 61773224585) (S 4 (S 16 (H 22507984104) (S 0 (S 12 (H 37376115) F) F)) F)) (S 4 (S 16 (H 22507984104) F) F))) (S 0 (S 12 (H 37376115) (S 11 (S 23 (H 61773224585) F) F)) F)))))))))) (S 9 (S 5 (S 4 (H 22687142225) (S 7 (H 38453404860) (S 1 (H 5735443886) (S 11 (H 28293233591) (S 0 (H 28202635053) (S 3 (H 38319958521) (S 21 (H 38453446332) (S 17 (H 28133845812) (S 6 (S 10 (H 33910882113) (S 2 (H 33586904169) F)) (S 10 (S 22 (H 56144912738) F) F)))))))))) (S 6 (S 4 (H 32827539708) (S 1 (H 21289510296) (S 10 (H 33910882113) (S 2 (H 33586904169) (S 21 (H 32899265532) (S 18 (H 33761872812) (S 7 (S 11 (H 39539482701) (S 3 (H 39179921913) (S 19 (H 39390473532) F))) (S 3 (S 0 (H 76713880) (S 15 (H 16879668541) F)) (S 11 (S 23 (H 61773492447) F) F))))))))) (S 7 (S 1 (H 26485124052) (S 11 (H 39539482701) (S 3 (H 39179921913) (S 21 (H 38525109948) (S 19 (H 39390473532) (S 4 (S 2 (H 32726940777) (S 10 (H 22700732662) (S 0 (H 22577041329) F))) (S 2 (S 0 (H 76713868) (S 14 (H 11253806833) F)) (S 0 (S 12 (H 37376115) F) F)))))))) (S 4 (S 10 (H 22700732662) (S 0 (H 22577041329) (S 1 (H 5735443874) (S 2 (H 32726940777) (S 21 (H 32827601916) (S 16 (H 22507984104) (S 11 (S 23 (H 61773492447) F) F))))))) (S 0 (S 1 (H 43619344) (S 3 (H 76713880) (S 2 (H 76713868) (S 12 (H 37376115) (S 11 (S 21 (H 50516865013) (S 23 (H 61773492447) F)) F))))) (S 21 (S 1 (H 21289510332) (S 11 (H 50516865013) (S 10 (H 50480765497) (S 2 (S 14 (H 11253806833) F) F)))) (S 2 (S 14 (H 11253806833) (S 3 (S 1 (H 5662245484) (S 15 (H 16879668541) (S 11 (S 23 (H 37599492804) (S 10 (S 22 (H 31970643384) F) F)) F))) (S 10 (S 22 (H 31970643384) (S 11 (S 23 (H 61773492447) (S 1 (S 13 (H 5627922398) F) F)) F)) (S 1 (S 13 (H 5627922398) F) F)))) (S 3 (S 15 (H 16879668541) (S 11 (S 23 (H 37599492804) (S 10 (S 22 (H 56144912738) (S 1 (S 13 (H 5627922398) F) F)) F)) (S 1 (S 13 (H 5627922398) F) F))) (S 1 (S 13 (H 5627922398) (S 11 (S 23 (H 61773492447) F) F)) F))))))))) (S 0 (S 1 (H 43619344) (S 2 (H 76713868) (S 3 (H 76713880) (S 12 (H 37376115) (S 4 (S 5 (H 5304466274) (S 6 (H 21286420632) (S 16 (H 22507984104) (S 7 (S 11 (H 39316471511) (S 19 (H 39390473532) F)) (S 10 (S 22 (H 32830358232) F) F))))) (S 7 (S 11 (H 39316471511) (S 5 (H 26482055124) (S 19 (H 39390473532) (S 6 (S 10 (H 33687889942) F) F)))) (S 6 (S 10 (H 33687889942) (S 18 (H 33761872812) (S 5 (S 17 (H 28133845812) F) F))) (S 5 (S 17 (H 28133845812) (S 11 (S 23 (H 38458958964) F) F)) F)))))))) (S 1 (S 4 (H 5735443874) (S 5 (H 5735443886) (S 13 (H 5627922398) (S 2 (S 3 (H 5662245484) (S 6 (H 5807079578) (S 14 (H 11253806833) (S 7 (S 11 (H 39251049563) (S 19 (H 39390473532) F)) (S 10 (S 22 (H 31970643384) F) F))))) (S 7 (S 11 (H 39251049563) (S 3 (H 5842933719) (S 19 (H 39390473532) (S 6 (S 10 (H 33622467994) F) F)))) (S 6 (S 10 (H 33622467994) (S 18 (H 33761872812) (S 3 (S 15 (H 16879668541) F) F))) (S 3 (S 15 (H 16879668541) (S 11 (S 23 (H 37599492804) F) F)) F))))))) (S 5 (S 17 (H 28133845812) (S 7 (S 3 (H 26482055127) (S 4 (H 46621259491) (S 11 (H 38458876020) (S 19 (H 39390473532) (S 6 (S 18 (H 33761872812) (S 2 (S 10 (H 31969456150) F) F)) (S 2 (S 14 (H 11253806833) F) F)))))) (S 6 (S 4 (H 46585695654) (S 18 (H 33761872812) (S 3 (S 2 (H 41780708238) (S 11 (H 37599492732) (S 15 (H 16879668541) F))) (S 10 (S 2 (H 31969456150) (S 22 (H 32902021848) F)) (S 2 (S 14 (H 11253806833) F) F))))) (S 11 (S 3 (H 37599492732) (S 23 (H 38458958964) (S 2 (S 14 (H 11253806833) (S 10 (S 4 (H 31970643312) F) F)) (S 4 (S 16 (H 22507984104) F) F)))) (S 4 (S 16 (H 22507984104) (S 2 (S 10 (H 31970643312) (S 14 (H 11253806833) F)) (S 3 (S 15 (H 16879668541) F) F))) (S 2 (S 14 (H 11253806833) (S 10 (S 22 (H 31970643384) F) F)) F)))))) (S 2 (S 14 (H 11253806833) (S 6 (S 10 (H 31969456150) (S 3 (H 41780708238) (S 4 (H 21286420634) (S 18 (H 33761872812) (S 7 (S 19 (H 39390473532) F) F))))) (S 3 (S 7 (H 41816272075) (S 15 (H 16879668541) (S 4 (S 10 (H 31970643312) (S 16 (H 22507984104) F)) (S 11 (S 23 (H 37599492804) F) F)))) (S 4 (S 10 (H 31970643312) (S 16 (H 22507984104) (S 7 (S 19 (H 39390473532) F) F))) (S 7 (S 19 (H 39390473532) (S 10 (S 22 (H 31970643384) F) F)) F))))) (S 4 (S 16 (H 22507984104) (S 10 (S 6 (H 32830275288) (S 22 (H 32830358232) (S 3 (S 15 (H 16879668541) (S 7 (S 11 (H 37598286551) F) F)) (S 7 (S 19 (H 39390473532) F) F)))) (S 7 (S 19 (H 39390473532) (S 3 (S 11 (H 37598286551) (S 15 (H 16879668541) F)) (S 11 (S 23 (H 38530622580) F) F))) (S 3 (S 15 (H 16879668541) (S 11 (S 23 (H 37599492804) F) F)) F)))) (S 3 (S 15 (H 16879668541) (S 7 (S 11 (H 37598286551) (S 19 (H 39390473532) (S 6 (S 18 (H 33761872812) F) F))) (S 6 (S 18 (H 33761872812) (S 11 (S 23 (H 37599492804) F) F)) F))) (S 6 (S 18 (H 33761872812) (S 7 (S 19 (H 39390473532) (S 10 (S 22 (H 32902021848) F) F)) F)) (S 7 (S 19 (H 39390473532) F) F)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check3 : checkPlan 473900440081264165508339146232263034801664 plan3 0 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def plan4 : CoverPlan :=
  S 10 (S 4 (S 3 (H 22044859608) (S 6 (H 22725650574) (S 9 (H 22727874369) (S 2 (H 11325470449) (S 1 (H 22439957914) (S 0 (H 22472533750) (S 22 (H 22080815832) (S 16 (H 22510660908) (S 8 (S 11 (H 45131568910) (S 7 (H 45131568862) (S 20 (H 45024074930) F))) (S 11 (S 23 (H 61809591965) (S 5 (S 7 (H 38537091888) F) F)) (S 7 (S 19 (H 39395762929) F) F))))))))))) (S 8 (S 7 (H 45131568862) (S 11 (H 45131568910) (S 2 (H 11556601472) (S 6 (H 44165412744) (S 22 (H 56264780259) (S 20 (H 45024074930) (S 1 (S 3 (H 5699608598) (S 5 (H 5699608622) (S 0 (H 5600573714) (S 13 (H 5627944982) F)))) (S 9 (S 3 (H 17104998646) (S 21 (H 50444933665) (S 5 (S 0 (H 27970494488) F) F))) (S 0 (S 5 (H 27970494488) (S 12 (H 36881609) F)) (S 5 (S 17 (H 28149658712) F) F)))))))))) (S 9 (S 3 (H 17104998646) (S 21 (H 50444933665) (S 22 (H 56073245654) (S 11 (S 23 (H 61773492450) (S 7 (H 39539088717) (S 6 (H 33921834179) (S 5 (H 28292984759) (S 0 (S 1 (H 5600573714) (S 2 (H 11193589729) F)) (S 1 (S 13 (H 5627944982) (S 2 (S 14 (H 11253806833) F) F)) F)))))) (S 1 (S 0 (H 5600573714) (S 5 (H 5699608622) (S 7 (H 5928247987) (S 13 (H 5627944982) (S 2 (S 6 (H 11325470473) F) F))))) (S 2 (S 0 (H 11193589729) (S 6 (H 11325470473) (S 14 (H 11253806833) (S 5 (S 7 (H 38536565052) F) F)))) (S 7 (S 5 (H 38536565052) (S 19 (H 39395762929) (S 0 (S 6 (H 33563510503) F) F))) (S 5 (S 17 (H 28149658712) (S 0 (S 12 (H 36881609) (S 6 (S 18 (H 33778508263) F) F)) F)) (S 6 (S 18 (H 33778508263) F) F))))))))) (S 2 (S 6 (H 11325470473) (S 3 (H 21615250500) (S 0 (H 11193589729) (S 22 (H 21615250584) (S 14 (H 11253806833) (S 5 (S 1 (H 5699608622) (S 17 (H 28149658712) (S 11 (S 23 (H 61797665309) (S 7 (H 38537091888) F)) F))) (S 11 (S 23 (H 61809591965) (S 1 (S 13 (H 5627944982) (S 7 (S 19 (H 39395762929) F) F)) F)) (S 7 (S 19 (H 39395762929) F) F)))))))) (S 11 (S 6 (H 33921834179) (S 23 (H 61809591965) (S 22 (H 56145444722) (S 5 (S 7 (H 38537091888) (S 1 (H 5699608622) (S 17 (H 28149658712) (S 3 (S 0 (H 5268631574) F) F)))) (S 1 (S 0 (H 5600573714) (S 3 (H 5699608598) (S 13 (H 5627944982) F))) (S 3 (S 15 (H 16882348776) (S 0 (S 12 (H 36881609) (S 7 (S 19 (H 39395762929) F) F)) F)) (S 7 (S 19 (H 39395762929) F) F))))))) (S 1 (S 3 (H 5699608598) (S 0 (H 5600573714) (S 5 (H 5699608622) (S 13 (H 5627944982) (S 6 (S 22 (H 56264780235) (S 18 (H 33778508263) F)) F))))) (S 3 (S 22 (H 22044984024) (S 15 (H 16882348776) (S 5 (S 7 (H 46620989635) (S 0 (H 5268631574) (S 17 (H 28149658712) F))) (S 7 (S 19 (H 39395762929) (S 6 (S 0 (H 33563510503) F) F)) (S 0 (S 12 (H 36881609) F) F))))) (S 6 (S 18 (H 33778508263) (S 22 (H 56264780235) (S 0 (S 7 (H 33563510503) (S 12 (H 36881609) F)) (S 5 (S 17 (H 28149658712) F) F)))) (S 5 (S 17 (H 28149658712) (S 0 (S 7 (H 28201907460) F) F)) (S 0 (S 12 (H 36881609) F) F)))))))))) (S 7 (S 8 (S 5 (H 28201907468) (S 6 (H 33827769319) (S 9 (H 39539088681) (S 0 (H 39310399104) (S 11 (H 39539092137) (S 1 (H 39310399105) (S 2 (H 44935973798) (S 19 (H 39395762929) (S 20 (H 45024074930) (S 4 (S 16 (H 22510660908) F) F)))))))))) (S 9 (S 5 (H 38536565052) (S 1 (H 5928247987) (S 11 (H 39539088717) (S 21 (H 50636179527) (S 19 (H 39395762929) (S 2 (S 3 (H 21974412393) (S 6 (H 11325470473) (S 0 (H 11193589729) (S 4 (H 11325470449) F)))) (S 3 (S 4 (H 22042124028) (S 0 (H 16915615665) (S 15 (H 16882348776) F))) (S 6 (S 0 (H 33563510503) (S 18 (H 33778508263) F)) (S 4 (S 16 (H 22510660908) F) F))))))))) (S 19 (H 39395762929) (S 0 (S 5 (H 28201907460) (S 6 (H 33563510503) (S 1 (H 5600573714) (S 2 (H 11193589729) (S 12 (H 36881609) (S 3 (S 4 (H 16054955904) (S 15 (H 16882348776) F)) (S 4 (S 16 (H 22510660908) F) F))))))) (S 5 (S 3 (H 46620989635) (S 11 (H 38537091888) (S 1 (H 5699608622) (S 17 (H 28149658712) (S 2 (S 6 (H 11325470473) (S 4 (H 11325470449) F)) (S 6 (S 18 (H 33778508263) F) F)))))) (S 2 (S 6 (H 11325470473) (S 4 (H 11325470449) (S 14 (H 11253806833) (S 3 (S 1 (H 5699608598) (S 15 (H 16882348776) F)) (S 11 (S 23 (H 39539092173) F) F))))) (S 3 (S 1 (H 5699608598) (S 15 (H 16882348776) (S 6 (S 4 (H 51748726515) (S 18 (H 33778508263) F)) (S 4 (S 16 (H 22510660908) F) F)))) (S 6 (S 18 (H 33778508263) (S 11 (S 23 (H 61905063821) (S 4 (S 16 (H 22510660908) (S 1 (S 13 (H 5627944982) F) F)) F)) (S 1 (S 13 (H 5627944982) F) F))) (S 1 (S 13 (H 5627944982) (S 11 (S 23 (H 39539092173) F) F)) F))))))))) (S 0 (S 1 (H 5600573714) (S 2 (H 11193589729) (S 12 (H 36881609) (S 3 (S 4 (H 16054955904) (S 5 (H 5268631574) (S 9 (H 16915615665) (S 15 (H 16882348776) (S 6 (S 8 (H 33827769312) (S 18 (H 33778508263) F)) (S 8 (S 20 (H 45024074930) F) F)))))) (S 8 (S 6 (H 33827769312) (S 5 (H 27970494488) (S 20 (H 45024074930) (S 11 (S 23 (H 45131570638) (S 4 (S 16 (H 22510660908) (S 9 (S 21 (H 22078059516) F) F)) F)) (S 4 (S 16 (H 22510660908) F) F))))) (S 6 (S 4 (H 10464511729) (S 18 (H 33778508263) (S 11 (S 23 (H 61905063821) (S 5 (S 9 (H 28292984759) F) F)) (S 5 (S 17 (H 28149658712) F) F)))) (S 5 (S 17 (H 28149658712) (S 9 (S 11 (H 28292984759) (S 21 (H 50636179503) F)) (S 4 (S 16 (H 22510660908) F) F))) (S 4 (S 16 (H 22510660908) (S 9 (S 21 (H 22078059516) F) F)) F)))))))) (S 3 (S 1 (H 5699608598) (S 15 (H 16882348776) (S 4 (S 9 (H 22042124028) (S 6 (H 51748726515) (S 5 (H 46549860376) (S 2 (H 11325470449) (S 16 (H 22510660908) (S 8 (S 20 (H 45024074930) F) F)))))) (S 9 (S 5 (H 17097338705) (S 2 (H 21974412393) (S 21 (H 22042227708) (S 11 (S 23 (H 61773492450) (S 8 (S 6 (H 44165673588) F) F)) (S 6 (S 18 (H 33778508263) F) F))))) (S 6 (S 2 (H 11325470473) (S 18 (H 33778508263) (S 11 (S 8 (H 44165673588) (S 23 (H 61905063821) F)) (S 5 (S 17 (H 28149658712) F) F)))) (S 5 (S 17 (H 28149658712) (S 11 (S 23 (H 61797665309) (S 8 (S 20 (H 45024074930) (S 2 (S 14 (H 11253806833) F) F)) F)) (S 2 (S 14 (H 11253806833) F) F))) (S 8 (S 20 (H 45024074930) (S 2 (S 14 (H 11253806833) F) F)) F))))))) (S 6 (S 2 (H 11325470473) (S 18 (H 33778508263) (S 11 (S 8 (H 44165673588) (S 23 (H 61905063821) (S 9 (S 5 (H 28292984759) (S 21 (H 50516863285) (S 4 (S 1 (H 16058066304) F) F))) (S 1 (S 5 (H 5699608622) (S 13 (H 5627944982) F)) (S 4 (S 16 (H 22510660908) F) F))))) (S 1 (S 5 (H 5699608622) (S 13 (H 5627944982) (S 4 (S 9 (H 16058066304) (S 8 (H 51819858944) F)) (S 8 (S 20 (H 45024074930) F) F)))) (S 4 (S 8 (H 51819858944) (S 16 (H 22510660908) (S 9 (S 21 (H 22078059516) F) F))) (S 5 (S 17 (H 28149658712) (S 9 (S 21 (H 50636179503) F) F)) F)))))) (S 5 (S 1 (H 5699608622) (S 17 (H 28149658712) (S 9 (S 11 (H 28292984759) (S 21 (H 50636179503) (S 2 (S 4 (H 11325470449) (S 14 (H 11253806833) F)) (S 8 (S 20 (H 45024074930) F) F)))) (S 4 (S 2 (H 11325470449) (S 16 (H 22510660908) (S 11 (S 23 (H 61797665309) F) F))) (S 11 (S 23 (H 61797665309) (S 8 (S 20 (H 45024074930) F) F)) F))))) (S 4 (S 2 (H 11325470449) (S 16 (H 22510660908) (S 9 (S 1 (H 16058066304) (S 21 (H 22078059516) (S 8 (S 20 (H 45024074930) F) F))) (S 8 (S 20 (H 45024074930) (S 11 (S 23 (H 45131570638) F) F)) F)))) (S 8 (S 20 (H 45024074930) (S 11 (S 23 (H 45131570638) (S 1 (S 13 (H 5627944982) (S 9 (S 21 (H 16058066364) (S 2 (S 14 (H 11253806833) F) F)) F)) (S 9 (S 21 (H 50516863285) F) F))) (S 1 (S 13 (H 5627944982) (S 9 (S 21 (H 16058066364) F) F)) F))) (S 1 (S 13 (H 5627944982) (S 9 (S 21 (H 16058066364) (S 2 (S 14 (H 11253806833) F) F)) F)) (S 2 (S 14 (H 11253806833) F) F)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check4 : checkPlan 168996823667273460843342459689084627717632 plan4 0 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def plan5 : CoverPlan :=
  S 1 (S 3 (S 8 (H 5883959276) (S 0 (H 5663486340) (S 4 (H 5663486344) (S 10 (H 17074392214) (S 5 (H 16986297329) (S 9 (H 5883959277) (S 6 (H 16986299057) (S 2 (H 5663486342) (S 15 (H 16895234309) (S 13 (H 5633137732) (S 11 (S 23 (H 61912547922) F) F))))))))))) (S 2 (S 4 (H 5663486332) (S 8 (H 10826356788) (S 9 (H 10826624496) (S 0 (H 5663486328) (S 14 (H 11256013587) (S 13 (H 5633137732) (S 11 (S 7 (H 39465485270) (S 23 (H 61912547922) (S 6 (S 10 (H 33837131785) (S 5 (H 61697553618) F)) (S 5 (S 10 (H 56308828025) F) F)))) (S 10 (S 6 (H 33837131785) (S 22 (H 56289672067) (S 5 (S 7 (H 56110509571) F) F))) (S 7 (S 19 (H 39393822156) (S 6 (S 18 (H 33765468540) (S 5 (S 17 (H 28130532844) F) F)) F)) (S 6 (S 18 (H 33765468540) F) F)))))))))) (S 13 (H 5633137732) (S 6 (S 10 (H 33837131785) (S 8 (H 33837131761) (S 18 (H 33765468540) (S 0 (S 12 (H 36879999) (S 5 (H 33729635004) (S 4 (H 5597297284) (S 7 (S 11 (H 39322155156) (S 19 (H 39393822156) (S 9 (S 21 (H 50460084373) F) F))) (S 11 (S 23 (H 61912547922) (S 9 (S 21 (H 50460084373) F) F)) F))))) (S 11 (S 7 (H 61863026202) (S 5 (H 61697553618) (S 23 (H 61912547922) (S 9 (S 21 (H 50460084373) (S 4 (H 22702745783) F)) F)))) (S 7 (S 19 (H 39393822156) (S 4 (S 5 (H 22612160681) (S 9 (H 38103592200) F)) (S 5 (S 17 (H 28130532844) (S 9 (S 21 (H 50460084373) F) F)) F))) (S 4 (S 16 (H 22523587925) (S 9 (S 21 (H 50460084373) (S 5 (S 17 (H 28130800803) F) F)) F)) (S 9 (S 21 (H 50460084373) F) F)))))))) (S 9 (S 8 (H 5883959337) (S 21 (H 50460084373) (S 7 (S 11 (H 39465497366) (S 4 (H 38103592200) (S 19 (H 39393822156) (S 5 (S 0 (H 39322155084) (S 10 (H 56110509571) F)) (S 0 (S 12 (H 36879999) (S 10 (S 22 (H 56289672067) F) F)) F))))) (S 4 (S 0 (H 5597297284) (S 11 (H 22702745783) (S 16 (H 22523587925) (S 5 (S 17 (H 28130800803) (S 10 (S 22 (H 56289672067) F) F)) F)))) (S 11 (S 10 (H 56317042941) (S 23 (H 61912547922) (S 0 (S 12 (H 36879999) (S 5 (S 17 (H 27965308900) F) F)) F))) (S 0 (S 12 (H 36879999) (S 5 (S 17 (H 27965308900) (S 10 (S 22 (H 56289672067) F) F)) F)) (S 10 (S 22 (H 56289672067) F) F))))))) (S 7 (S 19 (H 39393822156) (S 5 (S 0 (H 39322155084) (S 11 (H 39322163796) (S 10 (H 56110509571) (S 4 (H 22612160681) (S 17 (H 28130800839) F))))) (S 11 (S 0 (H 39322155156) (S 8 (H 61873978268) (S 4 (H 38104125900) (S 10 (H 56308828027) F)))) (S 0 (S 4 (H 5597297284) (S 12 (H 36879999) (S 8 (S 20 (H 44831236825) (S 10 (S 22 (H 56289672067) F) F)) F))) (S 8 (S 20 (H 44831236825) (S 10 (S 22 (H 56289672067) (S 4 (S 16 (H 22523587925) F) F)) F)) (S 10 (S 22 (H 56289672067) F) F)))))) (S 0 (S 4 (H 5597297284) (S 12 (H 36879999) (S 10 (S 22 (H 56289672067) (S 11 (S 5 (H 56308828025) (S 8 (H 56317042940) F)) (S 5 (S 17 (H 27965308900) (S 8 (S 20 (H 44831236825) F) F)) F))) (S 11 (S 23 (H 61912547922) (S 8 (S 20 (H 44831236825) (S 5 (S 17 (H 27965308900) F) F)) F)) (S 5 (S 17 (H 27965308900) F) F))))) (S 11 (S 23 (H 61912547922) (S 10 (S 8 (H 56317042940) (S 5 (H 56308828025) (S 22 (H 56289672067) F))) (S 8 (S 20 (H 44831236825) (S 4 (S 16 (H 22523587925) (S 5 (S 17 (H 28130800803) F) F)) F)) (S 5 (S 17 (H 28181681844) F) F)))) (S 10 (S 22 (H 56289672067) (S 8 (S 20 (H 44831236825) (S 5 (S 17 (H 28181681832) (S 4 (S 16 (H 22523587925) F) F)) F)) (S 4 (S 16 (H 22523587925) F) F))) (S 4 (S 16 (H 22523587925) (S 8 (S 20 (H 44831236825) F) F)) F)))))))))) (S 7 (S 11 (S 5 (H 39322163796) (S 9 (H 39465497366) (S 10 (H 56308828027) (S 4 (H 38104125900) (S 0 (H 39322155156) (S 8 (H 61873978268) (S 6 (H 61863026202) (S 2 (H 39465485270) (S 23 (H 61912547922) F))))))))) (S 4 (S 5 (H 22612160681) (S 2 (H 22612164077) (S 9 (H 38103592200) (S 0 (H 22612160676) (S 16 (H 22523587925) (S 19 (H 39393822156) (S 6 (S 10 (H 56308827967) (S 18 (H 33765468540) (S 8 (S 3 (H 32474742636) F) F))) (S 10 (S 22 (H 56289672067) (S 8 (S 3 (H 17074392298) F) F)) (S 3 (S 15 (H 16895234309) F) F))))))))) (S 19 (H 39393822156) (S 10 (S 6 (H 56308827967) (S 5 (H 56110509571) (S 22 (H 56289672067) (S 9 (S 21 (H 50639151685) (S 8 (H 56218008057) (S 2 (H 39465485246) (S 3 (S 15 (H 16895234309) (S 0 (S 12 (H 37394678) F) F)) F)))) (S 3 (S 8 (H 17074392298) (S 15 (H 16895234309) (S 0 (S 12 (H 37394678) (S 2 (H 11184341331) F)) F))) (S 2 (S 14 (H 11256013587) (S 0 (S 12 (H 36880011) (S 8 (S 20 (H 44831236826) F) F)) F)) (S 0 (S 12 (H 73494373) F) F))))))) (S 0 (S 5 (H 39322155084) (S 12 (H 73494373) (S 2 (S 9 (H 39465485246) (S 3 (H 11184341331) (S 14 (H 11256013587) (S 8 (S 20 (H 44831236826) (S 6 (S 18 (H 33765468540) F) F)) F)))) (S 3 (S 6 (H 16986297384) (S 15 (H 16895234309) (S 9 (S 21 (H 50639151685) (S 8 (S 20 (H 44831238554) F) F)) F))) (S 9 (S 21 (H 50639151685) (S 8 (S 20 (H 44780254011) (S 6 (S 18 (H 33765468540) F) F)) F)) (S 6 (S 18 (H 33765468540) F) F)))))) (S 9 (S 2 (H 39465485246) (S 21 (H 50639151685) (S 3 (S 15 (H 16895234309) (S 6 (S 8 (H 32474742636) (S 5 (H 16986297389) F)) (S 5 (S 17 (H 28130532808) (S 8 (S 20 (H 44831238554) F) F)) F))) (S 6 (S 18 (H 33765468540) (S 5 (S 17 (H 28130532844) (S 8 (S 20 (H 45010303850) F) F)) F)) (S 8 (S 20 (H 44780254011) F) F))))) (S 3 (S 15 (H 16895234309) (S 6 (S 5 (H 16986297389) (S 8 (H 32474742636) (S 18 (H 33765468540) F))) (S 5 (S 17 (H 28130532808) (S 2 (S 14 (H 11256013587) (S 8 (S 20 (H 44831236826) F) F)) F)) (S 8 (S 20 (H 44831238554) F) F)))) (S 6 (S 18 (H 33765468540) (S 5 (S 17 (H 28130532844) (S 8 (S 20 (H 45010303850) (S 2 (S 14 (H 11256013587) F) F)) F)) (S 8 (S 20 (H 45010303850) F) F))) (S 2 (S 14 (H 11256013587) (S 8 (S 20 (H 44831236826) F) F)) F))))))))) (S 6 (S 10 (S 8 (H 33837143881) (S 5 (H 33729643704) (S 0 (H 33729635064) (S 9 (H 56317042881) (S 3 (H 32475274620) (S 11 (H 56308834879) (S 18 (H 33765468540) (S 22 (H 56289672067) (S 2 (S 14 (H 11256013587) F) F))))))))) (S 18 (H 33765468540) (S 5 (S 0 (H 33729635004) (S 11 (H 61697553618) (S 3 (H 16986297389) (S 17 (H 28130532844) (S 2 (S 4 (H 22612160621) (S 14 (H 11256013587) (S 8 (S 20 (H 44831236826) (S 9 (H 11506835060) F)) F))) (S 8 (S 20 (H 45010303850) (S 4 (S 16 (H 22523587925) (S 9 (S 21 (H 50460089557) F) F)) F)) (S 4 (S 16 (H 22523587925) F) F))))))) (S 8 (S 3 (H 32474742636) (S 20 (H 45010303850) (S 9 (S 2 (H 11506835060) (S 11 (H 61840883780) (S 21 (H 50408566000) (S 4 (S 16 (H 22523587925) (S 0 (S 12 (H 36880035) F) F)) F)))) (S 2 (S 4 (H 11506835000) (S 14 (H 11256013587) (S 0 (S 12 (H 36880011) (S 11 (S 23 (H 61912547922) F) F)) F))) (S 4 (S 16 (H 22523587925) (S 0 (S 12 (H 36880035) (S 11 (S 23 (H 61912547922) F) F)) F)) (S 0 (S 12 (H 37394714) F) F)))))) (S 0 (S 3 (H 16986297384) (S 12 (H 37394714) (S 4 (S 2 (H 11217684576) (S 16 (H 22523587925) (S 11 (S 9 (H 22702745783) F) F))) (S 2 (S 14 (H 11256013587) (S 9 (S 21 (H 11506836788) (S 11 (S 23 (H 61912547922) F) F)) F)) (S 11 (S 23 (H 61912547922) F) F))))) (S 4 (S 16 (H 22523587925) (S 2 (S 9 (H 11506836728) (S 3 (H 11217684579) (S 11 (H 22702745699) F))) (S 9 (S 11 (H 22702745783) (S 21 (H 50460089557) F)) (S 11 (S 23 (H 61912547922) F) F)))) (S 11 (S 23 (H 61912547922) (S 9 (S 21 (H 50644927285) (S 3 (S 15 (H 16895234309) (S 2 (S 14 (H 11256013587) F) F)) F)) (S 3 (S 15 (H 16895234309) F) F))) (S 2 (S 14 (H 11256013587) (S 3 (S 15 (H 16895234309) F) F)) F)))))))) (S 2 (S 4 (S 9 (H 11506836728) (S 0 (H 11217684576) (S 8 (H 11506835000) (S 5 (H 22612160621) (S 3 (H 11217684579) (S 11 (H 22702745699) (S 16 (H 22523587925) F))))))) (S 14 (H 11256013587) (S 8 (S 9 (H 11506835060) (S 20 (H 44831236826) (S 3 (S 0 (H 11184341331) (S 10 (H 17074392298) (S 15 (H 16895234309) (S 5 (S 17 (H 28130532808) (S 11 (S 23 (H 61912547922) F) F)) F)))) (S 11 (S 10 (H 56317042940) (S 23 (H 61912547922) (S 5 (S 17 (H 28181681844) (S 0 (S 12 (H 36880011) F) F)) F))) (S 0 (S 12 (H 36880011) (S 5 (S 17 (H 27965308900) (S 10 (S 22 (H 56289672067) F) F)) F)) (S 10 (S 22 (H 56289672067) F) F)))))) (S 0 (S 3 (H 11184341331) (S 12 (H 36880011) (S 10 (S 22 (H 56289672067) (S 11 (S 9 (H 56317042941) (S 5 (H 56308828025) F)) (S 9 (S 21 (H 11506836788) (S 5 (S 17 (H 27965308900) F) F)) F))) (S 11 (S 23 (H 61912547922) (S 9 (S 21 (H 11506836788) (S 5 (S 17 (H 27965308900) F) F)) F)) (S 9 (S 21 (H 11506836788) F) F))))) (S 11 (S 23 (H 61912547922) (S 10 (S 9 (H 56317042941) (S 5 (H 56308828025) (S 22 (H 56289672067) F))) (S 9 (S 21 (H 11506836788) (S 3 (S 15 (H 16895234309) (S 5 (S 17 (H 28130532808) F) F)) F)) (S 5 (S 17 (H 28181681844) F) F)))) (S 10 (S 22 (H 56289672067) (S 9 (S 21 (H 11506836788) (S 5 (S 17 (H 28181681832) (S 3 (S 15 (H 16895234309) F) F)) F)) (S 3 (S 15 (H 16895234309) F) F))) (S 3 (S 15 (H 16895234309) (S 5 (S 17 (H 28130532808) F) F)) F))))))) (S 11 (S 23 (H 61912547922) (S 9 (S 10 (H 56317042941) (S 8 (H 61840883780) (S 4 (H 22702745783) (S 21 (H 50644927285) (S 5 (S 17 (H 28181681844) (S 0 (S 3 (H 16787730245) F) F)) (S 3 (S 15 (H 16895234309) F) F)))))) (S 5 (S 10 (H 56308828025) (S 17 (H 28181681844) (S 0 (S 3 (H 16787730245) (S 4 (H 22380250325) (S 12 (H 108847369) F))) (S 8 (S 20 (H 45025120501) (S 4 (S 16 (H 22523587925) (S 3 (S 15 (H 16895234309) F) F)) F)) (S 4 (S 16 (H 22523587925) F) F))))) (S 8 (S 10 (H 56317042940) (S 20 (H 45025120501) (S 4 (S 16 (H 22523587925) (S 0 (S 12 (H 36880035) (S 3 (S 15 (H 16895234309) F) F)) F)) (S 3 (S 15 (H 16895234309) F) F)))) (S 4 (S 16 (H 22523587925) (S 0 (S 12 (H 36880035) (S 3 (S 15 (H 16895234309) (S 10 (S 22 (H 56289672067) F) F)) F)) (S 10 (S 22 (H 56289672067) F) F))) (S 3 (S 15 (H 16895234309) (S 0 (S 12 (H 37394678) F) F)) F)))))) (S 3 (S 15 (H 16895234309) (S 5 (S 0 (H 16787730245) (S 17 (H 28130532808) (S 8 (S 10 (H 17074392298) (S 20 (H 44831238554) (S 9 (S 21 (H 50408566000) (S 4 (S 16 (H 22523587925) F) F)) F))) (S 10 (S 22 (H 56289672067) (S 4 (S 16 (H 22523587925) (S 9 (S 21 (H 50460089557) F) F)) F)) (S 4 (S 16 (H 22523587925) F) F))))) (S 8 (S 10 (H 17074392298) (S 20 (H 44831238554) (S 4 (S 16 (H 22523587925) (S 9 (S 21 (H 50460089557) (S 0 (S 12 (H 37394678) F) F)) F)) (S 9 (S 21 (H 50408566000) F) F)))) (S 4 (S 16 (H 22523587925) (S 0 (S 12 (H 37394678) (S 9 (S 21 (H 50460089557) (S 10 (S 22 (H 56289672067) F) F)) F)) (S 10 (S 22 (H 56289672067) F) F))) (S 10 (S 22 (H 56289672067) (S 9 (S 21 (H 50653453226) F) F)) F))))) (S 10 (S 22 (H 56289672067) (S 9 (S 8 (H 56218008057) (S 21 (H 50653453226) (S 5 (S 17 (H 28181681832) (S 0 (S 4 (H 22380250325) F) F)) (S 4 (S 16 (H 22523587925) F) F)))) (S 5 (S 17 (H 28181681832) (S 0 (S 4 (H 22380250325) (S 12 (H 108847369) F)) (S 8 (S 20 (H 45016575385) F) F))) (S 4 (S 16 (H 22523587925) (S 0 (S 12 (H 36880035) F) F)) F)))) (S 4 (S 16 (H 22523587925) (S 5 (S 0 (H 22380250325) (S 17 (H 28130800803) (S 9 (S 21 (H 50460089557) F) F))) (S 9 (S 21 (H 50460089557) (S 8 (S 20 (H 44780254011) F) F)) F))) (S 0 (S 5 (S 17 (H 27965308900) (S 12 (H 108847369) (S 9 (S 8 (S 20 (H 44780254011) F) F) F))) (S 9 (S 8 (S 21 (H 50408566000) F) F) F)) (S 8 (S 9 (S 20 (H 44780254011) F) F) F)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check5 : checkPlan 81698374393406189442099979252063388962560 plan5 0 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def plan6 : CoverPlan :=
  S 10 (S 11 (S 7 (H 56243240488) (S 8 (H 56204673398) (S 2 (H 56204663030) (S 5 (H 61832978333) (S 6 (H 56204669942) (S 9 (H 56243243944) (S 4 (H 56243235304) (S 3 (H 61794406059) (S 23 (H 61794419883) (S 22 (H 56204676854) (S 1 (S 0 (S 13 (H 5593545796) F) F) F))))))))))) (S 2 (S 8 (H 11484422890) (S 3 (H 11484422830) (S 6 (H 11418482530) (S 4 (S 5 (H 22397227694) (S 16 (H 22397206958) (S 14 (H 11217395848) (S 22 (H 56204642294) (S 7 (H 22636865902) (S 1 (H 11217416560) (S 9 (H 22702806262) F))))))) (S 14 (H 11403188448) (S 22 (H 56204642294) (S 9 (S 7 (H 56243240464) (S 21 (H 50645181145) (S 1 (S 0 (H 11217416556) (S 13 (H 5627635084) (S 5 (H 5781627429) F))) (S 5 (S 17 (H 28132786620) (S 0 (S 12 (H 36629308) F) F)) F)))) (S 0 (S 1 (H 11217416556) (S 12 (H 36629308) (S 7 (S 19 (H 39322321164) (S 5 (H 191882659) F)) F))) (S 1 (S 13 (H 5627635084) (S 5 (S 17 (H 27986974143) (S 7 (S 19 (H 39322329804) F) F)) F)) (S 7 (S 19 (H 39394034904) F) F)))))))))) (S 7 (S 9 (H 56243240464) (S 4 (H 22636865902) (S 6 (H 33930412399) (S 19 (H 39394034904) (S 22 (H 56276254598) (S 0 (S 1 (H 191882611) (S 5 (H 191882659) (S 12 (H 145218589) (S 8 (S 20 (H 45013591129) (S 3 (S 15 (H 16807159620) F) F)) F)))) (S 8 (S 20 (H 45013591129) (S 3 (S 1 (H 5704488044) (S 15 (H 16881311904) (S 5 (S 17 (H 27986970735) F) F))) (S 1 (S 13 (H 5666576436) (S 5 (S 17 (H 27986974143) F) F)) F))) (S 5 (S 17 (H 28130297989) (S 3 (S 1 (H 16807159601) F) F)) (S 1 (S 3 (S 13 (H 5627635096) F) F) F))))))))) (S 8 (S 6 (H 56204669906) (S 9 (H 45109898481) (S 20 (H 45013591129) (S 22 (H 56204652662) (S 1 (S 0 (H 5704488008) (S 3 (H 5704488044) (S 13 (H 5666576436) (S 4 (S 5 (H 22397227693) F) F)))) (S 4 (S 5 (H 22702806214) (S 16 (H 22624519500) (S 0 (S 12 (H 36919755) (S 3 (S 15 (H 16807159620) F) F)) F))) (S 3 (S 15 (H 16881311904) (S 5 (S 0 (H 16773816389) F) F)) (S 5 (S 0 (S 17 (H 27986970732) F) F) F)))))))) (S 4 (S 5 (H 22702806214) (S 9 (H 22702806262) (S 16 (H 22624519500) (S 22 (H 56243214568) (S 0 (S 1 (H 22397227644) (S 12 (H 36919755) (S 6 (S 18 (H 33654902784) (S 3 (H 114743274) F)) F))) (S 1 (S 13 (H 5627922242) (S 6 (S 18 (H 33762444888) (S 3 (S 15 (H 16807159599) F) F)) F)) (S 6 (S 18 (H 33762444888) F) F))))))) (S 0 (S 1 (S 3 (H 16807159596) (S 5 (H 27986970684) (S 9 (H 5781627369) (S 6 (H 114743250) (S 13 (H 5593545796) F))))) (S 6 (S 18 (H 33654902784) (S 3 (H 114743274) (S 22 (H 56204649206) (S 12 (H 73288981) (S 5 (S 17 (H 27986970732) (S 9 (S 21 (H 50501860765) F) F)) F))))) (S 5 (S 3 (H 16773816389) (S 17 (H 27986970732) (S 12 (H 37165166) (S 9 (S 21 (H 50501860765) F) F)))) (S 3 (S 15 (H 16807159620) (S 12 (H 36629320) (S 9 (S 21 (H 50645181145) F) F))) (S 9 (S 21 (H 50645181145) F) F))))) (S 9 (S 21 (H 50645181145) (S 22 (H 56243223208) (S 1 (S 5 (H 5781627429) (S 13 (H 5738506044) (S 3 (S 15 (H 16807159599) (S 6 (S 18 (H 33654907968) F) F)) F))) (S 5 (S 17 (H 28132786620) (S 6 (S 18 (H 33762444888) (S 3 (S 15 (H 16807159625) F) F)) F)) (S 6 (S 18 (H 33762444888) F) F))))) (S 6 (S 18 (H 33762444888) (S 22 (H 56204649206) (S 3 (S 15 (H 16878823273) (S 1 (S 5 (H 16807159601) F) F)) (S 5 (S 1 (S 13 (H 5627922254) F) F) F)))) (S 3 (S 1 (S 5 (H 16807159601) (S 15 (H 16807159599) F)) (S 5 (S 15 (H 16807159625) F) F)) (S 1 (S 5 (S 13 (H 5627922254) F) F) F)))))))))) (S 1 (S 0 (S 3 (H 16807159596) (S 4 (H 22397227644) (S 9 (H 5781627369) (S 6 (H 114743250) (S 5 (H 27986970684) (S 2 (H 11217416556) (S 7 (H 191882611) (S 8 (H 5704488008) (S 13 (H 5593545796) F))))))))) (S 8 (S 3 (H 5704488044) (S 6 (H 44834428585) (S 2 (H 5671393520) (S 9 (S 7 (H 50501846965) (S 21 (H 50501846989) (S 13 (H 5666576436) (S 20 (H 44834428609) (S 5 (H 5781627429) (S 11 (H 45142993005) F)))))) (S 13 (H 5666576436) (S 20 (H 44834428609) (S 5 (S 4 (H 22397227693) (S 17 (H 27986974143) (S 11 (S 23 (H 61832978345) (S 7 (H 28226608943) F)) F))) (S 11 (S 23 (H 61794419859) (S 7 (S 19 (H 39396770484) (S 4 (S 16 (H 22397206957) F) F)) F)) (S 4 (S 16 (H 22397206957) F) F))))))))) (S 5 (S 4 (H 22397227693) (S 9 (H 5781627429) (S 3 (H 16807159601) (S 17 (H 27986974143) (S 13 (H 5627922254) (S 7 (S 11 (H 28226608943) (S 19 (H 39322329804) (S 6 (S 18 (H 33916707206) (S 2 (S 14 (H 11217395845) F) F)) F))) (S 2 (S 14 (H 11217395845) (S 11 (S 23 (H 61832978345) (S 6 (S 18 (H 33654906240) F) F)) F)) (S 11 (S 23 (H 61832978345) F) F)))))))) (S 9 (S 4 (H 5748532905) (S 7 (H 50501846965) (S 13 (H 5738506044) (S 21 (H 50501846989) (S 3 (S 2 (H 11217416581) (S 15 (H 16807159599) (S 11 (S 23 (H 61794406071) (S 6 (H 17008225571) F)) F))) (S 2 (S 14 (H 11217395845) (S 11 (S 23 (H 61832988689) (S 6 (S 18 (H 33654906240) F) F)) F)) (S 11 (S 23 (H 61832988689) F) F))))))) (S 2 (S 3 (H 11217416581) (S 4 (H 11217416560) (S 14 (H 11217395845) (S 13 (H 5627635084) (S 6 (S 18 (H 33654906240) (S 11 (S 7 (H 33963506923) F) F)) (S 11 (S 7 (S 23 (H 61901848311) F) F) F)))))) (S 3 (S 15 (H 16807159599) (S 13 (H 5627635096) (S 11 (S 6 (H 17008225571) (S 23 (H 61794406071) (S 4 (S 16 (H 22397206957) (S 7 (S 19 (H 39322328076) F) F)) F))) (S 6 (S 18 (H 33654907968) (S 4 (S 16 (H 22397206957) (S 7 (S 19 (H 39322328076) F) F)) F)) (S 4 (S 16 (H 22397206957) F) F))))) (S 4 (S 16 (H 22397206957) (S 13 (H 5627922242) (S 7 (S 19 (H 39322328076) (S 11 (S 6 (H 33963506923) F) F)) (S 11 (S 6 (S 18 (H 33765180468) F) F) F)))) (S 7 (S 6 (S 11 (H 33963506923) (S 18 (H 33916707206) F)) (S 11 (S 19 (H 39396770484) F) F)) (S 11 (S 6 (S 23 (H 61794411255) F) F) F))))))))) (S 5 (S 4 (S 7 (H 39322369500) (S 3 (H 27986970723) (S 9 (H 50501852125) (S 0 (H 22397227692) (S 2 (H 22397227694) (S 11 (H 28292549243) (S 17 (H 27986974179) (S 16 (H 22397231150) (S 6 (S 8 (S 20 (H 44834440681) F) F) F))))))))) (S 3 (S 0 (H 16773816389) (S 2 (H 16807159613) (S 11 (S 23 (H 61794406071) (S 15 (H 16807159625) (S 17 (H 27986970735) (S 9 (H 28292549303) (S 6 (H 17008225571) (S 7 (H 28226608943) F)))))) (S 17 (H 27986970735) (S 15 (H 16807159625) (S 8 (S 6 (H 33654949440) (S 20 (H 44834440645) (S 9 (S 7 (H 39322371276) F) F))) (S 7 (S 9 (H 39322371276) (S 19 (H 39322329804) F)) (S 6 (S 18 (H 33654907968) F) F)))))))) (S 7 (S 9 (H 39322371276) (S 11 (H 28226608943) (S 0 (H 191882659) (S 19 (H 39322329804) (S 17 (H 28130297989) (S 6 (S 8 (H 33963506887) (S 18 (H 33916707206) F)) (S 2 (S 8 (S 14 (H 11255737056) F) F) F))))))) (S 11 (S 9 (H 28292549303) (S 23 (H 61832978345) (S 17 (H 28217535516) (S 6 (S 8 (H 61794411219) (S 18 (H 33765180468) (S 0 (S 12 (H 37165166) (S 2 (H 81648750) F)) F))) (S 8 (S 20 (H 45016326709) (S 0 (S 12 (H 37165166) (S 2 (S 14 (H 11217395844) F) F)) F)) (S 0 (S 12 (H 37165166) F) F)))))) (S 0 (S 12 (H 37165166) (S 17 (H 27986970732) (S 6 (S 8 (H 33654944256) (S 2 (H 81648750) (S 18 (H 33654902784) F))) (S 2 (S 14 (H 11217395844) (S 9 (S 21 (H 50501860765) (S 8 (S 20 (H 44834430337) F) F)) F)) (S 9 (S 21 (H 50501860765) F) F))))) (S 9 (S 21 (H 50501860765) (S 17 (H 28132786620) (S 8 (S 6 (H 45142992945) (S 20 (H 45102739094) F)) (S 6 (S 2 (S 14 (H 11253248425) F) F) F)))) (S 6 (S 2 (S 8 (H 33654947712) (S 18 (H 33654906240) F)) (S 8 (S 20 (H 44834440681) F) F)) (S 8 (S 2 (S 20 (H 44834430337) F) F) F)))))))) (S 6 (S 8 (S 3 (H 33654949440) (S 7 (H 33963506887) (S 2 (H 33654947712) (S 11 (H 61794411219) (S 9 (H 45142992945) (S 0 (H 33654944256) (S 18 (H 33654954624) F))))))) (S 3 (S 2 (H 33654947652) (S 11 (H 17008225571) (S 0 (H 114743274) (S 18 (H 33654907968) (S 15 (H 16878823273) (S 7 (S 9 (H 39553785906) (S 19 (H 39509187400) F)) (S 9 (S 4 (S 21 (H 50501852173) F) F) F))))))) (S 7 (S 9 (H 39553785906) (S 11 (H 33963506923) (S 19 (H 39509187400) (S 18 (H 33916707206) (S 0 (S 12 (H 73288981) (S 2 (H 81648750) F)) (S 2 (S 14 (H 11253248425) F) F)))))) (S 0 (S 2 (H 81648750) (S 18 (H 33654902784) (S 12 (H 73288981) (S 4 (S 16 (H 22397206956) (S 9 (S 21 (H 50501852173) (S 11 (S 23 (H 61794411255) F) F)) F)) (S 11 (S 23 (H 61794411255) F) F))))) (S 11 (S 18 (H 33765180468) (S 23 (H 61794411255) (S 2 (S 14 (H 11253248425) (S 9 (S 21 (H 50647916725) (S 4 (S 16 (H 22397206958) F) F)) F)) (S 9 (S 21 (H 50647916725) F) F)))) (S 2 (S 14 (H 11253248425) (S 18 (H 33654906240) (S 4 (S 16 (H 22397206958) F) F))) (S 9 (S 4 (S 21 (H 50501852173) F) F) F))))))) (S 7 (S 9 (S 4 (H 39322369548) (S 11 (H 61832981777) (S 0 (H 39322362636) (S 8 (H 50733271964) (S 21 (H 50501860789) (S 19 (H 39322374732) (S 2 (S 3 (S 14 (H 11217416582) F) F) F))))))) (S 0 (S 4 (H 158788135) (S 12 (H 145218589) (S 19 (H 39322321164) (S 3 (S 2 (H 11217416580) (S 15 (H 16807159620) (S 11 (S 23 (H 61794406071) (S 8 (H 17074165931) F)) F))) (S 2 (S 14 (H 11217395844) (S 8 (S 20 (H 44834430337) (S 11 (S 23 (H 61901848311) F) F)) F)) (S 11 (S 23 (H 61901848311) F) F)))))) (S 11 (S 23 (H 61901848311) (S 19 (H 39396770484) (S 3 (S 2 (H 17074165859) (S 8 (H 17074165931) (S 15 (H 16996204464) F))) (S 4 (S 16 (H 22504723141) (S 2 (S 14 (H 11217395848) (S 8 (S 20 (H 44834430337) F) F)) F)) (S 8 (S 20 (H 45016326709) F) F))))) (S 4 (S 16 (H 22504723141) (S 19 (H 39322328076) (S 2 (S 3 (H 11217416584) (S 14 (H 11217395848) F)) (S 8 (S 3 (S 20 (H 44834440645) F) F) F)))) (S 3 (S 2 (S 8 (H 44834430277) (S 15 (H 16807159611) F)) (S 8 (S 20 (H 44834440645) F) F)) (S 2 (S 8 (S 20 (H 44834430337) F) F) F)))))) (S 2 (S 3 (S 8 (H 44834430277) (S 0 (H 11217416580) (S 11 (H 17074165859) (S 4 (H 11217416584) (S 15 (H 16807159611) F))))) (S 4 (S 0 (H 11184073348) (S 14 (H 11217395848) (S 16 (H 22397206958) (S 9 (S 21 (H 50501852173) (S 8 (S 20 (H 44834430337) (S 11 (H 45142993005) F)) F)) (S 8 (S 20 (H 44834430337) F) F))))) (S 8 (S 20 (H 44834430337) (S 14 (H 11255737056) (S 11 (S 9 (H 45142993005) (S 23 (H 61794419859) F)) (S 0 (S 12 (H 36629308) F) F)))) (S 0 (S 14 (H 11217395844) (S 12 (H 36629308) (S 11 (S 9 (S 21 (H 50647916725) F) F) F))) (S 11 (S 9 (S 21 (H 50647916725) F) F) F))))) (S 8 (S 11 (S 3 (H 17074165931) (S 9 (H 45142993005) (S 23 (H 61794419859) (S 20 (H 45016326709) (S 4 (S 0 (S 12 (H 36919755) F) F) F))))) (S 9 (S 21 (H 50695219288) (S 20 (H 45102739094) (S 4 (S 16 (H 22507211772) (S 0 (S 12 (H 36919755) (S 3 (S 15 (H 16807159620) F) F)) F)) (S 3 (S 15 (H 16881311904) F) F)))) (S 3 (S 15 (H 16881311904) (S 20 (H 44834440645) (S 0 (S 12 (H 36629320) F) F))) (S 0 (S 4 (S 16 (H 22397206956) F) F) F)))) (S 3 (S 0 (S 15 (H 16807159620) (S 12 (H 36629320) (S 4 (S 16 (H 22397206956) (S 11 (S 23 (H 61794406071) (S 9 (S 21 (H 50501852173) F) F)) F)) (S 11 (S 23 (H 61794406071) F) F)))) (S 11 (S 23 (H 61794406071) (S 15 (H 16996204464) (S 9 (S 21 (H 50647916725) F) F))) (S 4 (S 9 (S 21 (H 50501852173) F) F) F))) (S 4 (S 9 (S 21 (H 50501852173) (S 16 (H 22507211772) (S 11 (S 23 (H 61832988689) F) F))) (S 0 (S 16 (H 22397206956) F) F)) (S 11 (S 9 (S 23 (H 61832988689) F) F) F)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check6 : checkPlan 125281092832681347616004974954578023550720 plan6 0 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def plan7 : CoverPlan :=
  S 1 (S 0 (H 43389375) (S 3 (H 16813192476) (S 2 (S 4 (H 5662513467) (S 5 (H 15913664666) (S 6 (H 5733888366) (S 9 (H 16524700437) (S 7 (H 11323631395) (S 8 (H 16091979872) (S 13 (H 5699276702) (S 14 (H 11289308461) (S 11 (S 10 (S 23 (H 61835725853) F) F) F))))))))) (S 13 (H 5699276702) (S 5 (S 8 (H 16091979908) (S 4 (H 5662513481) (S 9 (H 28029718089) (S 17 (H 15947256590) (S 11 (S 10 (H 61835715485) (S 23 (H 61835715497) (S 6 (S 18 (H 33700103431) (S 7 (S 19 (H 39393967464) F) F)) F))) (S 6 (S 18 (H 33700103431) (S 10 (S 7 (H 56168838232) F) F)) (S 7 (S 10 (S 19 (H 39393967512) F) F) F))))))) (S 6 (S 4 (H 5733888390) (S 18 (H 33700103431) (S 10 (S 11 (H 56168838280) (S 7 (H 56168838232) (S 22 (H 56168817544) (S 8 (S 20 (H 44921432781) (S 9 (S 21 (H 50647935698) F) F)) F)))) (S 8 (S 20 (H 44921432781) (S 11 (S 23 (H 61907303597) (S 9 (H 61835720657) (S 7 (S 19 (H 39393967464) F) F))) (S 9 (S 21 (H 50647935698) (S 7 (S 19 (H 39393967464) F) F)) F))) (S 7 (S 19 (H 39393967464) (S 11 (S 23 (H 61907303597) (S 9 (S 21 (H 50730783389) F) F)) F)) (S 11 (S 23 (H 61907303597) F) F)))))) (S 10 (S 11 (S 7 (H 56168840008) (S 8 (H 61835720669) (S 9 (H 61835722397) (S 4 (H 56168834824) F)))) (S 4 (S 7 (H 22430994379) (S 16 (H 5662513491) (S 22 (H 56168814088) (S 8 (S 20 (H 44921432781) (S 9 (S 21 (H 50647935698) F) F)) F)))) (S 8 (S 20 (H 44921432781) (S 22 (H 56276273620) (S 9 (S 21 (H 50647935698) (S 7 (S 19 (H 39509991208) F) F)) F))) (S 7 (S 19 (H 39393967512) (S 22 (H 56168819272) F)) F)))) (S 7 (S 4 (H 22430994379) (S 11 (S 23 (H 61910059769) (S 19 (H 39399528372) (S 9 (S 21 (H 50730783389) (S 8 (H 61835720657) F)) F))) (S 9 (S 21 (H 50730783389) (S 19 (H 39509991208) F)) F))) (S 8 (S 20 (H 44921432781) (S 11 (S 9 (H 61835720657) (S 23 (H 61835720681) F)) (S 4 (S 16 (H 5662513491) F) F))) (S 4 (S 16 (H 5662513491) (S 9 (S 11 (S 23 (H 61835725841) F) F) F)) F)))))))))) (S 11 (S 10 (S 7 (H 56168840008) (S 8 (H 61835720669) (S 9 (H 61835722397) (S 6 (H 56168838280) (S 5 (H 61835715485) (S 4 (H 56168834824) (S 22 (H 56168845192) (S 23 (H 61835725853) (S 2 (S 3 (H 16846287000) (S 0 (H 76483899) F)) (S 0 (S 12 (H 144107310) F) F)))))))))) (S 5 (S 9 (H 28295763527) (S 8 (H 28262669003) (S 3 (H 16846287036) (S 17 (H 28152437351) (S 23 (H 61835715497) (S 4 (S 2 (H 11216443865) (S 0 (H 76483923) (S 7 (S 19 (H 22432604917) (S 6 (H 22628301930) F)) (S 6 (S 18 (H 22396503674) F) F)))) (S 0 (S 2 (H 76483899) (S 12 (H 144107310) (S 7 (S 19 (H 20712678133) (S 6 (S 18 (H 20676576890) F) F)) F))) (S 7 (S 19 (H 39399528372) (S 6 (S 18 (H 33768392628) (S 2 (S 14 (H 11289308461) F) F)) F)) (S 2 (S 14 (H 11289308461) F) F))))))))) (S 7 (S 19 (H 39399528372) (S 23 (H 61910059769) (S 4 (S 6 (H 22628301930) (S 2 (H 11323631431) (S 0 (H 76483923) (S 16 (H 22431740875) (S 9 (S 21 (H 50730783389) (S 8 (H 61835720657) (S 3 (S 15 (H 16846245564) F) F))) (S 3 (S 15 (H 16846245564) (S 8 (S 20 (H 27201738336) F) F)) F)))))) (S 3 (S 0 (H 10463668027) (S 2 (H 16846287000) (S 15 (H 16846245564) (S 9 (S 21 (H 27204494652) (S 8 (H 61835720657) (S 6 (S 18 (H 33768392628) F) F))) (S 6 (S 18 (H 33768392628) (S 8 (S 20 (H 27201738336) F) F)) F))))) (S 9 (S 21 (H 50730783389) (S 8 (H 61835720657) (S 0 (S 2 (H 76483899) (S 12 (H 144107310) (S 6 (S 18 (H 20676576890) F) F))) (S 6 (S 18 (H 33768392628) (S 2 (S 14 (H 11289308461) F) F)) F)))) (S 6 (S 18 (H 33768392628) (S 8 (S 20 (H 45137767373) (S 0 (S 2 (H 76483899) (S 12 (H 144107310) F)) (S 2 (S 14 (H 11289308461) F) F))) (S 0 (S 2 (H 76483899) F) F))) (S 0 (S 2 (H 76483899) (S 12 (H 144107310) F)) (S 8 (S 20 (H 45022362613) F) F)))))))) (S 8 (S 9 (H 61835720657) (S 20 (H 45022362613) (S 23 (H 61835720681) (S 0 (S 3 (H 16951943240) (S 2 (H 76483899) (S 4 (H 76483923) (S 12 (H 144107310) F)))) (S 6 (S 18 (H 33916975192) (S 2 (S 4 (H 22395430554) (S 3 (H 16846287000) F)) (S 4 (S 16 (H 22395928218) (S 3 (S 15 (H 16846245564) F) F)) F))) (S 3 (S 2 (H 16846287000) (S 15 (H 16846245564) F)) (S 2 (S 14 (H 11289308461) F) F))))))) (S 2 (S 0 (H 76483899) (S 3 (H 16846287000) (S 14 (H 11289308461) (S 6 (S 4 (H 22395430554) (S 23 (H 61907303597) (S 18 (H 33810263556) F))) (S 9 (S 21 (H 50514450524) (S 23 (H 61835725841) F)) F))))) (S 6 (S 18 (H 33810263556) (S 23 (H 61907303597) (S 0 (S 3 (H 5303906682) (S 4 (H 76483923) (S 12 (H 144107310) F))) (S 3 (S 15 (H 16846245564) (S 4 (S 16 (H 22503155214) (S 9 (S 21 (H 27204494652) F) F)) F)) (S 4 (S 16 (H 22395928218) F) F))))) (S 9 (S 21 (H 50647935734) (S 23 (H 61835725841) (S 0 (S 3 (H 16954682121) (S 4 (H 76483923) F)) (S 3 (S 15 (H 16846245564) F) F)))) (S 0 (S 4 (H 76483923) (S 12 (H 144107310) F)) (S 3 (S 15 (H 16846245564) F) F))))))))) (S 2 (S 0 (H 76483899) (S 3 (H 16846287000) (S 14 (H 11289308461) (S 4 (S 7 (H 11323631431) (S 5 (H 11216443865) (S 6 (H 22395430554) (S 16 (H 11216443875) (S 9 (S 21 (H 50514450524) (S 10 (S 22 (H 56168814088) (S 8 (S 20 (H 45022362589) F) F)) F)) (S 10 (S 22 (H 56168814088) F) F)))))) (S 9 (S 5 (H 16524700485) (S 21 (H 50514450524) (S 7 (S 19 (H 39293121174) (S 10 (S 22 (H 56168819272) (S 6 (H 56168838232) (S 8 (S 20 (H 45022362589) F) F))) (S 8 (S 20 (H 45022362589) (S 6 (S 18 (H 33768392628) F) F)) F))) (S 10 (S 22 (H 56279029792) (S 8 (S 20 (H 45022362589) (S 6 (S 18 (H 33916975192) F) F)) F)) (S 8 (S 20 (H 45022362589) F) F))))) (S 8 (S 5 (H 27994154264) (S 6 (S 18 (H 33916975192) (S 20 (H 45137767373) (S 7 (S 19 (H 39293121174) (S 10 (H 56168838232) F)) F))) (S 10 (S 22 (H 56276273620) (S 20 (H 45067424667) F)) F))) (S 7 (S 19 (H 39293121174) (S 10 (S 6 (H 56168838232) (S 22 (H 56168819272) F)) (S 6 (S 18 (H 33768392628) F) F))) (S 5 (S 17 (H 16413318925) (S 6 (S 10 (S 18 (H 33768392664) F) F) F)) F)))))))) (S 6 (S 4 (S 7 (H 22628301930) (S 10 (H 22595207410) (S 0 (H 76483923) (S 18 (H 22396503674) (S 16 (H 22395928218) (S 8 (S 20 (H 45137767373) (S 5 (S 9 (H 28295763524) (S 3 (H 16846287036) F)) (S 9 (S 21 (H 50647935698) (S 3 (S 15 (H 16846245564) F) F)) F))) (S 3 (S 5 (H 16846287036) (S 15 (H 16846245564) F)) (S 9 (S 5 (S 21 (H 27276158268) F) F) F)))))))) (S 8 (S 20 (H 45137767373) (S 18 (H 33916975192) (S 3 (S 0 (H 5303906682) (S 5 (H 16846287036) (S 15 (H 16846245564) (S 10 (S 22 (H 56168817544) (S 7 (H 56168838232) (S 9 (S 21 (H 27204494652) F) F))) (S 9 (S 21 (H 27204494652) (S 7 (S 19 (H 39393967464) F) F)) F))))) (S 10 (S 22 (H 56168817544) (S 7 (H 56168838232) (S 9 (S 21 (H 50647935698) (S 5 (H 28295763524) (S 0 (S 12 (H 144107310) F) F))) (S 0 (S 12 (H 144107310) (S 5 (S 17 (H 27165840828) F) F)) F)))) (S 9 (S 5 (H 28295763524) (S 21 (H 50647935698) (S 7 (S 19 (H 39393967464) (S 0 (S 12 (H 144107310) F) F)) F))) (S 0 (S 12 (H 144107310) (S 5 (S 17 (H 27165840828) (S 7 (S 19 (H 20712678133) F) F)) F)) (S 7 (S 19 (H 39393967464) F) F))))))) (S 7 (S 10 (H 56168838232) (S 19 (H 39393967464) (S 18 (H 33768392628) (S 3 (S 0 (H 5303906682) (S 5 (H 16846287036) (S 15 (H 16846245564) F))) (S 9 (S 21 (H 50730783389) (S 5 (S 17 (H 27276075324) (S 0 (S 12 (H 144107310) F) F)) F)) (S 0 (S 12 (H 144107310) F) F)))))) (S 0 (S 3 (H 5303906682) (S 18 (H 20676576890) (S 12 (H 144107310) (S 5 (S 17 (H 27165840828) (S 10 (S 22 (H 56168817544) (S 9 (S 21 (H 27276158268) F) F)) F)) (S 10 (S 22 (H 56168817544) F) F))))) (S 10 (S 22 (H 56168817544) (S 18 (H 33768392664) (S 3 (S 5 (H 16846287036) (S 15 (H 16846245564) F)) (S 9 (S 21 (H 50656192107) F) F)))) (S 3 (S 5 (H 16846287036) (S 15 (H 16846245564) F)) (S 5 (S 9 (S 17 (H 27276075324) F) F) F))))))) (S 3 (S 5 (H 16846287036) (S 15 (H 16846245564) (S 0 (S 7 (H 10463668027) (S 8 (H 16951943240) (S 9 (H 16954682121) (S 4 (H 76483923) F)))) (S 9 (S 21 (H 27204494652) (S 10 (S 22 (H 56279029792) (S 7 (S 19 (H 39509991208) (S 4 (H 22628301934) (S 8 (S 20 (H 27201738336) F) F))) (S 8 (S 20 (H 27201738336) (S 4 (S 16 (H 22503155214) F) F)) F))) (S 8 (S 20 (H 27201738336) (S 4 (S 16 (H 22503155214) (S 7 (S 19 (H 22432604917) F) F)) F)) (S 4 (S 16 (H 22503155214) F) F)))) (S 4 (S 16 (H 22503155214) (S 10 (S 7 (H 22628301934) (S 22 (H 56168814088) F)) (S 7 (S 19 (H 22432604917) F) F))) (S 8 (S 20 (H 27201738336) (S 10 (S 22 (H 56276273620) F) F)) F)))))) (S 9 (S 10 (S 21 (H 50656192107) (S 22 (H 56279029792) (S 7 (S 19 (H 39509991208) (S 4 (H 22628301934) (S 8 (S 20 (H 45022362589) (S 5 (H 28295763524) (S 0 (S 12 (H 144107310) F) F))) (S 5 (S 17 (H 27276075324) (S 0 (S 12 (H 144107310) F) F)) F)))) (S 8 (S 20 (H 45022362589) (S 5 (H 28295763524) (S 4 (S 0 (H 76483923) F) F))) (S 0 (S 4 (H 76483923) (S 12 (H 144107310) F)) (S 4 (S 16 (H 22520807302) F) F)))))) (S 5 (S 8 (H 28295763524) (S 21 (H 27276158268) (S 17 (H 27276075324) (S 0 (S 4 (H 76483923) (S 12 (H 144107310) F)) (S 7 (S 19 (H 39509991208) F) F))))) (S 7 (S 19 (H 39509991208) (S 21 (H 50730783389) (S 0 (S 4 (H 76483923) (S 12 (H 144107310) F)) (S 8 (S 20 (H 45022362589) F) F)))) (S 0 (S 4 (H 76483923) (S 12 (H 144107310) F)) (S 8 (S 20 (H 45022362589) F) F))))) (S 4 (S 0 (H 76483923) (S 10 (S 7 (H 22628301934) (S 22 (H 56168814088) (S 16 (H 22520807302) (S 8 (S 20 (H 45067424667) F) F)))) (S 7 (S 16 (H 22431740875) (S 19 (H 22432604917) (S 8 (S 5 (S 17 (H 27273339744) F) F) F))) (S 8 (S 5 (S 17 (H 27273339744) F) F) F)))) (S 0 (S 12 (H 144107310) (S 5 (S 17 (H 27165840828) (S 8 (S 20 (H 27273401952) (S 7 (S 19 (H 20712678133) (S 10 (S 22 (H 56168819272) F) F)) F)) (S 7 (S 19 (H 20712678133) F) F))) (S 7 (S 19 (H 20712678133) (S 10 (S 22 (H 56168819272) F) F)) F))) (S 8 (S 10 (S 20 (H 45067424667) (S 22 (H 56276273620) (S 5 (S 17 (H 27273339744) F) F))) (S 5 (S 17 (H 27273339744) F) F)) (S 10 (S 7 (S 22 (H 56168819272) F) F) F)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check7 : checkPlan 168842554655438085573268881707572306382592 plan7 0 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cover12 (m : ℕ) (hm : m ∈ cores) (w : Fin 12 → ℕ)
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ 3) (hs : ∑ i, w i = 18) :
    ∃ c : Fin 10 → Fin 12,
      (∀ i, ((Finset.univ : Finset (Fin 10)).filter (fun x => c x = i)).card ≤ w i) ∧
      ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
        m.testBit ((c i).val * 12 + (c j).val) = false := by
  have one (r : ℕ) (p : CoverPlan) (h : checkPlan r p 0 0 = true) : HasMap r w :=
    resolvePlan r w hw hs p 0 0 h (by simp) (by simp)
  simp only [cores, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one _ _ check0
  · exact one _ _ check1
  · exact one _ _ check2
  · exact one _ _ check3
  · exact one _ _ check4
  · exact one _ _ check5
  · exact one _ _ check6
  · exact one _ _ check7

end Small12

open Finset SimpleGraph
open scoped Classical

namespace Small12

/-- Lift a map of quotient vertices when each fiber has enough distinct representatives. -/
theorem lift12 (f : Fin 18 → Fin 12) (c : Fin 10 → Fin 12)
    (hc : ∀ i, ((univ : Finset (Fin 10)).filter (fun x => c x = i)).card ≤
      ((univ : Finset (Fin 18)).filter (fun x => f x = i)).card) :
    ∃ e : Fin 10 ↪ Fin 18, ∀ i, f (e i) = c i := by
  have h (i : Fin 12) : Nonempty ({x // c x = i} ↪ {x // f x = i}) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hc i
  let E (i : Fin 12) := Classical.choice (h i)
  let F : (Σ i, {x // c x = i}) ↪ (Σ i, {x // f x = i}) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl _) E
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.toEmbedding.trans
    (F.trans (Equiv.sigmaFiberEquiv f).toEmbedding), ?_⟩
  intro i
  exact (E (c i) ⟨i, rfl⟩).property

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.lean
-- The argument for packed_maximal_common by @kumagi applies on twelve vertices as well.
/-- Diameter two follows from maximality. -/
theorem common12 (Q : SimpleGraph (Fin 12))
    (hm : Maximal (fun D : SimpleGraph (Fin 12) => D.CliqueFree 3) Q)
    {v u : Fin 12} (hne : v ≠ u) (hn : ¬ Q.Adj v u) :
    ∃ z, Q.Adj v z ∧ Q.Adj u z := by
  obtain ⟨s, hv, hu, hvf, huf⟩ := Q.exists_of_maximal_cliqueFree_not_adj (n := 2) hm hne hn
  have hs := hvf.card_eq
  rw [card_insert_of_notMem hv] at hs
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < s.card by omega)
  have link (x : Fin 12) (hx : x ∉ s) (h : Q.IsNClique 2 (insert x s)) : Q.Adj x z :=
    h.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (ne_of_mem_of_not_mem hz hx).symm
  exact ⟨z, link v hv hvf, link u hu huf⟩

private theorem four_le_max12 (Q : SimpleGraph (Fin 12))
    (hm : Maximal (fun D : SimpleGraph (Fin 12) => D.CliqueFree 3) Q)
    (v : Fin 12) (hmax : ∀ i, (Q.neighborFinset i).card ≤ (Q.neighborFinset v).card) :
    4 ≤ (Q.neighborFinset v).card := by
  by_contra! h
  let N := Q.neighborFinset v
  let T := fun i => (Q.neighborFinset i).erase v
  have hN : N.card < 4 := h
  have hT : (N.biUnion T).card ≤ N.card * 2 := by
    apply card_biUnion_le_card_mul
    intro i hi
    have hv : v ∈ Q.neighborFinset i :=
      (Q.mem_neighborFinset i v).mpr ((Q.mem_neighborFinset v i).mp hi).symm
    dsimp only [T]
    rw [card_erase_of_mem hv]
    have := hmax i
    omega
  have hcover : (univ : Finset (Fin 12)) ⊆ insert v (N ∪ N.biUnion T) := by
    intro u _
    by_cases hu : u = v
    · exact mem_insert.mpr (Or.inl hu)
    by_cases hadj : Q.Adj v u
    · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl ((Q.mem_neighborFinset v u).mpr hadj))))
    obtain ⟨z, hz, he⟩ := common12 Q hm (Ne.symm hu) hadj
    have ht : u ∈ T z := mem_erase.mpr ⟨hu, (Q.mem_neighborFinset z u).mpr he.symm⟩
    exact mem_insert.mpr (Or.inr (mem_union.mpr
      (Or.inr (mem_biUnion.mpr ⟨z, (Q.mem_neighborFinset v z).mpr hz, ht⟩))))
  have hcount := card_le_card hcover
  rw [card_univ, Fintype.card_fin] at hcount
  have hadd := card_insert_le v (N ∪ N.biUnion T)
  have htot := card_union_le N (N.biUnion T)
  omega

/-- Order the quotient with a maximum-degree vertex last and its neighbors just before it. -/
theorem ordered12 (Q : SimpleGraph (Fin 12))
    (hm : Maximal (fun D : SimpleGraph (Fin 12) => D.CliqueFree 3) Q) :
    ∃ k : ℕ, k ≤ 7 ∧ ∃ e : Fin 12 ≃ Fin 12,
      (∀ i : Fin 12, Q.Adj (e 11) (e i) ↔ k ≤ i.val ∧ i.val < 11) ∧
      ∀ i, (Q.neighborFinset i).card ≤ 11-k := by
  obtain ⟨v, _, hv⟩ := exists_max_image univ (fun i => (Q.neighborFinset i).card) univ_nonempty
  let N := Q.neighborFinset v
  have hmax (i : Fin 12) : (Q.neighborFinset i).card ≤ N.card := hv i (mem_univ _)
  have h4 : 4 ≤ N.card := four_le_max12 Q hm v hmax
  have hvN : v ∉ N := Q.notMem_neighborFinset_self v
  have h11 : N.card ≤ 11 := by
    have h12 := card_le_univ (insert v N)
    rw [card_insert_of_notMem hvN, Fintype.card_fin] at h12
    omega
  let k := 11 - N.card
  have hk : k ≤ 7 := by omega
  let a (i : Fin 12) : Fin 3 := if i = 11 then 2 else if k ≤ i.val then 1 else 0
  let b (x : Fin 12) : Fin 3 := if x = v then 2 else if x ∈ N then 1 else 0
  have acount (j : Fin 3) :
      ((univ : Finset (Fin 12)).filter (fun i => a i = j)).card =
      (if j = 0 then k else if j = 1 then 11-k else 1) := by
    have count (r : ℕ) (hr : r ≤ 7) (j : Fin 3) :
        ((univ : Finset (Fin 12)).filter (fun i =>
          (if i = 11 then (2 : Fin 3) else if r ≤ i.val then 1 else 0) = j)).card =
          (if j = 0 then r else if j = 1 then 11-r else 1) := by
      interval_cases r <;> fin_cases j <;> decide
    exact count k hk j
  have bc (j : Fin 3) : ((univ : Finset (Fin 12)).filter (fun x => b x = j)).card =
      (if j = 0 then k else if j = 1 then 11-k else 1) := by
    fin_cases j
    · have h : univ.filter (fun x => b x = 0) = univ \ (insert v N) := by
        ext x
        by_cases hx : x = v <;> by_cases hn : x ∈ N <;> simp [b, hx, hn, hvN]
      change (univ.filter (fun x => b x = 0)).card = k
      rw [h, card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hvN,
        card_univ, Fintype.card_fin]
      omega
    · have h : univ.filter (fun x => b x = 1) = N := by
        ext x
        by_cases hx : x = v <;> by_cases hn : x ∈ N <;> simp [b, hx, hn, hvN]
      change (univ.filter (fun x => b x = 1)).card = 11-k
      rw [h]
      omega
    · have h : univ.filter (fun x => b x = 2) = {v} := by
        ext x
        by_cases hx : x = v <;> by_cases hn : x ∈ N <;> simp [b, hx, hn, hvN]
      change (univ.filter (fun x => b x = 2)).card = 1
      rw [h, card_singleton]
  let E (j : Fin 3) : {i // a i = j} ≃ {x // b x = j} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype, acount, bc])
  let e := Equiv.ofFiberEquiv E
  have he (i : Fin 12) : b (e i) = a i := Equiv.ofFiberEquiv_map E i
  have ep : e 11 = v := by
    have h := he 11
    by_contra hn
    by_cases hN : e 11 ∈ N <;> simp [b, a, hn, hN] at h
  refine ⟨k, hk, e, ?_, fun i => (hmax i).trans (by omega)⟩
  intro i
  rw [ep, ← Q.mem_neighborFinset]
  change e i ∈ N ↔ _
  by_cases hu : i = 11
  · subst i
    simp [ep, hvN]
  have hne : e i ≠ v := fun h => hu (e.injective (h.trans ep.symm))
  have hlt : i.val < 11 := by omega
  have h := he i
  by_cases hN : e i ∈ N <;> by_cases hki : k ≤ i.val <;>
    simp [a, b, hu, hne, hN, hki, hlt] at *

end Small12
open Finset SimpleGraph
open scoped Classical BigOperators

namespace Small12

/-- Relabel the quotient first, apply the finite certificate to its fiber sizes,
then lift the resulting map to ten distinct vertices of the blow-up. -/
theorem bridge (cores : List ℕ)
    (hclass : ∀ Q : SimpleGraph (Fin 12),
      Maximal (fun D : SimpleGraph (Fin 12) => D.CliqueFree 3) Q →
      (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i = j) →
      ∃ m ∈ cores, ∃ e : Fin 12 ≃ Fin 12, ∀ i j,
        Q.Adj (e i) (e j) ↔ m.testBit (i.val * 12 + j.val) = true)
    (hcover : ∀ m ∈ cores, ∀ w : Fin 12 → ℕ,
      (∀ i, 1 ≤ w i ∧ w i ≤ 3) → (∑ i, w i) = 18 →
      ∃ c : Fin 10 → Fin 12,
        (∀ i, ((univ : Finset (Fin 10)).filter (fun x => c x = i)).card ≤ w i) ∧
        ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
          m.testBit ((c i).val * 12 + (c j).val) = false)
    (n : ℕ) (hlo : 12 ≤ n) (hhi : n ≤ 12) (Q : SimpleGraph (Fin n))
    (hm : Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q)
    (htwin : ∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i = j)
    (f : Fin 18 → Fin n) (hsurj : Function.Surjective f)
    (hfib : ∀ z, ((univ : Finset (Fin 18)).filter (fun x => f x = z)).card ≤ 3) :
    ∃ e : Fin 10 ↪ Fin 18, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
      ¬(Q.comap f).Adj (e i) (e j) := by
  have hn : n = 12 := le_antisymm hhi hlo
  subst n
  obtain ⟨m, hm', p, hp⟩ := hclass Q hm htwin
  let g := fun x => p.symm (f x)
  let w := fun i => ((univ : Finset (Fin 18)).filter (fun x => g x = i)).card
  have hw (i : Fin 12) : 1 ≤ w i ∧ w i ≤ 3 := by
    have he : w i = ((univ : Finset (Fin 18)).filter (fun x => f x = p i)).card := by
      simp only [w, g, Equiv.symm_apply_eq]
    rw [he]
    obtain ⟨x, hx⟩ := hsurj (p i)
    exact ⟨card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩, hfib _⟩
  have hs : (∑ i, w i) = 18 := by
    simpa [w] using (card_eq_sum_card_fiberwise (f := g) (s := (univ : Finset (Fin 18)))
      (t := (univ : Finset (Fin 12))) (by simp)).symm
  obtain ⟨c, hc, hmask⟩ := hcover m hm' w hw hs
  obtain ⟨e, he⟩ := lift12 g c hc
  have hmap (i : Fin 10) : f (e i) = p (c i) := (p.symm_apply_eq).mp (he i)
  refine ⟨e, ?_⟩
  intro i j hij hbit ha
  change Q.Adj (f (e i)) (f (e j)) at ha
  rw [hmap, hmap, hp] at ha
  exact Bool.false_ne_true ((hmask i j hij hbit).symm.trans ha)

end Small12

/-- Filtering a strictly ordered list by the image keeps exactly one occurrence
of each label. Reading the filtered list therefore permutes the labels. -/
theorem Small12.sortedTags {d : ℕ} (r : Fin d → ℕ) (h : Function.Injective r)
    (L : List ℕ) (hL : L.Pairwise (· < ·)) (hm : ∀ i, r i ∈ L) :
    ∃ a ∈ L.sublistsLen d, ∃ e : Fin d ≃ Fin d, ∀ i : Fin d, a.getD i.val 0 = r (e i) := by
  classical
  let S := Finset.univ.image r
  let a := L.filter (fun x => decide (x ∈ S))
  have nd : a.Nodup := hL.nodup.filter _
  have ha : a.toFinset = S := by
    ext x
    simp only [a, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hm i
  have hl : a.length = d := by
    rw [← List.toFinset_card_of_nodup nd, ha, Finset.card_image_of_injective _ h,
      Finset.card_univ, Fintype.card_fin]
  let idx (i : Fin d) : Fin a.length := ⟨i.val, hl.symm ▸ i.isLt⟩
  have lookup (i : Fin d) : ∃ j : Fin d, a.get (idx i) = r j := by
    have hx : a.get (idx i) ∈ S := by
      rw [← ha, List.mem_toFinset]
      exact a.get_mem _
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
    exact ⟨j, hj.symm⟩
  choose p hp using lookup
  have inj : Function.Injective p := by
    intro i j he
    have eq : a.get (idx i) = a.get (idx j) := by rw [hp, hp, he]
    have hv := congrArg Fin.val (nd.get_inj_iff.mp eq)
    exact Fin.ext hv
  refine ⟨a, List.mem_sublistsLen.mpr ⟨List.filter_sublist, hl⟩,
    Equiv.ofBijective p inj.bijective_of_finite, fun i => ?_⟩
  exact (List.getD_eq_get a 0 (idx i)).trans (hp i)

open Finset SimpleGraph
namespace Small12

/-- Each neighbour of the centre gives a maximal independent set on the outside. -/
def options12 (k m : ℕ) : List ℕ :=
  (List.range (2^k)).filter fun r => (List.range k).all fun i =>
    r.testBit i == !((List.range k).any fun j => r.testBit j && m.testBit (i*7+j))

/-- Outside vertices, neighbours in order of their masks, then the centre. -/
def matrix12 (k m : ℕ) (a : List ℕ) (i j : Fin 12) : Bool :=
  if i.val = 11 then decide (k ≤ j.val ∧ j.val < 11)
  else if j.val = 11 then decide (k ≤ i.val ∧ i.val < 11)
  else if i.val < k then
    if j.val < k then m.testBit (i.val * 7 + j.val)
    else (a.getD (j.val - k) 0).testBit i.val
  else if j.val < k then (a.getD (i.val - k) 0).testBit j.val else false

def lab12 (c : ℕ) (i : Fin 12) : Fin 12 :=
  Fin.ofNat 12 ((c >>> (4 * i.val)) % 16)

/-- Each cell either exceeds the degree bound, lacks a common neighbour,
has twins, or comes with an explicit isomorphism to a listed core. -/
def cell12 (k m : ℕ) (a : List ℕ) (c : ℕ) : Bool :=
  let G := matrix12 k m a
  if c < 12 then
    decide (11-k < ((univ : Finset (Fin 12)).filter fun j => G (Fin.ofNat 12 c) j = true).card)
  else if c < 156 then
    let i := Fin.ofNat 12 ((c-12)/12)
    let j := Fin.ofNat 12 (c-12)
    decide (i ≠ j ∧ G i j = false ∧ ∀ x, ¬(G i x = true ∧ G j x = true))
  else if c < 300 then
    let i := Fin.ofNat 12 ((c-156)/12)
    let j := Fin.ofNat 12 (c-156)
    decide (i ≠ j ∧ ∀ x, G i x = G j x)
  else
    let p := lab12 (c-300)
    let b := cores.getD ((c-300) >>> 48) 0
    decide (b ∈ cores ∧ (∀ i j, p i = p j → i = j) ∧
      ∀ i j, G (p i) (p j) = b.testBit (i.val * 12 + j.val))

def row12 (k m : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | a :: as, c :: cs => cell12 k m a c && row12 k m as cs
  | _, _ => false

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row0x0 : row12 0 0 ((options12 0 0).sublistsLen 11) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row1x0 : row12 1 0 ((options12 1 0).sublistsLen 10) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row2x0 : row12 2 0 ((options12 2 0).sublistsLen 9) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row2x1 : row12 2 130 ((options12 2 130).sublistsLen 9) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row3x0 : row12 3 0 ((options12 3 0).sublistsLen 8) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row3x1 : row12 3 33280 ((options12 3 33280).sublistsLen 8) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row3x2 : row12 3 49668 ((options12 3 49668).sublistsLen 8) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row4x0 : row12 4 0 ((options12 4 0).sublistsLen 7) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row4x1 : row12 4 8519680 ((options12 4 8519680).sublistsLen 7) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row4x2 : row12 4 12715008 ((options12 4 12715008).sublistsLen 7) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row4x3 : row12 4 2130440 ((options12 4 2130440).sublistsLen 7) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row4x4 : row12 4 10650120 ((options12 4 10650120).sublistsLen 7) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row4x5 : row12 4 14812168 ((options12 4 14812168).sublistsLen 7) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row4x6 : row12 4 6342156 ((options12 4 6342156).sublistsLen 7) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row5x0 : row12 5 0 ((options12 5 0).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row5x1 : row12 5 2181038080 ((options12 5 2181038080).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row5x2 : row12 5 3255042048 ((options12 5 3255042048).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row5x3 : row12 5 545392640 ((options12 5 545392640).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row5x4 : row12 5 2726430720 ((options12 5 2726430720).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row5x5 : row12 5 3791915008 ((options12 5 3791915008).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row5x6 : row12 5 1623591936 ((options12 5 1623591936).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row5x7 : row12 5 1355154448 ((options12 5 1355154448).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row5x8 : row12 5 813828112 ((options12 5 813828112).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row5x9 : row12 5 2994866192 ((options12 5 2994866192).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row5x10 : row12 5 4060350480 ((options12 5 4060350480).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row5x11 : row12 5 1892027408 ((options12 5 1892027408).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row5x12 : row12 5 815958552 ((options12 5 815958552).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row5x13 : row12 5 1894124568 ((options12 5 1894124568).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x0 : row12 6 0 ((options12 6 0).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x1 : row12 6 558345748480 ((options12 6 558345748480).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x2 : row12 6 833290764288 ((options12 6 833290764288).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x3 : row12 6 139620515840 ((options12 6 139620515840).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x4 : row12 6 697966264320 ((options12 6 697966264320).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x5 : row12 6 970730242048 ((options12 6 970730242048).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x6 : row12 6 415639535616 ((options12 6 415639535616).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x7 : row12 6 346919538688 ((options12 6 346919538688).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x8 : row12 6 208339996672 ((options12 6 208339996672).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x9 : row12 6 766685745152 ((options12 6 766685745152).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x10 : row12 6 1039449722880 ((options12 6 1039449722880).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x11 : row12 6 484359016448 ((options12 6 484359016448).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x12 : row12 6 208885389312 ((options12 6 208885389312).sublistsLen 5) [167] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x13 : row12 6 484895889408 ((options12 6 484895889408).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x14 : row12 6 415639535746 ((options12 6 415639535746).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x15 : row12 6 764785857552 ((options12 6 764785857552).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x16 : row12 6 34905131040 ((options12 6 34905131040).sublistsLen 5) [13,13,13,13,13,13,14,14,14,14,14,26,200472556901436,201567488349516,52,26,26,26,203697522640461,53,65,15,200472825275196,27,40,201563194426716,15,15,15,15,27,41,203693228717661,27,27,65,16,16,16,16,29,40,204719725835886,40,53,40,29,41,52,204651023132271,52,52,29,29,41,53] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x17 : row12 6 593250879520 ((options12 6 593250879520).sublistsLen 5) [478936119486862,477909622298767,40,52,41,53] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x18 : row12 6 868195895328 ((options12 6 868195895328).sublistsLen 5) [2163917071227298] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x19 : row12 6 174525646880 ((options12 6 174525646880).sublistsLen 5) [1324155902847670] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x20 : row12 6 732871395360 ((options12 6 732871395360).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x21 : row12 6 450536146976 ((options12 6 450536146976).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x22 : row12 6 869274094624 ((options12 6 869274094624).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x23 : row12 6 106334261280 ((options12 6 106334261280).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x24 : row12 6 664680009760 ((options12 6 664680009760).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x25 : row12 6 381279277088 ((options12 6 381279277088).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x26 : row12 6 242699735072 ((options12 6 242699735072).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x27 : row12 6 801045483552 ((options12 6 801045483552).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x28 : row12 6 1073809461280 ((options12 6 1073809461280).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x29 : row12 6 518718754848 ((options12 6 518718754848).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x30 : row12 6 243245127712 ((options12 6 243245127712).sublistsLen 5) [944705445655509] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x31 : row12 6 519255627808 ((options12 6 519255627808).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x32 : row12 6 664682140200 ((options12 6 664682140200).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x33 : row12 6 450271938096 ((options12 6 450271938096).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x34 : row12 6 104434373680 ((options12 6 104434373680).sublistsLen 5) [756542187662003] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x35 : row12 6 243513563184 ((options12 6 243513563184).sublistsLen 5) [157] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x36 : row12 6 519524063280 ((options12 6 519524063280).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row6x37 : row12 6 242412821560 ((options12 6 242412821560).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x0 : row12 7 0 ((options12 7 0).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x1 : row12 7 142936511610880 ((options12 7 142936511610880).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x2 : row12 7 213322435657728 ((options12 7 213322435657728).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x3 : row12 7 35742852055040 ((options12 7 35742852055040).sublistsLen 4) [7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x4 : row12 7 178679363665920 ((options12 7 178679363665920).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x5 : row12 7 248506941964288 ((options12 7 248506941964288).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x6 : row12 7 106403721117696 ((options12 7 106403721117696).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x7 : row12 7 88811401904128 ((options12 7 88811401904128).sublistsLen 4) [7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x8 : row12 7 53335039148032 ((options12 7 53335039148032).sublistsLen 4) [7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x9 : row12 7 196271550758912 ((options12 7 196271550758912).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x10 : row12 7 266099129057280 ((options12 7 266099129057280).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x11 : row12 7 123995908210688 ((options12 7 123995908210688).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x12 : row12 7 53474659663872 ((options12 7 53474659663872).sublistsLen 4) [7,7,7,7,7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x13 : row12 7 124133347688448 ((options12 7 124133347688448).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x14 : row12 7 106403721150976 ((options12 7 106403721150976).sublistsLen 4) [7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x15 : row12 7 195785179533312 ((options12 7 195785179533312).sublistsLen 4) [7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x16 : row12 7 8935713546240 ((options12 7 8935713546240).sublistsLen 4) [6,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,1] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x17 : row12 7 151872225157120 ((options12 7 151872225157120).sublistsLen 4) [7,7,7,7,7,7,7,7,7,2,7,7,7,7,1] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x18 : row12 7 222258149203968 ((options12 7 222258149203968).sublistsLen 4) [7,7,7,7,1] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x19 : row12 7 44678565601280 ((options12 7 44678565601280).sublistsLen 4) [7,7,7,7,7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x20 : row12 7 187615077212160 ((options12 7 187615077212160).sublistsLen 4) [7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x21 : row12 7 115337253625856 ((options12 7 115337253625856).sublistsLen 4) [5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x22 : row12 7 222534168223744 ((options12 7 222534168223744).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x23 : row12 7 27221570887680 ((options12 7 27221570887680).sublistsLen 4) [7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x24 : row12 7 170158082498560 ((options12 7 170158082498560).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x25 : row12 7 97607494934528 ((options12 7 97607494934528).sublistsLen 4) [6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x26 : row12 7 62131132178432 ((options12 7 62131132178432).sublistsLen 4) [6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x27 : row12 7 205067643789312 ((options12 7 205067643789312).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x28 : row12 7 274895222087680 ((options12 7 274895222087680).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x29 : row12 7 132792001241088 ((options12 7 132792001241088).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x30 : row12 7 62270752694272 ((options12 7 62270752694272).sublistsLen 4) [6,6,6,7,7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x31 : row12 7 132929440718848 ((options12 7 132929440718848).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x32 : row12 7 170158627891200 ((options12 7 170158627891200).sublistsLen 4) [9] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x33 : row12 7 115269616152576 ((options12 7 115269616152576).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x34 : row12 7 26735199662080 ((options12 7 26735199662080).sublistsLen 4) [10,7,7,7,7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x35 : row12 7 62339472175104 ((options12 7 62339472175104).sublistsLen 4) [5,5,6,5,7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x36 : row12 7 132998160199680 ((options12 7 132998160199680).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x37 : row12 7 62057682319360 ((options12 7 62057682319360).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x38 : row12 7 53474659664002 ((options12 7 53474659664002).sublistsLen 4) [6,5,5,6,6,5,5,6,6,5,5,5,5,5,14,6,6,4,4,5,1,14,14,14,4,5,14,14,14,14,4,5,5,14,14,6,6,4,4,5,15,15,15,15,4,5,18,26,26,0,4,5,5,18,26,15,4,4,4,4,4,15,15,4,4,18,27,4,4,18,6,6,6,6,5,1,14,14,14,14,5,14,14,14,14,14,3,3,3,3,14,1,14,14,14,4,1,14,1,14,14,14,14,14,3,15,15,15,15,15,4,15,15,15,15,18,28,18,28,3,2,2,2,2,2,2,6,6,6,6,5,16,16,17,26,17,5,16,16,26,0,26,3,3,3,3,16,16,16,17,27,4,16,16,16,17,16,16,16,27,3,26,17,26,17,0,4,17,26,17,17,18,0,18,0,3,2,2,2,2,2,2,16,16,16,17,28,17,3,3,3,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x39 : row12 7 124133347688578 ((options12 7 124133347688578).sublistsLen 4) [5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x40 : row12 7 97540892012552 ((options12 7 97540892012552).sublistsLen 4) [5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x41 : row12 7 132440082886672 ((options12 7 132440082886672).sublistsLen 4) [5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x42 : row12 7 132998428635152 ((options12 7 132998428635152).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x43 : row12 7 248541847095328 ((options12 7 248541847095328).sublistsLen 4) [5,5,5,5,5,4,3,10,3,10,10,4,10,3,5,4,10,10,4,10,2,4,10,5,5,4,4,4,10,3,4,10,4,4,13,10,3,10,3,10,10,5,1,3,5,3,10,3,3,3,3,10,3,14,3,10,10,4,10,3,26,10,95,95,95,0,3,4,3,95] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x44 : row12 7 169361877903392 ((options12 7 169361877903392).sublistsLen 4) [6,6,6,5,5,4,6,4,13,6,2,2,13,13,2,6,3,14,3,6,14,14,1,1,1,0,4,53,65,3,95,53,53,2,1,6,6,15,16,6,2,2,1,1,1,0,2,2,15,65,2,2,2,2,1,0,53,16,1,1,1,1,1,1,1,0,0,2,1,1] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x45 : row12 7 61679120691232 ((options12 7 61679120691232).sublistsLen 4) [4,6,4,7,7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x46 : row12 7 110801767662144 ((options12 7 110801767662144).sublistsLen 4) [5,5,5,5,5,5,5,5,5,6,7,7,7,7,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x47 : row12 7 165760581371968 ((options12 7 165760581371968).sublistsLen 4) [3,6,3,4,9,3,3,3,3,3,9,9,3,3,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x48 : row12 7 58146007025728 ((options12 7 58146007025728).sublistsLen 4) [5,5,6,5,7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x49 : row12 7 75411044307008 ((options12 7 75411044307008).sublistsLen 4) [6,5,5,6,6,5,5,6,6,5,5,5,5,5,13,6,6,6,6,5,3,7,7,7,7,5,7,7,7,7,7,5,5,7,7,6,6,6,6,5,7,7,7,7,7,5,7,7,7,2,7,5,5,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x50 : row12 7 110313215365184 ((options12 7 110313215365184).sublistsLen 4) [5,6,6,5,7,6,2,5,7,6,7,7,7,7,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x51 : row12 7 110871561113664 ((options12 7 110871561113664).sublistsLen 4) [5,2,6,5,7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x52 : row12 7 110871569633344 ((options12 7 110871569633344).sublistsLen 4) [2,2,2,2,2] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x53 : row12 7 22337153142848 ((options12 7 22337153142848).sublistsLen 4) [4,6,4,5,13,4,4,4,4,4,15,15,4,4,15,6,4,7,7,7,7,7,5,7,7,4,7,1,4,4,7,7,7,7,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x54 : row12 7 165273664753728 ((options12 7 165273664753728).sublistsLen 4) [5,4,6,4,5,6,6,5,5,1,4,7,7,7,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x55 : row12 7 200183226044480 ((options12 7 200183226044480).sublistsLen 4) [4,6,4,6,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x56 : row12 7 200741571792960 ((options12 7 200741571792960).sublistsLen 4) [4] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x57 : row12 7 57941425655872 ((options12 7 57941425655872).sublistsLen 4) [5,5,6,5,7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x58 : row12 7 128600113680448 ((options12 7 128600113680448).sublistsLen 4) [5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x59 : row12 7 217929367558208 ((options12 7 217929367558208).sublistsLen 4) [5,4,6,4,4,1,1,3,5,1,4,4,3,1589358826731326,0,1,1,5,5,1,4,2,1556038374476846,2,0,1,1,1,1,1,0,1,1,0,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x60 : row12 7 57659635800128 ((options12 7 57659635800128).sublistsLen 4) [4] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x61 : row12 7 13333760057408 ((options12 7 13333760057408).sublistsLen 4) [6,6,6,6,6,6,6,6,6,5,7,7,7,7,7,6,6,6,6,7,4,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6,6,6,6,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x62 : row12 7 156270271668288 ((options12 7 156270271668288).sublistsLen 4) [6,6,6,7,7,6,6,7,7,2,7,7,7,7,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x63 : row12 7 13892105805888 ((options12 7 13892105805888).sublistsLen 4) [6,6,7,7,7,6,7,3,7,7,7,2,7,7,7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x64 : row12 7 156828617416768 ((options12 7 156828617416768).sublistsLen 4) [6,6,2,7,7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x65 : row12 7 226656195715136 ((options12 7 226656195715136).sublistsLen 4) [6,6,6,6,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x66 : row12 7 84550793830464 ((options12 7 84550793830464).sublistsLen 4) [5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x67 : row12 7 49076612112448 ((options12 7 49076612112448).sublistsLen 4) [6,6,6,7,7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x68 : row12 7 192013123723328 ((options12 7 192013123723328).sublistsLen 4) [6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x69 : row12 7 119735300137024 ((options12 7 119735300137024).sublistsLen 4) [5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x70 : row12 7 13609779077184 ((options12 7 13609779077184).sublistsLen 4) [7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x71 : row12 7 156546290688064 ((options12 7 156546290688064).sublistsLen 4) [6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x72 : row12 7 226932214734912 ((options12 7 226932214734912).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x73 : row12 7 31619617398848 ((options12 7 31619617398848).sublistsLen 4) [6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x74 : row12 7 174556129009728 ((options12 7 174556129009728).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x75 : row12 7 102005541445696 ((options12 7 102005541445696).sublistsLen 4) [6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x76 : row12 7 66529178689600 ((options12 7 66529178689600).sublistsLen 4) [6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x77 : row12 7 209465690300480 ((options12 7 209465690300480).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x78 : row12 7 279293268598848 ((options12 7 279293268598848).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x79 : row12 7 137190047752256 ((options12 7 137190047752256).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x80 : row12 7 66668799205440 ((options12 7 66668799205440).sublistsLen 4) [6,6,6,6,6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x81 : row12 7 137327487230016 ((options12 7 137327487230016).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x82 : row12 7 174556674402368 ((options12 7 174556674402368).sublistsLen 4) [4,3,6,3,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x83 : row12 7 119667662663744 ((options12 7 119667662663744).sublistsLen 4) [2] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x84 : row12 7 84346757853248 ((options12 7 84346757853248).sublistsLen 4) [5,3,6,3,8] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x85 : row12 7 84064422604864 ((options12 7 84064422604864).sublistsLen 4) [4,5,6,4,4] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x86 : row12 7 31133246173248 ((options12 7 31133246173248).sublistsLen 4) [5,4,6,4,15,6,6,5,7,6,4,7,7,7,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x87 : row12 7 66737518686272 ((options12 7 66737518686272).sublistsLen 4) [5,5,6,5,6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x88 : row12 7 137396206710848 ((options12 7 137396206710848).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x89 : row12 7 66455728830528 ((options12 7 66455728830528).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x90 : row12 7 165271223539792 ((options12 7 165271223539792).sublistsLen 4) [5,3,3,5,5,6,6,2,2,1,1409200843745696,1,0,0,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x91 : row12 7 110836672793184 ((options12 7 110836672793184).sublistsLen 4) [4,3,5,0,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x92 : row12 7 13368665188448 ((options12 7 13368665188448).sublistsLen 4) [5,4,5,4,15,6,3,16,3,26,4,26,26,3,26,6,5,15,15,15,2,2,15,15,2,16,16,16,1,1,1,0,0,0,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x93 : row12 7 49111517243488 ((options12 7 49111517243488).sublistsLen 4) [4,3,4,3,3,5,2,5,2,6,1,1,0,0,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x94 : row12 7 48829181995104 ((options12 7 48829181995104).sublistsLen 4) [4,5,4,4,7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x95 : row12 7 31654522529888 ((options12 7 31654522529888).sublistsLen 4) [5,5,4,5,4,5,3,5,3,6,5,1821227635385052,0,0,0,5,6,5,27,6,2,2,0,0,0,6,1,1,0,0,0,0,0,0,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x96 : row12 7 66421369088096 ((options12 7 66421369088096).sublistsLen 4) [4] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x97 : row12 7 31655600729184 ((options12 7 31655600729184).sublistsLen 4) [3,1,3,1,1] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x98 : row12 7 119702022402144 ((options12 7 119702022402144).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x99 : row12 7 101835865206880 ((options12 7 101835865206880).sublistsLen 4) [5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x100 : row12 7 31167605911648 ((options12 7 31167605911648).sublistsLen 4) [5,5,6,5,7] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x101 : row12 7 66077167202400 ((options12 7 66077167202400).sublistsLen 4) [6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x102 : row12 7 66635512950880 ((options12 7 66635512950880).sublistsLen 4) [4,5,4,5,4] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x103 : row12 7 66771878424672 ((options12 7 66771878424672).sublistsLen 4) [5,5,5,5,5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x104 : row12 7 137430566449248 ((options12 7 137430566449248).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x105 : row12 7 66490088568928 ((options12 7 66490088568928).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row7x106 : row12 7 66490357004400 ((options12 7 66490357004400).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem rows12 (k : ℕ) (hk : k ≤ 7) (m : ℕ) (hm : m ∈ cats k) :
    ∃ cs, row12 k m ((options12 k m).sublistsLen (11-k)) cs = true := by
  interval_cases k
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    · exact ⟨_, row0x0⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    · exact ⟨_, row1x0⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨_, row2x0⟩
    · exact ⟨_, row2x1⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨_, row3x0⟩
    · exact ⟨_, row3x1⟩
    · exact ⟨_, row3x2⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, row4x0⟩
    · exact ⟨_, row4x1⟩
    · exact ⟨_, row4x2⟩
    · exact ⟨_, row4x3⟩
    · exact ⟨_, row4x4⟩
    · exact ⟨_, row4x5⟩
    · exact ⟨_, row4x6⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, row5x0⟩
    · exact ⟨_, row5x1⟩
    · exact ⟨_, row5x2⟩
    · exact ⟨_, row5x3⟩
    · exact ⟨_, row5x4⟩
    · exact ⟨_, row5x5⟩
    · exact ⟨_, row5x6⟩
    · exact ⟨_, row5x7⟩
    · exact ⟨_, row5x8⟩
    · exact ⟨_, row5x9⟩
    · exact ⟨_, row5x10⟩
    · exact ⟨_, row5x11⟩
    · exact ⟨_, row5x12⟩
    · exact ⟨_, row5x13⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, row6x0⟩
    · exact ⟨_, row6x1⟩
    · exact ⟨_, row6x2⟩
    · exact ⟨_, row6x3⟩
    · exact ⟨_, row6x4⟩
    · exact ⟨_, row6x5⟩
    · exact ⟨_, row6x6⟩
    · exact ⟨_, row6x7⟩
    · exact ⟨_, row6x8⟩
    · exact ⟨_, row6x9⟩
    · exact ⟨_, row6x10⟩
    · exact ⟨_, row6x11⟩
    · exact ⟨_, row6x12⟩
    · exact ⟨_, row6x13⟩
    · exact ⟨_, row6x14⟩
    · exact ⟨_, row6x15⟩
    · exact ⟨_, row6x16⟩
    · exact ⟨_, row6x17⟩
    · exact ⟨_, row6x18⟩
    · exact ⟨_, row6x19⟩
    · exact ⟨_, row6x20⟩
    · exact ⟨_, row6x21⟩
    · exact ⟨_, row6x22⟩
    · exact ⟨_, row6x23⟩
    · exact ⟨_, row6x24⟩
    · exact ⟨_, row6x25⟩
    · exact ⟨_, row6x26⟩
    · exact ⟨_, row6x27⟩
    · exact ⟨_, row6x28⟩
    · exact ⟨_, row6x29⟩
    · exact ⟨_, row6x30⟩
    · exact ⟨_, row6x31⟩
    · exact ⟨_, row6x32⟩
    · exact ⟨_, row6x33⟩
    · exact ⟨_, row6x34⟩
    · exact ⟨_, row6x35⟩
    · exact ⟨_, row6x36⟩
    · exact ⟨_, row6x37⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, row7x0⟩
    · exact ⟨_, row7x1⟩
    · exact ⟨_, row7x2⟩
    · exact ⟨_, row7x3⟩
    · exact ⟨_, row7x4⟩
    · exact ⟨_, row7x5⟩
    · exact ⟨_, row7x6⟩
    · exact ⟨_, row7x7⟩
    · exact ⟨_, row7x8⟩
    · exact ⟨_, row7x9⟩
    · exact ⟨_, row7x10⟩
    · exact ⟨_, row7x11⟩
    · exact ⟨_, row7x12⟩
    · exact ⟨_, row7x13⟩
    · exact ⟨_, row7x14⟩
    · exact ⟨_, row7x15⟩
    · exact ⟨_, row7x16⟩
    · exact ⟨_, row7x17⟩
    · exact ⟨_, row7x18⟩
    · exact ⟨_, row7x19⟩
    · exact ⟨_, row7x20⟩
    · exact ⟨_, row7x21⟩
    · exact ⟨_, row7x22⟩
    · exact ⟨_, row7x23⟩
    · exact ⟨_, row7x24⟩
    · exact ⟨_, row7x25⟩
    · exact ⟨_, row7x26⟩
    · exact ⟨_, row7x27⟩
    · exact ⟨_, row7x28⟩
    · exact ⟨_, row7x29⟩
    · exact ⟨_, row7x30⟩
    · exact ⟨_, row7x31⟩
    · exact ⟨_, row7x32⟩
    · exact ⟨_, row7x33⟩
    · exact ⟨_, row7x34⟩
    · exact ⟨_, row7x35⟩
    · exact ⟨_, row7x36⟩
    · exact ⟨_, row7x37⟩
    · exact ⟨_, row7x38⟩
    · exact ⟨_, row7x39⟩
    · exact ⟨_, row7x40⟩
    · exact ⟨_, row7x41⟩
    · exact ⟨_, row7x42⟩
    · exact ⟨_, row7x43⟩
    · exact ⟨_, row7x44⟩
    · exact ⟨_, row7x45⟩
    · exact ⟨_, row7x46⟩
    · exact ⟨_, row7x47⟩
    · exact ⟨_, row7x48⟩
    · exact ⟨_, row7x49⟩
    · exact ⟨_, row7x50⟩
    · exact ⟨_, row7x51⟩
    · exact ⟨_, row7x52⟩
    · exact ⟨_, row7x53⟩
    · exact ⟨_, row7x54⟩
    · exact ⟨_, row7x55⟩
    · exact ⟨_, row7x56⟩
    · exact ⟨_, row7x57⟩
    · exact ⟨_, row7x58⟩
    · exact ⟨_, row7x59⟩
    · exact ⟨_, row7x60⟩
    · exact ⟨_, row7x61⟩
    · exact ⟨_, row7x62⟩
    · exact ⟨_, row7x63⟩
    · exact ⟨_, row7x64⟩
    · exact ⟨_, row7x65⟩
    · exact ⟨_, row7x66⟩
    · exact ⟨_, row7x67⟩
    · exact ⟨_, row7x68⟩
    · exact ⟨_, row7x69⟩
    · exact ⟨_, row7x70⟩
    · exact ⟨_, row7x71⟩
    · exact ⟨_, row7x72⟩
    · exact ⟨_, row7x73⟩
    · exact ⟨_, row7x74⟩
    · exact ⟨_, row7x75⟩
    · exact ⟨_, row7x76⟩
    · exact ⟨_, row7x77⟩
    · exact ⟨_, row7x78⟩
    · exact ⟨_, row7x79⟩
    · exact ⟨_, row7x80⟩
    · exact ⟨_, row7x81⟩
    · exact ⟨_, row7x82⟩
    · exact ⟨_, row7x83⟩
    · exact ⟨_, row7x84⟩
    · exact ⟨_, row7x85⟩
    · exact ⟨_, row7x86⟩
    · exact ⟨_, row7x87⟩
    · exact ⟨_, row7x88⟩
    · exact ⟨_, row7x89⟩
    · exact ⟨_, row7x90⟩
    · exact ⟨_, row7x91⟩
    · exact ⟨_, row7x92⟩
    · exact ⟨_, row7x93⟩
    · exact ⟨_, row7x94⟩
    · exact ⟨_, row7x95⟩
    · exact ⟨_, row7x96⟩
    · exact ⟨_, row7x97⟩
    · exact ⟨_, row7x98⟩
    · exact ⟨_, row7x99⟩
    · exact ⟨_, row7x100⟩
    · exact ⟨_, row7x101⟩
    · exact ⟨_, row7x102⟩
    · exact ⟨_, row7x103⟩
    · exact ⟨_, row7x104⟩
    · exact ⟨_, row7x105⟩
    · exact ⟨_, row7x106⟩

/-- The rejection cases contradict the graph assumptions. A successful
relabeling gives a permutation since it is an injection of a finite type. -/
theorem cell_sound (k m : ℕ) (a : List ℕ) (c : ℕ) (Q : SimpleGraph (Fin 12))
    (hm : Maximal (fun D : SimpleGraph (Fin 12) => D.CliqueFree 3) Q)
    (ht : ∀ i j, (∀ x, Q.Adj i x ↔ Q.Adj j x) → i = j)
    (hd : ∀ i, (Q.neighborFinset i).card ≤ 11-k) (e : Fin 12 ≃ Fin 12)
    (hg : ∀ i j, Q.Adj (e i) (e j) ↔ matrix12 k m a i j = true)
    (hc : cell12 k m a c = true) :
    ∃ b ∈ cores, ∃ p : Fin 12 ≃ Fin 12, ∀ i j,
      Q.Adj (p i) (p j) ↔ b.testBit (i.val * 12 + j.val) = true := by
  dsimp only [cell12] at hc
  split at hc
  · let i := Fin.ofNat 12 c
    have hle : ((univ : Finset (Fin 12)).filter
        (fun j => matrix12 k m a i j = true)).card ≤ (Q.neighborFinset (e i)).card := by
      apply card_le_card_of_injOn e _ e.injective.injOn
      intro j hj
      exact (Q.mem_neighborFinset _ _).mpr ((hg i j).mpr (mem_filter.mp hj).2)
    exact False.elim ((not_lt_of_ge (hle.trans (hd _))) (of_decide_eq_true hc))
  split at hc
  · let i := Fin.ofNat 12 ((c-12)/12)
    let j := Fin.ofNat 12 (c-12)
    obtain ⟨hne, h0, hn⟩ := of_decide_eq_true hc
    have hna : ¬Q.Adj (e i) (e j) := by
      intro ha
      exact Bool.false_ne_true (h0.symm.trans ((hg i j).mp ha))
    obtain ⟨z, hz, hu⟩ := common12 Q hm (e.injective.ne hne) hna
    obtain ⟨x, rfl⟩ := e.surjective z
    exact False.elim (hn x ⟨(hg i x).mp hz, (hg j x).mp hu⟩)
  split at hc
  · let i := Fin.ofNat 12 ((c-156)/12)
    let j := Fin.ofNat 12 (c-156)
    obtain ⟨hne, heq⟩ := of_decide_eq_true hc
    exfalso
    apply hne
    apply e.injective
    apply ht
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [hg, hg, heq x]
  · let p := lab12 (c-300)
    let b := cores.getD ((c-300) >>> 48) 0
    obtain ⟨hb, hinj, hv⟩ := of_decide_eq_true hc
    have hi : Function.Injective p := fun i j => hinj i j
    let u := Equiv.ofBijective p ⟨hi, Finite.surjective_of_injective hi⟩
    refine ⟨b, hb, u.trans e, ?_⟩
    intro i j
    change Q.Adj (e (p i)) (e (p j)) ↔ _
    rw [hg, hv i j]

open scoped Classical

theorem fromRow12 (k m : ℕ) (a : List ℕ) {as : List (List ℕ)} {cs : List ℕ}
    (h : row12 k m as cs = true) (hmem : a ∈ as) : ∃ c, cell12 k m a c = true := by
  induction as generalizing cs with
  | nil => simp at hmem
  | cons x xs ih =>
    cases cs with
    | nil => simp [row12] at h
    | cons c cs =>
      simp only [row12, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | ha
      · exact ⟨c,h.1⟩
      · exact ih h.2 ha

/-- A neighbour of v is adjacent to an outside vertex precisely when
there is no outside vertex adjacent to both. Thus the tags come from a
short list depending only on the unweighted outside graph. -/
theorem options12_mem {k m : ℕ} (r : ℕ) (hr : r < 2^k)
    (h : ∀ i : Fin k, r.testBit i.val = true ↔
      ¬∃ j : Fin k, r.testBit j.val = true ∧ m.testBit (i.val * 7 + j.val) = true) :
    r ∈ options12 k m := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hr, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hz := h ⟨i,List.mem_range.mp hi⟩
  change r.testBit i = true ↔ ¬∃ j : Fin k, r.testBit j.val = true ∧
    m.testBit (i*7+j.val) = true at hz
  have aux : ((List.range k).any fun j => r.testBit j && m.testBit (i*7+j)) = true ↔
      ∃ j : Fin k, r.testBit j.val = true ∧ m.testBit (i*7+j.val) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨j,hj,hb⟩
      exact ⟨⟨j,List.mem_range.mp hj⟩,Bool.and_eq_true_iff.mp hb⟩
    · rintro ⟨j,hj⟩
      exact ⟨j.val,List.mem_range.mpr j.isLt,Bool.and_eq_true_iff.mpr hj⟩
  rw [beq_iff_eq]
  rw [← aux] at hz
  exact Bool.eq_iff_iff.mpr (hz.trans (by simp))

private theorem incident12 {k m : ℕ}
    (Q : SimpleGraph (Fin 12))
    (hm : Maximal (fun D : SimpleGraph (Fin 12) => D.CliqueFree 3) Q)
    (ht : ∀ i j, (∀ x, Q.Adj i x ↔ Q.Adj j x) → i=j)
    (v : Fin 12) (B : Fin k → Fin 12) (A : Fin (11-k) → Fin 12)
    (hB : ∀ i, ¬Q.Adj v (B i)) (hA : ∀ i, Q.Adj v (A i))
    (ha : Function.Injective A)
    (hc : ∀ x, x = v ∨ (∃ i, x = B i) ∨ (∃ j, x = A j))
    (hg : ∀ i j, Q.Adj (B i) (B j) ↔ m.testBit (i.val*7+j.val) = true) :
    ∃ a ∈ (options12 k m).sublistsLen (11-k), ∃ t : Fin (11-k) ≃ Fin (11-k),
      ∀ i j, Q.Adj (A (t i)) (B j) ↔ (a.getD i.val 0).testBit j.val = true := by
  let r (i : Fin (11-k)) := Nat.ofBits fun j : Fin k => decide (Q.Adj (A i) (B j))
  have hr (i : Fin (11-k)) (j : Fin k) :
      Q.Adj (A i) (B j) ↔ (r i).testBit j.val = true := by
    simp [r, j.isLt]
  have sep (i j) : ¬ Q.Adj (A i) (A j) := fun h =>
    hm.1 _ (is3Clique_triple_iff.mpr ⟨hA i,hA j,h⟩)
  have hi : Function.Injective r := by
    intro i j h
    apply ha
    apply ht
    intro x
    rcases hc x with rfl | ⟨p,rfl⟩ | ⟨p,rfl⟩
    · exact iff_of_true (hA i).symm (hA j).symm
    · rw [hr,hr,h]
    · exact iff_of_false (sep i p) (sep j p)
  have mem (i) : r i ∈ options12 k m := by
    refine options12_mem _ (Nat.ofBits_lt_two_pow _) ?_
    intro j
    rw [← hr]
    constructor
    · rintro h ⟨l,hl,hjl⟩
      exact hm.1 _ (is3Clique_triple_iff.mpr ⟨h,(hr i l).mpr hl,(hg j l).mpr hjl⟩)
    · intro h
      by_contra hn
      have ne : A i ≠ B j := fun e => hB j (e ▸ hA i)
      obtain ⟨x,hx,hy⟩ := common12 Q hm ne hn
      rcases hc x with rfl | ⟨l,rfl⟩ | ⟨l,rfl⟩
      · exact hB j hy.symm
      · exact h ⟨l,(hr i l).mp hx,(hg j l).mp hy⟩
      · exact sep i l hx
  have so : (options12 k m).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  obtain ⟨a,ha',t,ht'⟩ := sortedTags r hi _ so mem
  exact ⟨a,ha',t,fun i j => by rw [ht',hr]⟩

/-- Put the outside first, then the neighbours sorted by their tags. -/
private theorem assemble12 {k m : ℕ} (hk : k ≤ 7)
    (Q : SimpleGraph (Fin 12)) (hm : Maximal (fun D : SimpleGraph (Fin 12) => D.CliqueFree 3) Q)
    (v : Fin 12) (B : Fin k → Fin 12) (A : Fin (11-k) → Fin 12)
    (hB : ∀ i, ¬Q.Adj v (B i)) (hA : ∀ i, Q.Adj v (A i))
    (hc : ∀ x, x = v ∨ (∃ i, x = B i) ∨ (∃ j, x = A j))
    (hg : ∀ i j, Q.Adj (B i) (B j) ↔ m.testBit (i.val*7+j.val) = true)
    (a : List ℕ) (t : Fin (11-k) ≃ Fin (11-k))
    (hr : ∀ i j, Q.Adj (A (t i)) (B j) ↔ (a.getD i.val 0).testBit j.val = true) :
    ∃ p : Fin 12 ≃ Fin 12, ∀ i j, Q.Adj (p i) (p j) ↔ matrix12 k m a i j = true := by
  let f (i : Fin 12) : Fin 12 :=
    if hi : i.val = 11 then v
    else if hj : i.val < k then B ⟨i.val,hj⟩ else A (t ⟨i.val-k,by omega⟩)
  have fc : f 11 = v := by simp [f]
  have fb (i : Fin 12) (hi : i.val < k) : f i = B ⟨i.val,hi⟩ := by
    simp only [f, dif_neg (show i.val ≠ 11 by omega), dif_pos hi]
  have fa (i : Fin 12) (hi : k ≤ i.val) (hj : i.val < 11) :
      f i = A (t ⟨i.val-k,by omega⟩) := by
    simp only [f, dif_neg hj.ne, dif_neg (not_lt.mpr hi)]
  have fs : Function.Surjective f := by
    intro x
    rcases hc x with h | ⟨j,h⟩ | ⟨j,h⟩
    · exact ⟨11,fc.trans h.symm⟩
    · exact ⟨⟨j.val,by omega⟩,(fb _ j.isLt).trans h.symm⟩
    · obtain ⟨l,rfl⟩ := t.surjective j
      let i : Fin 12 := ⟨k+l.val,by omega⟩
      have hi : k ≤ i.val := Nat.le_add_right _ _
      have hj : i.val < 11 := by dsimp [i]; omega
      have he : (⟨i.val-k,by omega⟩ : Fin (11-k)) = l := by
        ext; dsimp [i]; omega
      exact ⟨i, by rw [fa i hi hj, he, h]⟩
  have root (i : Fin 12) : Q.Adj v (f i) ↔ k ≤ i.val ∧ i.val < 11 := by
    by_cases hi : i.val = 11
    · rw [show i = 11 by exact Fin.ext hi, fc]
      simp
    by_cases hj : i.val < k
    · rw [fb i hj]
      exact iff_of_false (hB _) (by omega)
    rw [fa i (by omega) (by omega)]
    exact iff_of_true (hA _) (by omega)
  refine ⟨Equiv.ofBijective f fs.bijective_of_finite, ?_⟩
  intro i j
  change Q.Adj (f i) (f j) ↔ _
  unfold matrix12
  by_cases hi : i.val = 11
  · rw [if_pos hi, show i = 11 from Fin.ext hi, fc, decide_eq_true_eq, root]
  rw [if_neg hi]
  by_cases hj : j.val = 11
  · rw [if_pos hj, show j = 11 from Fin.ext hj, fc, decide_eq_true_eq, Q.adj_comm, root]
  rw [if_neg hj]
  by_cases hx : i.val < k
  · rw [if_pos hx, fb i hx]
    by_cases hy : j.val < k
    · rw [if_pos hy, fb j hy]
      exact hg _ _
    rw [if_neg hy, fa j (by omega) (by omega), Q.adj_comm]
    exact hr _ _
  rw [if_neg hx, fa i (by omega) (by omega)]
  by_cases hy : j.val < k
  · rw [if_pos hy, fb j hy]
    exact hr _ _
  rw [if_neg hy, fa j (by omega) (by omega)]
  exact iff_of_false (fun h => hm.1 _ (is3Clique_triple_iff.mpr ⟨hA _, hA _, h⟩))
    Bool.false_ne_true

/-- A maximum degree centre leaves at most seven vertices outside its
closed neighbourhood. Their induced graph determines all possible rows
of the neighbours. Ordering those rows makes the remaining search finite. -/
theorem classified12 (Q : SimpleGraph (Fin 12))
    (hm : Maximal (fun D : SimpleGraph (Fin 12) => D.CliqueFree 3) Q)
    (ht : ∀ i j, (∀ x, Q.Adj i x ↔ Q.Adj j x) → i=j) :
    ∃ b ∈ cores, ∃ p : Fin 12 ≃ Fin 12, ∀ i j,
      Q.Adj (p i) (p j) ↔ b.testBit (i.val * 12 + j.val) = true := by
  obtain ⟨k,hk,e,he,hd⟩ := ordered12 Q hm
  let o : Fin k ↪ Fin 12 :=
    ⟨fun i => e ⟨i.val,by omega⟩, fun i j h => by
      have hv := congrArg Fin.val (e.injective h)
      exact Fin.ext hv⟩
  have cf : (Q.comap o).CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap o Q).isContained hm.1
  obtain ⟨m,hmem,d,hg⟩ := classify hk _ cf
  let B (i : Fin k) := o (d i)
  let A (i : Fin (11-k)) := e ⟨k+i.val,by omega⟩
  have hb (i) : ¬Q.Adj (e 11) (B i) := by
    change ¬Q.Adj (e 11) (e ⟨(d i).val,by omega⟩)
    rw [he]
    exact fun h => (d i).isLt.not_ge h.1
  have ha (i) : Q.Adj (e 11) (A i) := (he _).mpr ⟨Nat.le_add_right _ _,by dsimp; omega⟩
  have inj : Function.Injective A := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (e.injective h)))
  have hc (x) : x = e 11 ∨ (∃ i, x = B i) ∨ (∃ j, x = A j) := by
    obtain ⟨i,rfl⟩ := e.surjective x
    by_cases hi : i.val = 11
    · exact Or.inl (congrArg e (Fin.ext hi))
    by_cases hj : i.val < k
    · refine Or.inr (Or.inl ⟨d.symm ⟨i.val,hj⟩,?_⟩)
      unfold B
      rw [d.apply_symm_apply]
      rfl
    refine Or.inr (Or.inr ⟨⟨i.val-k,by omega⟩,?_⟩)
    exact congrArg e (Fin.ext (Nat.add_sub_of_le (le_of_not_gt hj)).symm)
  obtain ⟨a,hsub,t,hr⟩ := incident12 (m := m) Q hm ht (e 11) B A hb ha inj hc hg
  obtain ⟨p,hp⟩ := assemble12 (m := m) hk Q hm (e 11) B A hb ha hc hg a t hr
  obtain ⟨cs,hs⟩ := rows12 k hk m hmem
  obtain ⟨c,hw⟩ := fromRow12 k m a hs hsub
  exact cell_sound k m a c Q hm ht hd p hp hw

end Small12

theorem result : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi Q hm htwin f hsurj hfib _ _ P _ hno
  exact False.elim (hno (Small12.bridge Small12.cores Small12.classified12 Small12.cover12
    n hlo hhi Q hm htwin f hsurj hfib))

end Child0

namespace Child1
-- Credit: @kumagi
open Finset SimpleGraph
open scoped Classical BigOperators
open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
namespace E18SparseEight
def d6Tag (p:Fin 6→Bool):Nat:=
  (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
  (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem d6TagLt : ∀ p:Fin 6→Bool,d6Tag p<64:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem d6TagBit : ∀ (p:Fin 6→Bool) (i:Fin 6),(d6Tag p).testBit i.val=p i:=by decide

def tcMask {n:Nat} (m:Nat) (i j:Fin n):Bool:=
  let a:=min i.val j.val
  let b:=max i.val j.val
  decide (a<b) && m.testBit (b*(b-1)/2+a)

noncomputable def d12tag {n:Nat}(Q:SimpleGraph (Fin n))(u:Fin 6↪Fin n)(x:Fin n):Nat:=
 d6Tag (fun i=>decide (Q.Adj x (u i)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem d12tag_bit {n:Nat}(Q:SimpleGraph (Fin n))(u:Fin 6↪Fin n)(x:Fin n)(i:Fin 6):
 (d12tag Q u x).testBit i.val=decide (Q.Adj x (u i)):=d6TagBit _ _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem d12tag_lt {n:Nat}(Q:SimpleGraph (Fin n))(u:Fin 6↪Fin n)(x:Fin n):d12tag Q u x<64:=d6TagLt _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem d12nonedge_common {n:Nat}(Q:SimpleGraph (Fin n))
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 {x y:Fin n}(hne:x≠y)(hn:¬Q.Adj x y):∃ z,Q.Adj x z∧Q.Adj y z:=by
 classical
 obtain ⟨s,hx,hy,hX,hY⟩:=Q.exists_of_maximal_cliqueFree_not_adj (n:=2) hm hne hn
 have hs:s.card=1:=by
   have h:=hX.card_eq
   rw [card_insert_of_notMem hx] at h
   omega
 obtain ⟨z,hz⟩:=card_pos.mp (show 0<s.card by omega)
 exact ⟨z,hX.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (fun he=>hx (he.symm ▸ hz)),hY.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (fun he=>hy (he.symm ▸ hz))⟩

noncomputable def d12b {n:Nat}(u v:Fin 6↪Fin n)(x:Fin 18):Fin n:=
 if h:x.val<12 then u ⟨x.val/2,by omega⟩ else v ⟨x.val-12,by omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem d12fiberCard {n:Nat}(w:Fin n→Nat)(hw:∀ i,1≤w i∧w i≤2)
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter (fun i=>w i=2))(hV:univ.image v=univ.filter (fun i=>w i=1)):
 ∀ i:Fin n,((univ:Finset (Fin 18)).filter (fun x=>d12b u v x=i)).card=w i:=by
 classical
 have hu(i:Fin 6):w (u i)=2:=by
   have H:u i∈univ.filter (fun i=>w i=2):=hU ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
   exact (mem_filter.mp H).2
 have hv(i:Fin 6):w (v i)=1:=by
   have H:v i∈univ.filter (fun i=>w i=1):=hV ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
   exact (mem_filter.mp H).2
 have hdis(i j:Fin 6):u i≠v j:=fun h=>by have H:=hu i;rw [h,hv] at H;omega
 intro i
 rcases show w i=1∨w i=2 by have H:=hw i;omega with h1|h2
 · have H:i∈univ.filter (fun i=>w i=1):=mem_filter.mpr ⟨mem_univ _,h1⟩
   rw [←hV] at H
   obtain ⟨j,_,rfl⟩:=mem_image.mp H
   let z:Fin 18:=⟨12+j.val,by omega⟩
   have he:((univ:Finset (Fin 18)).filter (fun x=>d12b u v x=v j))={z}:=by
     ext x
     simp only [mem_filter,mem_univ,true_and,mem_singleton]
     change (d12b u v x=v j)↔x=z
     unfold d12b
     by_cases hx:x.val<12
     · rw [dif_pos hx]
       exact ⟨fun h=>(hdis _ _ h).elim,fun h=>by subst x;have :=j.isLt;change 12+j.val<12 at hx;omega⟩
     · rw [dif_neg hx]
       constructor
       · intro h
         have hh:=congrArg Fin.val (v.injective h)
         apply Fin.ext
         change x.val-12=j.val at hh
         change x.val=12+j.val
         omega
       · intro h
         subst x
         congr 1
         apply Fin.ext
         change 12+j.val-12=j.val
         omega
   rw [he,card_singleton,hv]
 · have H:i∈univ.filter (fun i=>w i=2):=mem_filter.mpr ⟨mem_univ _,h2⟩
   rw [←hU] at H
   obtain ⟨j,_,rfl⟩:=mem_image.mp H
   let a:Fin 18:=⟨2*j.val,by omega⟩
   let b:Fin 18:=⟨2*j.val+1,by omega⟩
   have hab:a≠b:=fun h=>by have H:=congrArg Fin.val h;change 2*j.val=2*j.val+1 at H;omega
   have he:((univ:Finset (Fin 18)).filter (fun x=>d12b u v x=u j))={a,b}:=by
     ext x
     simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
     change (d12b u v x=u j)↔x=a∨x=b
     unfold d12b
     by_cases hx:x.val<12
     · rw [dif_pos hx]
       constructor
       · intro h
         have hh:=congrArg Fin.val (u.injective h)
         change x.val/2=j.val at hh
         rcases show x.val=2*j.val∨x.val=2*j.val+1 by omega with h|h
         · exact Or.inl (Fin.ext h)
         · exact Or.inr (Fin.ext h)
       · rintro (rfl|rfl) <;> congr 1 <;> apply Fin.ext <;> simp [a,b] <;> omega
     · rw [dif_neg hx]
       constructor
       · intro h;exact (hdis _ _ h.symm).elim
       · rintro (rfl|rfl)
         · have :=j.isLt;change ¬2*j.val<12 at hx;omega
         · have :=j.isLt;change ¬2*j.val+1<12 at hx;omega
   rw [he,card_pair hab,hu]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem firstD12lift {n:Nat}(Q:SimpleGraph (Fin n))(f:Fin 18→Fin n)
 (w:Fin n→Nat)(hw:∀ i,1≤w i∧w i≤2)
 (hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=w i)
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter (fun i=>w i=2))(hV:univ.image v=univ.filter (fun i=>w i=1))
 (g:Fin 10↪Fin 18)(hg:∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
  ¬Q.Adj (d12b u v (g i)) (d12b u v (g j))):
 ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j):=by
 classical
 let b:=d12b u v
 let E (i:Fin n):{x:Fin 18 // b x=i}≃{x:Fin 18 // f x=i}:=Fintype.equivOfCardEq (by
   have H:((univ:Finset (Fin 18)).filter (fun x=>b x=i)).card=w i:=d12fiberCard w hw u v hU hV i
   simpa only [Fintype.card_subtype,hf,H] using (show w i=w i from rfl))
 let F:=Equiv.ofFiberEquiv E
 have hF (x:Fin 18):f (F x)=b x:=Equiv.ofFiberEquiv_map E x
 refine ⟨g.trans F.toEmbedding,?_⟩
 intro i j hij hbit had
 change Q.Adj (f (F (g i))) (f (F (g j))) at had
 rw [hF,hF] at had
 exact hg i j hij hbit had

def cpAllowed : List Nat:=[0,1,2,4,5,6,8,9,10,12,13,14,16,17,18,32,33,34,48,49,50]

def cpUpper (a b:Nat)(i j:Fin 14):Bool:=
 let x:=min i.val j.val
 let y:=max i.val j.val
 if hx:x<12 then
   if hy:y<12 then tcMask 13057 (⟨x/2,by omega⟩:Fin 6) ⟨y/2,by omega⟩
   else (if y=12 then a else b).testBit (x/2)
 else decide (x<y) && (a &&& b)==0

def cpTable : List (Nat×Nat×Nat):=List.flatten [[(1,1,66399469452),(1,4,198992273172),(4,1,198992272990),(1,5,66401769762),(5,1,66303885794),(1,8,198992273172),(8,1,198992272990),(1,9,66401764272),(9,1,66303880304),(1,12,198992273172),(12,1,198992272990),(1,13,198998033472),(13,1,198997534064),(1,16,109993157652),(16,1,109993157470),(1,17,66399474942)],[(17,1,66301590974),(1,32,109993157652),(32,1,109993157470),(1,33,66399469452),(33,1,66301585484),(1,48,109993157652),(48,1,109993157470),(1,49,109998917952),(49,1,109998418544),(2,2,22125797772),(2,4,198991126182),(4,2,198991126000),(2,6,22128098082),(6,2,22030214114),(2,8,198991126182),(8,2,198991126000)],[(2,10,22128092592),(10,2,22030208624),(2,12,198991126182),(12,2,198991126000),(2,14,198998038542),(14,2,198997539134),(2,16,109992010662),(16,2,109992010480),(2,18,22125803262),(18,2,22027919294),(2,32,109992010662),(32,2,109992010480),(2,34,22125797772),(34,2,22027913804),(2,48,109992010662),(48,2,109992010480)],[(2,50,109998923022),(50,2,109998423614),(4,4,22128098082),(4,5,66401769762),(5,4,66303885794),(4,6,22128098082),(6,4,22030214114),(4,8,199020007424),(8,4,199013015712),(4,9,198992272990),(9,4,198992273172),(4,10,198991126000),(10,4,198991126182),(4,12,199222767072),(12,4,199124883104),(4,13,199109401456)],[(13,4,199214776544),(4,14,199109406526),(14,4,199214781614),(5,5,66401769762),(5,8,198992273172),(8,5,198992272990),(5,9,198998033472),(9,5,198997534064),(5,12,199214776544),(12,5,199109401456),(5,13,198998033472),(13,5,198997534064),(6,6,22128098082),(6,8,198991126182),(8,6,198991126000),(6,10,198998038542)],[(10,6,198997539134),(6,12,199214781614),(12,6,199109406526),(6,14,198998038542),(14,6,198997539134),(8,8,22128092592),(8,9,66401764272),(9,8,66303880304),(8,10,22128092592),(10,8,22030208624),(8,12,199222767072),(12,8,199124883104),(8,13,199109401456),(13,8,199214776544),(8,14,199109406526),(14,8,199214781614)],[(9,9,66401764272),(9,12,199214776544),(12,9,199109401456),(9,13,198998033472),(13,9,198997534064),(10,10,22128092592),(10,12,199214781614),(12,10,199109406526),(10,14,198998038542),(14,10,198997539134),(12,12,199222767072),(12,13,199109401456),(13,12,199214776544),(12,14,199109406526),(14,12,199214781614),(13,13,198998033472)],[(14,14,198998038542),(16,16,22125803262),(16,17,66399474942),(17,16,66301590974),(16,18,22125803262),(18,16,22027919294),(16,32,110050856384),(32,16,110043864672),(16,33,109993157470),(33,16,109993157652),(16,34,109992010480),(34,16,109992010662),(16,48,110673118752),(48,16,110575234784),(16,49,110529788656),(49,16,110635163744)],[(16,50,110529793726),(50,16,110635168814),(17,17,66399474942),(17,32,109993157652),(32,17,109993157470),(17,33,109998917952),(33,17,109998418544),(17,48,110635163744),(48,17,110529788656),(17,49,109998917952),(49,17,109998418544),(18,18,22125803262),(18,32,109992010662),(32,18,109992010480),(18,34,109998923022),(34,18,109998423614)],[(18,48,110635168814),(48,18,110529793726),(18,50,109998923022),(50,18,109998423614),(32,32,22125797772),(32,33,66399469452),(33,32,66301585484),(32,34,22125797772),(34,32,22027913804),(32,48,110673118752),(48,32,110575234784),(32,49,110529788656),(49,32,110635163744),(32,50,110529793726),(50,32,110635168814),(33,33,66399469452)],[(33,48,110635163744),(48,33,110529788656),(33,49,109998917952),(49,33,109998418544),(34,34,22125797772),(34,48,110635168814),(48,34,110529793726),(34,50,109998923022),(50,34,109998423614),(48,48,110673118752),(48,49,110529788656),(49,48,110635163744),(48,50,110529793726),(50,48,110635168814),(49,49,109998917952),(50,50,109998923022)]]

def cpMap (c:Nat)(i:Fin 10):Fin 14:=Fin.ofNat 14 (c/14^i.val)

def cpValid (a b c:Nat):Prop:=
 Function.Injective (cpMap c) ∧ ∀ i j:Fin 10,i<j→
 (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
 cpUpper a b (cpMap c i) (cpMap c j)=false
instance (a b c:Nat):Decidable (cpValid a b c):=by unfold cpValid Function.Injective;infer_instance

def cpGood (a b:Nat):Bool:=(cpTable.find? (fun t=>t.1==a && t.2.1==b)).isSome

def cpGroup (k:Fin 4):Nat:= (if k.val/2=0 then 1 else 2)+2^(2+2*(k.val%2))+2^(3+2*(k.val%2))

def cpForce (k:Fin 4)(a b:Nat):Prop:=
 a∈cpAllowed→b∈cpAllowed→a.testBit (k.val/2)=true→a.testBit (2+2*(k.val%2))=true→
 b.testBit (k.val/2)=true→b.testBit (3+2*(k.val%2))=true→
 (a=cpGroup k ∧ b=cpGroup k)∨(a≠b ∧ cpGood a b=true)
instance (k:Fin 4)(a b:Nat):Decidable (cpForce k a b):=by unfold cpForce;infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpAllowedComplete : ∀ a:Fin 64,
 (∀ i j:Fin 6,tcMask 13057 i j=true→¬(a.val.testBit i.val=true ∧ a.val.testBit j.val=true))→a.val∈cpAllowed:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpExtra : ∀ a:Fin 64,a.val∈cpAllowed→a.val≠0→∃ k:Fin 4,cpGood a.val (cpGroup k)=true:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpGroupInj : Function.Injective cpGroup:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert0 : ∀ t∈([(1,1,66399469452),(1,4,198992273172),(4,1,198992272990),(1,5,66401769762),(5,1,66303885794),(1,8,198992273172),(8,1,198992272990),(1,9,66401764272),(9,1,66303880304),(1,12,198992273172),(12,1,198992272990),(1,13,198998033472),(13,1,198997534064),(1,16,109993157652),(16,1,109993157470),(1,17,66399474942)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert1 : ∀ t∈([(17,1,66301590974),(1,32,109993157652),(32,1,109993157470),(1,33,66399469452),(33,1,66301585484),(1,48,109993157652),(48,1,109993157470),(1,49,109998917952),(49,1,109998418544),(2,2,22125797772),(2,4,198991126182),(4,2,198991126000),(2,6,22128098082),(6,2,22030214114),(2,8,198991126182),(8,2,198991126000)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert2 : ∀ t∈([(2,10,22128092592),(10,2,22030208624),(2,12,198991126182),(12,2,198991126000),(2,14,198998038542),(14,2,198997539134),(2,16,109992010662),(16,2,109992010480),(2,18,22125803262),(18,2,22027919294),(2,32,109992010662),(32,2,109992010480),(2,34,22125797772),(34,2,22027913804),(2,48,109992010662),(48,2,109992010480)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert3 : ∀ t∈([(2,50,109998923022),(50,2,109998423614),(4,4,22128098082),(4,5,66401769762),(5,4,66303885794),(4,6,22128098082),(6,4,22030214114),(4,8,199020007424),(8,4,199013015712),(4,9,198992272990),(9,4,198992273172),(4,10,198991126000),(10,4,198991126182),(4,12,199222767072),(12,4,199124883104),(4,13,199109401456)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert4 : ∀ t∈([(13,4,199214776544),(4,14,199109406526),(14,4,199214781614),(5,5,66401769762),(5,8,198992273172),(8,5,198992272990),(5,9,198998033472),(9,5,198997534064),(5,12,199214776544),(12,5,199109401456),(5,13,198998033472),(13,5,198997534064),(6,6,22128098082),(6,8,198991126182),(8,6,198991126000),(6,10,198998038542)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert5 : ∀ t∈([(10,6,198997539134),(6,12,199214781614),(12,6,199109406526),(6,14,198998038542),(14,6,198997539134),(8,8,22128092592),(8,9,66401764272),(9,8,66303880304),(8,10,22128092592),(10,8,22030208624),(8,12,199222767072),(12,8,199124883104),(8,13,199109401456),(13,8,199214776544),(8,14,199109406526),(14,8,199214781614)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert6 : ∀ t∈([(9,9,66401764272),(9,12,199214776544),(12,9,199109401456),(9,13,198998033472),(13,9,198997534064),(10,10,22128092592),(10,12,199214781614),(12,10,199109406526),(10,14,198998038542),(14,10,198997539134),(12,12,199222767072),(12,13,199109401456),(13,12,199214776544),(12,14,199109406526),(14,12,199214781614),(13,13,198998033472)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert7 : ∀ t∈([(14,14,198998038542),(16,16,22125803262),(16,17,66399474942),(17,16,66301590974),(16,18,22125803262),(18,16,22027919294),(16,32,110050856384),(32,16,110043864672),(16,33,109993157470),(33,16,109993157652),(16,34,109992010480),(34,16,109992010662),(16,48,110673118752),(48,16,110575234784),(16,49,110529788656),(49,16,110635163744)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert8 : ∀ t∈([(16,50,110529793726),(50,16,110635168814),(17,17,66399474942),(17,32,109993157652),(32,17,109993157470),(17,33,109998917952),(33,17,109998418544),(17,48,110635163744),(48,17,110529788656),(17,49,109998917952),(49,17,109998418544),(18,18,22125803262),(18,32,109992010662),(32,18,109992010480),(18,34,109998923022),(34,18,109998423614)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert9 : ∀ t∈([(18,48,110635168814),(48,18,110529793726),(18,50,109998923022),(50,18,109998423614),(32,32,22125797772),(32,33,66399469452),(33,32,66301585484),(32,34,22125797772),(34,32,22027913804),(32,48,110673118752),(48,32,110575234784),(32,49,110529788656),(49,32,110635163744),(32,50,110529793726),(50,32,110635168814),(33,33,66399469452)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCert10 : ∀ t∈([(33,48,110635163744),(48,33,110529788656),(33,49,109998917952),(49,33,109998418544),(34,34,22125797772),(34,48,110635168814),(48,34,110529793726),(34,50,109998923022),(50,34,109998423614),(48,48,110673118752),(48,49,110529788656),(49,48,110635163744),(48,50,110529793726),(50,48,110635168814),(49,49,109998917952),(50,50,109998923022)]:List (Nat×Nat×Nat)),cpValid t.1 t.2.1 t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpTableValid : ∀ t∈cpTable,cpValid t.1 t.2.1 t.2.2:=by
 intro t ht
 unfold cpTable at ht
 obtain ⟨l,hl,hm⟩:=List.mem_flatten.mp ht
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
 rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact cpCert0 t hm
 · exact cpCert1 t hm
 · exact cpCert2 t hm
 · exact cpCert3 t hm
 · exact cpCert4 t hm
 · exact cpCert5 t hm
 · exact cpCert6 t hm
 · exact cpCert7 t hm
 · exact cpCert8 t hm
 · exact cpCert9 t hm
 · exact cpCert10 t hm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpForce0 : ∀ a b:Fin 64,cpForce 0 a.val b.val:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpForce1 : ∀ a b:Fin 64,cpForce 1 a.val b.val:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpForce2 : ∀ a b:Fin 64,cpForce 2 a.val b.val:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpForce3 : ∀ a b:Fin 64,cpForce 3 a.val b.val:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpForced (k:Fin 4)(a b:Fin 64):cpForce k a.val b.val:=by
 fin_cases k
 · exact cpForce0 a b
 · exact cpForce1 a b
 · exact cpForce2 a b
 · exact cpForce3 a b

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpMapOfGood (a b:Nat)(hg:cpGood a b=true):
 ∃ e:Fin 10↪Fin 14,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
 cpUpper a b (e i) (e j)=false:=by
 unfold cpGood at hg
 cases he:cpTable.find? (fun t=>t.1==a && t.2.1==b) with
 | none=>simp [he] at hg
 | some z=>
   have hm:=List.mem_of_find?_eq_some he
   have hh:=List.find?_some he
   simp only [Bool.and_eq_true,beq_iff_eq] at hh
   obtain ⟨hi,hc⟩:=cpTableValid z hm
   refine ⟨⟨cpMap z.2.2,hi⟩,?_⟩
   simpa [hh.1,hh.2] using hc

def cpInc (a b:Fin 6)(i:Fin 14):Fin 18:=
 if h:i.val<12 then ⟨i.val,by omega⟩ else if i.val=12 then ⟨12+a.val,by omega⟩ else ⟨12+b.val,by omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpInc_inj (a b:Fin 6)(hab:a≠b):Function.Injective (cpInc a b):=by
 intro i j h
 have H:=congrArg Fin.val h
 by_cases hi:i.val<12 <;> by_cases hj:j.val<12
 · exact Fin.ext (by simpa [cpInc,hi,hj] using H)
 · by_cases hj':j.val=12 <;> simp [cpInc,hi,hj,hj'] at H <;> omega
 · by_cases hi':i.val=12 <;> simp [cpInc,hi,hj,hi'] at H <;> omega
 · by_cases hi':i.val=12 <;> by_cases hj':j.val=12 <;> simp [cpInc,hi,hj,hi',hj'] at H
   · exact Fin.ext (by omega)
   · exact (hab (Fin.ext (by omega))).elim
   · exact (hab (Fin.ext (by omega))).elim
   · exact Fin.ext (by have h1:=i.isLt;have h2:=j.isLt;omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpTagAllowed {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)(u:Fin 6↪Fin n)
 (hD:∀ i j:Fin 6,tcMask 13057 i j=true↔Q.Adj (u i) (u j))(x:Fin n):
 d12tag Q u x∈cpAllowed:=by
 let a:Fin 64:=⟨d12tag Q u x,d12tag_lt Q u x⟩
 apply cpAllowedComplete a
 intro i j h hij
 change (d12tag Q u x).testBit i.val=true ∧ (d12tag Q u x).testBit j.val=true at hij
 rw [d12tag_bit,d12tag_bit] at hij
 have had:Q.Adj (u i) (u j):=(hD i j).mp h
 exact Q.isIndepSet_neighborSet_of_triangleFree ht x (of_decide_eq_true hij.1) (of_decide_eq_true hij.2) had.ne had

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpIntersectNoEdge {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)(u:Fin 6↪Fin n)
 (x y:Fin n)(h:Q.Adj x y):d12tag Q u x &&& d12tag Q u y=0:=by
 apply Nat.eq_of_testBit_eq
 intro k
 rw [Nat.testBit_and,Nat.zero_testBit]
 by_cases hk:k<6
 · let j:Fin 6:=⟨k,hk⟩
   change ((d12tag Q u x).testBit j.val && (d12tag Q u y).testBit j.val)=false
   rw [d12tag_bit,d12tag_bit]
   by_cases ha:Q.Adj x (u j)
   · have hb:¬Q.Adj y (u j):=fun hb=>Q.isIndepSet_neighborSet_of_triangleFree ht _ ha.symm hb.symm h.ne h
     simp [ha,hb]
   · simp [ha]
 · have hk':6≤k:=by omega
   have H:d12tag Q u x<2^k:=lt_of_lt_of_le (d12tag_lt Q u x) (by exact Nat.pow_le_pow_right (by decide : 0<2) hk')
   rw [Nat.testBit_eq_false_of_lt H]
   simp

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpUpperSym (a b:Nat)(i j:Fin 14):cpUpper a b i j=cpUpper a b j i:=by
 simp only [cpUpper,min_comm,max_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpUpperSound {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)
 (u v:Fin 6↪Fin n)(hD:∀ i j:Fin 6,tcMask 13057 i j=true↔Q.Adj (u i) (u j))
 (a b:Fin 6)(i j:Fin 14)(had:Q.Adj (d12b u v (cpInc a b i)) (d12b u v (cpInc a b j))):
 cpUpper (d12tag Q u (v a)) (d12tag Q u (v b)) i j=true:=by
 classical
 have H (i j:Fin 14)(hle:i.val≤j.val)
     (had:Q.Adj (d12b u v (cpInc a b i)) (d12b u v (cpInc a b j))):
     cpUpper (d12tag Q u (v a)) (d12tag Q u (v b)) i j=true:=by
   by_cases hi:i.val<12 <;> by_cases hj:j.val<12
   · unfold cpUpper
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_pos hj]
     apply (hD _ _).mpr
     simpa [cpInc,d12b,hi,hj] using had
   · unfold cpUpper
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_neg hj]
     by_cases h:j.val=12
     · have H0:=d12tag_bit Q u (v a) ⟨i.val/2,by omega⟩
       have ha:Q.Adj (v a) (u ⟨i.val/2,by omega⟩):=by
         simpa [cpInc,d12b,hi,hj,h] using had.symm
       rw [if_pos h]
       exact H0.trans (decide_eq_true ha)
     · have H0:=d12tag_bit Q u (v b) ⟨i.val/2,by omega⟩
       have ha:Q.Adj (v b) (u ⟨i.val/2,by omega⟩):=by
         simpa [cpInc,d12b,hi,hj,h] using had.symm
       rw [if_neg h]
       exact H0.trans (decide_eq_true ha)
   · omega
   · have hne:i≠j:=fun h=>by subst j;exact Q.irrefl had
     have hi':i.val=12:=by have h0:=i.isLt;have h1:=j.isLt;have h2:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hj':j.val=13:=by have h0:=j.isLt;have h2:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hb:Q.Adj (v a) (v b):=by simpa [cpInc,d12b,hi,hj,hi',hj'] using had
     unfold cpUpper
     simp [min_eq_left hle,max_eq_right hle,hi,hi',hj',cpIntersectNoEdge Q ht u _ _ hb]
 rcases le_total i.val j.val with h|h
 · exact H i j h had
 · rw [cpUpperSym]
   exact H j i h had.symm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpPairEmbedding {n:Nat}(Q:SimpleGraph (Fin n))(f:Fin 18→Fin n)
 (w:Fin n→Nat)(ht:Q.CliqueFree 3)(hw:∀ i,1≤w i∧w i≤2)
 (hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=w i)
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter (fun i=>w i=2))
 (hV:univ.image v=univ.filter (fun i=>w i=1))
 (hD:∀ i j:Fin 6,tcMask 13057 i j=true↔Q.Adj (u i) (u j))
 (a b:Fin 6)(hne:a≠b)
 (hg:cpGood (d12tag Q u (v a)) (d12tag Q u (v b))=true):
 ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j):=by
 obtain ⟨e,he⟩:=cpMapOfGood _ _ hg
 apply firstD12lift Q f w hw hf u v hU hV (e.trans ⟨cpInc a b,cpInc_inj a b hne⟩)
 intro i j hij hb had
 exact Bool.noConfusion ((cpUpperSound Q ht u v hD a b (e i) (e j) had).symm.trans (he i j hij hb))

def cpEnd (k:Fin 4):Fin 6:=⟨k.val/2,by omega⟩

def cpSide (k:Fin 4)(j:Fin 2):Fin 6:=⟨2+2*(k.val%2)+j.val,by omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpMustNo : ∀ (k:Fin 4)(j:Fin 2),cpEnd k≠cpSide k j ∧
 tcMask 13057 (cpEnd k) (cpSide k j)=false ∧
 ∀ z:Fin 6,¬(tcMask 13057 (cpEnd k) z=true ∧ tcMask 13057 (cpSide k j) z=true):=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpWeightedTripleTwo {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)
 (ha:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤7)
 (T:Finset (Fin n))(hT:T.card=3)(hi:Q.IsIndepSet (T:Set (Fin n)))(hw:∀ i∈T,w i=2)
 (x y:Fin n)(hx:w x=1)(hy:w y=1)(hne:x≠y)(hn:¬Q.Adj x y)
 (hnx:∀ i∈T,¬Q.Adj x i)(hny:∀ i∈T,¬Q.Adj y i):False:=by
 classical
 have hxT:x∉T:=fun h=>by have H:=hw x h;omega
 have hyT:y∉T:=fun h=>by have H:=hw y h;omega
 have hI:Q.IsIndepSet (↑(insert x (insert y T)):Set (Fin n)):=by
   intro a ha b hb hne' had
   simp only [coe_insert,Set.mem_insert_iff,mem_coe] at ha hb
   rcases ha with rfl|rfl|ha <;> rcases hb with rfl|rfl|hb
   all_goals first | exact hne' rfl | exact hn had | exact hn had.symm |
     exact hnx _ hb had | exact hny _ hb had | exact hnx _ ha had.symm |
     exact hny _ ha had.symm | exact hi ha hb hne' had
 have H:=ha _ hI
 have hsum:(∑ i∈T,w i)=6:=by
   rw [show (∑ i∈T,w i)=∑ _i∈T,(2:Nat) from sum_congr rfl hw];simp [hT]
 rw [sum_insert (by simp [hne,hxT]),sum_insert hyT,hx,hy,hsum] at H
 omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem cpCoreImpossible {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(f:Fin 18→Fin n)
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 (hw:∀ i,1≤w i∧w i≤2)
 (hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=w i)
 (ha:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤7)
 (hn:¬∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j))
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter fun i=>w i=2)
 (hV:univ.image v=univ.filter fun i=>w i=1)
 (hD:∀ i j:Fin 6,tcMask 13057 i j=true↔Q.Adj (u i) (u j)):False:=by
 classical
 have hUw (i:Fin 6):w (u i)=2:=by
   have H:u i∈univ.filter (fun i=>w i=2):=hU ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
   exact (mem_filter.mp H).2
 have hVw (i:Fin 6):w (v i)=1:=by
   have H:v i∈univ.filter (fun i=>w i=1):=hV ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
   exact (mem_filter.mp H).2
 let tag (i:Fin 6):Nat:=d12tag Q u (v i)
 have haTag (i:Fin 6):tag i∈cpAllowed:=cpTagAllowed Q hm.1 u hD (v i)
 have hbit (i j:Fin 6):(tag i).testBit j.val=decide (Q.Adj (v i) (u j)):=d12tag_bit Q u (v i) j
 have hbad (i j:Fin 6)(hne:i≠j):cpGood (tag i) (tag j)≠true:=fun h=>hn (cpPairEmbedding Q f w hm.1 hw hf u v hU hV hD i j hne h)
 have hmust (k:Fin 4)(j:Fin 2):∃ i:Fin 6,(tag i).testBit (cpEnd k).val=true ∧ (tag i).testBit (cpSide k j).val=true:=by
   obtain ⟨z,hz1,hz2⟩:=d12nonedge_common Q hm (u.injective.ne (cpMustNo k j).1)
     (fun had=>Bool.noConfusion ((hD _ _).mpr had |>.symm.trans (cpMustNo k j).2.1))
   rcases show w z=1∨w z=2 by have H:=hw z;omega with h1|h2
   · have hz:z∈univ.image v:=hV.symm ▸ mem_filter.mpr ⟨mem_univ _,h1⟩
     obtain ⟨i,_,rfl⟩:=mem_image.mp hz
     exact ⟨i,(hbit i _).trans (decide_eq_true hz1.symm),(hbit i _).trans (decide_eq_true hz2.symm)⟩
   · have hz:z∈univ.image u:=hU.symm ▸ mem_filter.mpr ⟨mem_univ _,h2⟩
     obtain ⟨i,_,rfl⟩:=mem_image.mp hz
     exact ((cpMustNo k j).2.2 i ⟨(hD _ _).mpr hz1,(hD _ _).mpr hz2⟩).elim
 have hgroup (k:Fin 4):∃ i:Fin 6,tag i=cpGroup k:=by
   obtain ⟨i,hi0,hi1⟩:=hmust k 0
   obtain ⟨j,hj0,hj1⟩:=hmust k 1
   have hside:(cpSide k 1).val=3+2*(k.val%2):=by change 2+2*(k.val%2)+1=3+2*(k.val%2);omega
   rw [hside] at hj1
   have H:=cpForced k ⟨tag i,d12tag_lt Q u (v i)⟩ ⟨tag j,d12tag_lt Q u (v j)⟩
   have H':(tag i=cpGroup k ∧ tag j=cpGroup k)∨(tag i≠tag j ∧ cpGood (tag i) (tag j)=true):=
     H (haTag i) (haTag j) hi0 hi1 hj0 hj1
   rcases H' with h|h
   · exact ⟨i,h.1⟩
   · exact (hbad i j (fun he=>h.1 (congrArg tag he)) h.2).elim
 choose g hg using hgroup
 have hgi:Function.Injective g:=fun i j h=>cpGroupInj ((hg i).symm.trans ((congrArg tag h).trans (hg j)))
 let G:Finset (Fin 6):=univ.image g
 have hGc:G.card=4:=by simp [G,card_image_of_injective _ hgi]
 let X:Finset (Fin 6):=univ\G
 have hXc:X.card=2:=by unfold X;rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hGc]
 have hzero (i:Fin 6)(hi:i∈X):tag i=0:=by
   by_contra h
   obtain ⟨k,hk⟩:=cpExtra ⟨tag i,d12tag_lt Q u (v i)⟩ (haTag i) h
   have hne:i≠g k:=fun he=>(mem_sdiff.mp hi).2 (mem_image.mpr ⟨k,mem_univ _,he.symm⟩)
   rw [←hg] at hk
   exact hbad i (g k) hne hk
 obtain ⟨a,b,hab,hX⟩:=card_eq_two.mp hXc
 have haX:a∈X:=by rw [hX];simp
 have hbX:b∈X:=by rw [hX];simp
 let c:=g 3
 have hcG:c∈G:=mem_image.mpr ⟨3,mem_univ _,rfl⟩
 have hac:a≠c:=fun he=>(mem_sdiff.mp haX).2 (he.symm ▸ hcG)
 have hbc:b≠c:=fun he=>(mem_sdiff.mp hbX).2 (he.symm ▸ hcG)
 let T:Finset (Fin n):={u 0,u 2,u 3}
 have hT:T.card=3:=by simp [T,u.injective.ne (by decide : (0:Fin 6)≠2),u.injective.ne (by decide : (0:Fin 6)≠3),u.injective.ne (by decide : (2:Fin 6)≠3)]
 have hTI:Q.IsIndepSet (T:Set (Fin n)):=by
   intro x hx y hy hne had
   simp only [T,mem_coe,mem_insert,mem_singleton] at hx hy
   rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
   all_goals first | exact hne rfl | exact Bool.noConfusion ((hD _ _).mpr had)
 have hTw (i:Fin n)(hi:i∈T):w i=2:=by
   simp only [T,mem_insert,mem_singleton] at hi
   rcases hi with rfl|rfl|rfl <;> exact hUw _
 have hca:tag c=50:=(hg 3).trans (by decide)
 have hNo (x:Fin 6)(hx:tag x=0∨tag x=50)(z:Fin n)(hz:z∈T):¬Q.Adj (v x) z:=by
   intro had
   simp only [T,mem_insert,mem_singleton] at hz
   rcases hz with rfl|rfl|rfl
   all_goals 
     first
     | have H:=(hbit x 0).trans (decide_eq_true had);rcases hx with h|h <;> rw [h] at H <;> contradiction
     | have H:=(hbit x 2).trans (decide_eq_true had);rcases hx with h|h <;> rw [h] at H <;> contradiction
     | have H:=(hbit x 3).trans (decide_eq_true had);rcases hx with h|h <;> rw [h] at H <;> contradiction
 have H1:=hNo a (Or.inl (hzero a haX))
 have H2:=hNo b (Or.inl (hzero b hbX))
 have H3:=hNo c (Or.inr hca)
 by_cases hab':Q.Adj (v a) (v b)
 · by_cases hac':Q.Adj (v a) (v c)
   · have hbc':¬Q.Adj (v b) (v c):=Q.isIndepSet_neighborSet_of_triangleFree hm.1 _ hab' hac' (v.injective.ne hbc)
     exact cpWeightedTripleTwo Q w ha T hT hTI hTw _ _ (hVw _) (hVw _) (v.injective.ne hbc) hbc' H2 H3
   · exact cpWeightedTripleTwo Q w ha T hT hTI hTw _ _ (hVw _) (hVw _) (v.injective.ne hac) hac' H1 H3
 · exact cpWeightedTripleTwo Q w ha T hT hTI hTw _ _ (hVw _) (hVw _) (v.injective.ne hab) hab' H1 H2

def pathAllowed : List Nat:=[0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,32,34,40,42,48]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathAllowedComplete : ∀ a:Fin 64,
 (∀ i j:Fin 6,tcMask 5792 i j=true→¬(a.val.testBit i.val=true ∧ a.val.testBit j.val=true))→a.val∈pathAllowed:=by decide

def pathUpper (a b:Nat)(i j:Fin 14):Bool:=
 let x:=min i.val j.val
 let y:=max i.val j.val
 if hx:x<12 then
   if hy:y<12 then tcMask 5792 (⟨x/2,by omega⟩:Fin 6) ⟨y/2,by omega⟩
   else (if y=12 then a else b).testBit (x/2)
 else decide (x<y) && (a &&& b)==0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathTagShape1 : ∀ a:Fin 64,a.val∈pathAllowed→a.val.testBit 0=true→a.val.testBit 4=true→a.val=17∨a.val=21:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathTagShape2 : ∀ a:Fin 64,a.val∈pathAllowed→a.val.testBit 4=true→a.val.testBit 5=true→a.val=48:=by decide

def pathMap : Fin 10→Fin 14:=![4,0,12,5,6,7,13,1,2,3]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathMapInj : Function.Injective pathMap:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathMap17 : ∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→pathUpper 17 48 (pathMap i) (pathMap j)=false:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathMap21 : ∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→pathUpper 21 48 (pathMap i) (pathMap j)=false:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathTagAllowed {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)(u:Fin 6↪Fin n)
 (hD:∀ i j:Fin 6,tcMask 5792 i j=true↔Q.Adj (u i) (u j))(x:Fin n):
 d12tag Q u x∈pathAllowed:=by
 let a:Fin 64:=⟨d12tag Q u x,d12tag_lt Q u x⟩
 apply pathAllowedComplete a
 intro i j h hij
 change (d12tag Q u x).testBit i.val=true ∧ (d12tag Q u x).testBit j.val=true at hij
 rw [d12tag_bit,d12tag_bit] at hij
 have had:Q.Adj (u i) (u j):=(hD i j).mp h
 exact Q.isIndepSet_neighborSet_of_triangleFree ht x (of_decide_eq_true hij.1) (of_decide_eq_true hij.2) had.ne had

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathUpperSym (a b:Nat)(i j:Fin 14):pathUpper a b i j=pathUpper a b j i:=by
 simp only [pathUpper,min_comm,max_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathUpperSound {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)
 (u v:Fin 6↪Fin n)(hD:∀ i j:Fin 6,tcMask 5792 i j=true↔Q.Adj (u i) (u j))
 (a b:Fin 6)(i j:Fin 14)(had:Q.Adj (d12b u v (cpInc a b i)) (d12b u v (cpInc a b j))):
 pathUpper (d12tag Q u (v a)) (d12tag Q u (v b)) i j=true:=by
 classical
 have H (i j:Fin 14)(hle:i.val≤j.val)
     (had:Q.Adj (d12b u v (cpInc a b i)) (d12b u v (cpInc a b j))):
     pathUpper (d12tag Q u (v a)) (d12tag Q u (v b)) i j=true:=by
   by_cases hi:i.val<12 <;> by_cases hj:j.val<12
   · unfold pathUpper
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_pos hj]
     apply (hD _ _).mpr
     simpa [cpInc,d12b,hi,hj] using had
   · unfold pathUpper
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_neg hj]
     by_cases h:j.val=12
     · have H0:=d12tag_bit Q u (v a) ⟨i.val/2,by omega⟩
       have ha:Q.Adj (v a) (u ⟨i.val/2,by omega⟩):=by
         simpa [cpInc,d12b,hi,hj,h] using had.symm
       rw [if_pos h]
       exact H0.trans (decide_eq_true ha)
     · have H0:=d12tag_bit Q u (v b) ⟨i.val/2,by omega⟩
       have ha:Q.Adj (v b) (u ⟨i.val/2,by omega⟩):=by
         simpa [cpInc,d12b,hi,hj,h] using had.symm
       rw [if_neg h]
       exact H0.trans (decide_eq_true ha)
   · omega
   · have hne:i≠j:=fun h=>by subst j;exact Q.irrefl had
     have hi':i.val=12:=by have h0:=i.isLt;have h1:=j.isLt;have h2:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hj':j.val=13:=by have h0:=j.isLt;have h2:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hb:Q.Adj (v a) (v b):=by simpa [cpInc,d12b,hi,hj,hi',hj'] using had
     unfold pathUpper
     simp [min_eq_left hle,max_eq_right hle,hi,hi',hj',cpIntersectNoEdge Q ht u _ _ hb]
 rcases le_total i.val j.val with h|h
 · exact H i j h had
 · rw [pathUpperSym]
   exact H j i h had.symm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem doubleMustSingleton {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)(hw:∀ i,1≤w i∧w i≤2)
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter fun i=>w i=2)(hV:univ.image v=univ.filter fun i=>w i=1)
 (m:Nat)(hD:∀ i j:Fin 6,tcMask m i j=true↔Q.Adj (u i) (u j))
 (i j:Fin 6)(hne:i≠j)(hn:tcMask m i j=false)
 (hcommon:∀ z:Fin 6,¬(tcMask m i z=true ∧ tcMask m j z=true)):
 ∃ k:Fin 6,(d12tag Q u (v k)).testBit i.val=true ∧ (d12tag Q u (v k)).testBit j.val=true:=by
 classical
 obtain ⟨z,h1,h2⟩:=d12nonedge_common Q hm (u.injective.ne hne)
    (fun had=>Bool.noConfusion ((hD _ _).mpr had |>.symm.trans hn))
 rcases show w z=1∨w z=2 by have H:=hw z;omega with hz|hz
 · have H:z∈univ.image v:=hV.symm ▸ mem_filter.mpr ⟨mem_univ _,hz⟩
   obtain ⟨k,_,rfl⟩:=mem_image.mp H
   exact ⟨k,(d12tag_bit Q u _ _).trans (decide_eq_true h1.symm),(d12tag_bit Q u _ _).trans (decide_eq_true h2.symm)⟩
 · have H:z∈univ.image u:=hU.symm ▸ mem_filter.mpr ⟨mem_univ _,hz⟩
   obtain ⟨k,_,rfl⟩:=mem_image.mp H
   exact (hcommon k ⟨(hD _ _).mpr h1,(hD _ _).mpr h2⟩).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathCoreEmbedding {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(f:Fin 18→Fin n)
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 (hw:∀ i,1≤w i∧w i≤2)
 (hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=w i)
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter fun i=>w i=2)
 (hV:univ.image v=univ.filter fun i=>w i=1)
 (hD:∀ i j:Fin 6,tcMask 5792 i j=true↔Q.Adj (u i) (u j)):
 ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j):=by
 obtain ⟨a,ha0,ha4⟩:=doubleMustSingleton Q w hm hw u v hU hV 5792 hD 0 4 (by decide) (by decide) (by decide)
 obtain ⟨b,hb4,hb5⟩:=doubleMustSingleton Q w hm hw u v hU hV 5792 hD 4 5 (by decide) (by decide) (by decide)
 have ha: d12tag Q u (v a)=17∨d12tag Q u (v a)=21:=
   pathTagShape1 ⟨_,d12tag_lt Q u (v a)⟩ (pathTagAllowed Q hm.1 u hD (v a)) ha0 ha4
 have hb:d12tag Q u (v b)=48:=
   pathTagShape2 ⟨_,d12tag_lt Q u (v b)⟩ (pathTagAllowed Q hm.1 u hD (v b)) hb4 hb5
 have hne:a≠b:=fun he=>by rw [he,hb] at ha;omega
 let e:Fin 10↪Fin 14:=⟨pathMap,pathMapInj⟩
 apply firstD12lift Q f w hw hf u v hU hV (e.trans ⟨cpInc a b,cpInc_inj a b hne⟩)
 intro i j hij hbit had
 have H:=pathUpperSound Q hm.1 u v hD a b (e i) (e j) had
 change pathUpper (d12tag Q u (v a)) (d12tag Q u (v b)) (pathMap i) (pathMap j)=true at H
 rw [hb] at H
 rcases ha with h|h
 · rw [h,pathMap17 i j hij hbit] at H; contradiction
 · rw [h,pathMap21 i j hij hbit] at H; contradiction

def p3Allowed : List Nat:=[0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,24,25,32,34,36,38,40,42]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3AllowedComplete : ∀ a:Fin 64,
 (∀ i j:Fin 6,tcMask 17568 i j=true→¬(a.val.testBit i.val=true ∧ a.val.testBit j.val=true))→a.val∈p3Allowed:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3Shape1 : ∀ a:Fin 64,a.val∈p3Allowed→a.val.testBit 0=true→a.val.testBit 1=true→a.val∈([3,7,11]:List Nat):=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3Shape2 : ∀ a:Fin 64,a.val∈p3Allowed→a.val.testBit 2=true→a.val.testBit 4=true→a.val∈([20,21]:List Nat):=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3Shape3 : ∀ a:Fin 64,a.val∈p3Allowed→a.val.testBit 3=true→a.val.testBit 4=true→a.val∈([24,25]:List Nat):=by decide

def p3Upper (tags:Fin 3→Nat)(i j:Fin 15):Bool:=
 let x:=min i.val j.val
 let y:=max i.val j.val
 if hx:x<12 then
   if hy:y<12 then tcMask 17568 (⟨x/2,by omega⟩:Fin 6) ⟨y/2,by omega⟩
   else (tags ⟨y-12,by omega⟩).testBit (x/2)
 else decide (x<y) && (tags ⟨x-12,by omega⟩ &&& tags ⟨y-12,by omega⟩)==0

def p3Map (a b c:Nat):Fin 10→Fin 15:=
 if b=20 then
   if c=24 then ![4,0,10,5,13,6,14,1,2,3] else ![0,6,14,1,10,11,13,7,2,3]
 else if c=24 then ![0,4,13,1,10,11,14,5,2,3]
 else if a=11 then ![6,2,12,7,14,4,13,3,10,11] else ![4,2,12,5,13,6,14,3,10,11]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3MapCheck : ∀ a∈([3,7,11]:List Nat),∀ b∈([20,21]:List Nat),∀ c∈([24,25]:List Nat),
 Function.Injective (p3Map a b c) ∧ ∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
 p3Upper ![a,b,c] (p3Map a b c i) (p3Map a b c j)=false:=by decide

def p3Inc (s:Fin 3↪Fin 6)(i:Fin 15):Fin 18:=
 if h:i.val<12 then ⟨i.val,by omega⟩ else ⟨12+(s ⟨i.val-12,by omega⟩).val,by have H:=(s ⟨i.val-12,by omega⟩).isLt;omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3IncInj (s:Fin 3↪Fin 6):Function.Injective (p3Inc s):=by
 intro i j h
 have H:=congrArg Fin.val h
 by_cases hi:i.val<12 <;> by_cases hj:j.val<12 <;> simp [p3Inc,hi,hj] at H
 · exact Fin.ext H
 · have h0:=(s ⟨j.val-12,by omega⟩).isLt;omega
 · have h0:=(s ⟨i.val-12,by omega⟩).isLt;omega
 · have H':s ⟨i.val-12,by omega⟩=s ⟨j.val-12,by omega⟩:=Fin.ext H
   have h0:=congrArg Fin.val (s.injective H')
   apply Fin.ext
   change i.val-12=j.val-12 at h0
   omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3TagAllowed {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)(u:Fin 6↪Fin n)
 (hD:∀ i j:Fin 6,tcMask 17568 i j=true↔Q.Adj (u i) (u j))(x:Fin n):
 d12tag Q u x∈p3Allowed:=by
 let a:Fin 64:=⟨d12tag Q u x,d12tag_lt Q u x⟩
 apply p3AllowedComplete a
 intro i j h hij
 change (d12tag Q u x).testBit i.val=true ∧ (d12tag Q u x).testBit j.val=true at hij
 rw [d12tag_bit,d12tag_bit] at hij
 have had:Q.Adj (u i) (u j):=(hD i j).mp h
 exact Q.isIndepSet_neighborSet_of_triangleFree ht x (of_decide_eq_true hij.1) (of_decide_eq_true hij.2) had.ne had

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3UpperSym (tags:Fin 3→Nat)(i j:Fin 15):p3Upper tags i j=p3Upper tags j i:=by simp only [p3Upper,min_comm,max_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem p3UpperSound {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)
 (u v:Fin 6↪Fin n)(hD:∀ i j:Fin 6,tcMask 17568 i j=true↔Q.Adj (u i) (u j))
 (s:Fin 3↪Fin 6)(i j:Fin 15)(had:Q.Adj (d12b u v (p3Inc s i)) (d12b u v (p3Inc s j))):
 p3Upper (fun k=>d12tag Q u (v (s k))) i j=true:=by
 classical
 have H (i j:Fin 15)(hle:i.val≤j.val)
     (had:Q.Adj (d12b u v (p3Inc s i)) (d12b u v (p3Inc s j))):
     p3Upper (fun k=>d12tag Q u (v (s k))) i j=true:=by
   by_cases hi:i.val<12 <;> by_cases hj:j.val<12
   · unfold p3Upper
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_pos hj]
     apply (hD _ _).mpr
     simpa [p3Inc,d12b,hi,hj] using had
   · unfold p3Upper
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_neg hj]
     have ha:Q.Adj (v (s ⟨j.val-12,by omega⟩)) (u ⟨i.val/2,by omega⟩):=by
       simpa [p3Inc,d12b,hi,hj] using had.symm
     exact (d12tag_bit Q u _ _).trans (decide_eq_true ha)
   · omega
   · have hne:i≠j:=fun h=>by subst j;exact Q.irrefl had
     have hlt:i.val<j.val:=by have H:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hb:Q.Adj (v (s ⟨i.val-12,by omega⟩)) (v (s ⟨j.val-12,by omega⟩)):=by
       simpa [p3Inc,d12b,hi,hj] using had
     unfold p3Upper
     simp [min_eq_left hle,max_eq_right hle,hi,hlt,cpIntersectNoEdge Q ht u _ _ hb]
 rcases le_total i.val j.val with h|h
 · exact H i j h had
 · rw [p3UpperSym]
   exact H j i h had.symm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem pathPairCoreEmbedding {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(f:Fin 18→Fin n)
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 (hw:∀ i,1≤w i∧w i≤2)
 (hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=w i)
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter fun i=>w i=2)
 (hV:univ.image v=univ.filter fun i=>w i=1)
 (hD:∀ i j:Fin 6,tcMask 17568 i j=true↔Q.Adj (u i) (u j)):
 ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j):=by
 obtain ⟨a,ha0,ha1⟩:=doubleMustSingleton Q w hm hw u v hU hV 17568 hD 0 1 (by decide) (by decide) (by decide)
 obtain ⟨b,hb2,hb4⟩:=doubleMustSingleton Q w hm hw u v hU hV 17568 hD 2 4 (by decide) (by decide) (by decide)
 obtain ⟨c,hc3,hc4⟩:=doubleMustSingleton Q w hm hw u v hU hV 17568 hD 3 4 (by decide) (by decide) (by decide)
 have ha:=p3Shape1 ⟨_,d12tag_lt Q u (v a)⟩ (p3TagAllowed Q hm.1 u hD (v a)) ha0 ha1
 have hb:=p3Shape2 ⟨_,d12tag_lt Q u (v b)⟩ (p3TagAllowed Q hm.1 u hD (v b)) hb2 hb4
 have hc:=p3Shape3 ⟨_,d12tag_lt Q u (v c)⟩ (p3TagAllowed Q hm.1 u hD (v c)) hc3 hc4
 let ta:=d12tag Q u (v a)
 let tb:=d12tag Q u (v b)
 let tc:=d12tag Q u (v c)
 change ta∈[3,7,11] at ha
 change tb∈[20,21] at hb
 change tc∈[24,25] at hc
 have hab:a≠b:=fun h=>by subst b;change ta∈[20,21] at hb;simp at ha hb;omega
 have hac:a≠c:=fun h=>by subst c;change ta∈[24,25] at hc;simp at ha hc;omega
 have hbc:b≠c:=fun h=>by subst c;change tb∈[24,25] at hc;simp at hb hc;omega
 let s:Fin 3↪Fin 6:=⟨![a,b,c],by intro i j h;fin_cases i <;> fin_cases j <;> simp_all⟩
 have htag:(fun k=>d12tag Q u (v (s k)))=(![ta,tb,tc]:Fin 3→Nat):=by funext i;fin_cases i <;> rfl
 obtain ⟨he,hmap⟩:=p3MapCheck ta ha tb hb tc hc
 let e:Fin 10↪Fin 15:=⟨p3Map ta tb tc,he⟩
 apply firstD12lift Q f w hw hf u v hU hV (e.trans ⟨p3Inc s,p3IncInj s⟩)
 intro i j hij hbit had
 have H:=p3UpperSound Q hm.1 u v hD s (e i) (e j) had
 rw [htag] at H
 exact Bool.noConfusion (H.symm.trans (hmap i j hij hbit))

def m3Allowed:List Nat:=[0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,24,25,32,34,36,38,40,42,48,52,56]

def m3Low:List Nat:=[0,1,2,4,8,16,32]

def m3Pair:List Nat:=[3,5,6,9,10,17,20,24,34,36,40,48]

def m3Triple:List Nat:=[7,11,21,25,38,42,52,56]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3AllowedComplete : ∀ a:Fin 64,
 (∀ i j:Fin 6,tcMask 1184 i j=true→¬(a.val.testBit i.val=true ∧ a.val.testBit j.val=true))→a.val∈m3Allowed:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3Partition : ∀ a∈m3Allowed,a∈m3Low∨a∈m3Pair∨a∈m3Triple:=by decide

def m3Upper2 (a b:Nat)(i j:Fin 14):Bool:=
 let x:=min i.val j.val
 let y:=max i.val j.val
 if hx:x<12 then
   if hy:y<12 then tcMask 1184 (⟨x/2,by omega⟩:Fin 6) ⟨y/2,by omega⟩
   else (if y=12 then a else b).testBit (x/2)
 else decide (x<y) && (a &&& b)==0

def m3Upper3 (tags:Fin 3→Nat)(i j:Fin 15):Bool:=
 let x:=min i.val j.val
 let y:=max i.val j.val
 if hx:x<12 then
   if hy:y<12 then tcMask 1184 (⟨x/2,by omega⟩:Fin 6) ⟨y/2,by omega⟩
   else (tags ⟨y-12,by omega⟩).testBit (x/2)
 else decide (x<y) && (tags ⟨x-12,by omega⟩ &&& tags ⟨y-12,by omega⟩)==0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3TagAllowed {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)(u:Fin 6↪Fin n)
 (hD:∀ i j:Fin 6,tcMask 1184 i j=true↔Q.Adj (u i) (u j))(x:Fin n):
 d12tag Q u x∈m3Allowed:=by
 let a:Fin 64:=⟨d12tag Q u x,d12tag_lt Q u x⟩
 apply m3AllowedComplete a
 intro i j h hij
 change (d12tag Q u x).testBit i.val=true ∧ (d12tag Q u x).testBit j.val=true at hij
 rw [d12tag_bit,d12tag_bit] at hij
 have had:Q.Adj (u i) (u j):=(hD i j).mp h
 exact Q.isIndepSet_neighborSet_of_triangleFree ht x (of_decide_eq_true hij.1) (of_decide_eq_true hij.2) had.ne had

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3Upper2Sym (a b:Nat)(i j:Fin 14):m3Upper2 a b i j=m3Upper2 a b j i:=by
 simp only [m3Upper2,min_comm,max_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3Upper2Sound {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)
 (u v:Fin 6↪Fin n)(hD:∀ i j:Fin 6,tcMask 1184 i j=true↔Q.Adj (u i) (u j))
 (a b:Fin 6)(i j:Fin 14)(had:Q.Adj (d12b u v (cpInc a b i)) (d12b u v (cpInc a b j))):
 m3Upper2 (d12tag Q u (v a)) (d12tag Q u (v b)) i j=true:=by
 classical
 have H (i j:Fin 14)(hle:i.val≤j.val)
     (had:Q.Adj (d12b u v (cpInc a b i)) (d12b u v (cpInc a b j))):
     m3Upper2 (d12tag Q u (v a)) (d12tag Q u (v b)) i j=true:=by
   by_cases hi:i.val<12 <;> by_cases hj:j.val<12
   · unfold m3Upper2
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_pos hj]
     apply (hD _ _).mpr
     simpa [cpInc,d12b,hi,hj] using had
   · unfold m3Upper2
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_neg hj]
     by_cases h:j.val=12
     · have H0:=d12tag_bit Q u (v a) ⟨i.val/2,by omega⟩
       have ha:Q.Adj (v a) (u ⟨i.val/2,by omega⟩):=by
         simpa [cpInc,d12b,hi,hj,h] using had.symm
       rw [if_pos h]
       exact H0.trans (decide_eq_true ha)
     · have H0:=d12tag_bit Q u (v b) ⟨i.val/2,by omega⟩
       have ha:Q.Adj (v b) (u ⟨i.val/2,by omega⟩):=by
         simpa [cpInc,d12b,hi,hj,h] using had.symm
       rw [if_neg h]
       exact H0.trans (decide_eq_true ha)
   · omega
   · have hne:i≠j:=fun h=>by subst j;exact Q.irrefl had
     have hi':i.val=12:=by have h0:=i.isLt;have h1:=j.isLt;have h2:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hj':j.val=13:=by have h0:=j.isLt;have h2:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hb:Q.Adj (v a) (v b):=by simpa [cpInc,d12b,hi,hj,hi',hj'] using had
     unfold m3Upper2
     simp [min_eq_left hle,max_eq_right hle,hi,hi',hj',cpIntersectNoEdge Q ht u _ _ hb]
 rcases le_total i.val j.val with h|h
 · exact H i j h had
 · rw [m3Upper2Sym]
   exact H j i h had.symm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3Upper3Sym (tags:Fin 3→Nat)(i j:Fin 15):m3Upper3 tags i j=m3Upper3 tags j i:=by simp only [m3Upper3,min_comm,max_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3Upper3Sound {n:Nat}(Q:SimpleGraph (Fin n))(ht:Q.CliqueFree 3)
 (u v:Fin 6↪Fin n)(hD:∀ i j:Fin 6,tcMask 1184 i j=true↔Q.Adj (u i) (u j))
 (s:Fin 3↪Fin 6)(i j:Fin 15)(had:Q.Adj (d12b u v (p3Inc s i)) (d12b u v (p3Inc s j))):
 m3Upper3 (fun k=>d12tag Q u (v (s k))) i j=true:=by
 classical
 have H (i j:Fin 15)(hle:i.val≤j.val)
     (had:Q.Adj (d12b u v (p3Inc s i)) (d12b u v (p3Inc s j))):
     m3Upper3 (fun k=>d12tag Q u (v (s k))) i j=true:=by
   by_cases hi:i.val<12 <;> by_cases hj:j.val<12
   · unfold m3Upper3
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_pos hj]
     apply (hD _ _).mpr
     simpa [p3Inc,d12b,hi,hj] using had
   · unfold m3Upper3
     simp only [min_eq_left hle,max_eq_right hle,dif_pos hi,dif_neg hj]
     have ha:Q.Adj (v (s ⟨j.val-12,by omega⟩)) (u ⟨i.val/2,by omega⟩):=by
       simpa [p3Inc,d12b,hi,hj] using had.symm
     exact (d12tag_bit Q u _ _).trans (decide_eq_true ha)
   · omega
   · have hne:i≠j:=fun h=>by subst j;exact Q.irrefl had
     have hlt:i.val<j.val:=by have H:i.val≠j.val:=fun h=>hne (Fin.ext h);omega
     have hb:Q.Adj (v (s ⟨i.val-12,by omega⟩)) (v (s ⟨j.val-12,by omega⟩)):=by
       simpa [p3Inc,d12b,hi,hj] using had
     unfold m3Upper3
     simp [min_eq_left hle,max_eq_right hle,hi,hlt,cpIntersectNoEdge Q ht u _ _ hb]
 rcases le_total i.val j.val with h|h
 · exact H i j h had
 · rw [m3Upper3Sym]
   exact H j i h had.symm

def m3Witness : List (Nat×Fin 6×Fin 6):=[(3,0,2),(5,0,1),(6,0,1),(9,0,1),(10,0,1),(17,0,1),(20,0,2),(24,0,3),(34,0,1),(36,0,2),(40,0,3),(48,0,4)]

def m3W (a:Nat):Fin 6×Fin 6:=((m3Witness.find? fun r=>r.1==a).getD (0,0,0)).2

def m3LowTable : List (Nat×Nat):=[(0,21071652312),(1,242440010712),(2,197955512388),(4,153682987698),(8,109409316018),(16,65134497348),(32,21071652312)]

def m3PairTable : List (Nat×Nat×Nat):=[(3,5,154498477392),(3,7,154498477392),(3,21,243072492800),(5,3,154497977984),(5,7,154498477392),(5,11,242862812754),(6,3,154819596736),(6,7,154819596736),(6,11,198590288064),(9,3,110224306304),(9,7,242651985718),(9,11,110224805712),(10,3,110545925056),(10,7,198379461028),(10,11,110545925056),(17,3,242440011692),(17,7,242440011692),(17,11,242438864702),(20,5,66256118656),(20,7,153894962312),(20,21,66256118656),(24,9,66239983936),(24,11,109621290632),(24,25,66239983936),(34,3,197955512976),(34,7,197955512976),(34,11,197954365986),(36,5,153682988286),(36,7,153682988286),(36,21,153679547316),(40,9,109409316606),(40,11,109409316606),(40,25,109405875636),(48,17,65134497936),(48,21,65134497936),(48,25,65133350946)]

def m3TripTable : List (Nat×Nat×Nat×Nat):=[(7,11,21,449868039392),(7,11,25,449526371012),(7,21,25,449183140234),(7,38,42,366828921454),(11,21,25,449170288236),(11,38,42,366816069456)]

def m3LowMap (a:Nat)(i:Fin 10):Fin 14:=cpMap ((m3LowTable.find? fun r=>r.1==a).getD (0,0)).2 i

def m3PairMap (a b:Nat)(i:Fin 10):Fin 14:=cpMap ((m3PairTable.find? fun r=>r.1==a && r.2.1==b).getD (0,0,0)).2.2 i

def m3TripMap (a b c:Nat)(i:Fin 10):Fin 15:=Fin.ofNat 15 (((m3TripTable.find? fun r=>r.1==a && r.2.1==b && r.2.2.1==c).getD (0,0,0,0)).2.2.2/15^i.val)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3WitnessNo : ∀ a∈m3Pair,(m3W a).1≠(m3W a).2 ∧
 tcMask 1184 (m3W a).1 (m3W a).2=false ∧ ∀ k:Fin 6,¬(tcMask 1184 (m3W a).1 k=true ∧ tcMask 1184 (m3W a).2 k=true):=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3LowCheck : ∀ a∈m3Low,∀ b∈m3Allowed,Function.Injective (m3LowMap a) ∧
 ∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
 m3Upper2 a b (m3LowMap a i) (m3LowMap a j)=false:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3PairCheck : ∀ a∈m3Pair,∀ b∈m3Allowed,b.testBit (m3W a).1.val=true→b.testBit (m3W a).2.val=true→
 a≠b ∧ Function.Injective (m3PairMap a b) ∧
 ∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
 m3Upper2 a b (m3PairMap a b i) (m3PairMap a b j)=false:=by decide

def m3TripPatterns:List (Nat×Nat×Nat):=[(7,11,21),(7,11,25),(7,21,25),(7,38,42),(11,21,25),(11,38,42)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3TripCheck : ∀ t∈m3TripPatterns,Function.Injective (m3TripMap t.1 t.2.1 t.2.2) ∧
 ∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
 m3Upper3 ![t.1,t.2.1,t.2.2] (m3TripMap t.1 t.2.1 t.2.2 i) (m3TripMap t.1 t.2.1 t.2.2 j)=false:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3TripleComplement : ∀ a∈m3Triple,
 ((univ:Finset (Fin 6)).filter (fun i=>a.testBit i.val=false)).card=3 ∧
 (∀ i j:Fin 6,a.testBit i.val=false→a.testBit j.val=false→tcMask 1184 i j=false) ∧
 ∃ i:Fin 6,a.testBit i.val=true:=by decide

def m3TagIndex : Fin 8→Nat:=![7,11,21,25,38,42,52,56]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3TagIndexInj : Function.Injective m3TagIndex:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3TagIndexCover : ∀ a∈m3Triple,∃ i:Fin 8,m3TagIndex i=a:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3FindTrip : ∀ S:Finset (Fin 8),S.card=6→(0∈S∨1∈S)→
 ∃ i∈S,∃ j∈S,∃ k∈S,(m3TagIndex i,m3TagIndex j,m3TagIndex k)∈m3TripPatterns:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3TripDistinct : ∀ t∈m3TripPatterns,t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3Mandatory01 : ∀ a∈m3Triple,a.testBit 0=true→a.testBit 1=true→a=7∨a=11:=by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem m3CoreImpossible {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(f:Fin 18→Fin n)
 (hm:Maximal (fun D:SimpleGraph (Fin n)=>D.CliqueFree 3) Q)
 (hw:∀ i,1≤w i∧w i≤2)
 (hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=w i)
 (ha:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤7)
 (hn:¬∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j))
 (u v:Fin 6↪Fin n)(hU:univ.image u=univ.filter fun i=>w i=2)
 (hV:univ.image v=univ.filter fun i=>w i=1)
 (hD:∀ i j:Fin 6,tcMask 1184 i j=true↔Q.Adj (u i) (u j)):False:=by
 classical
 have hUw (i:Fin 6):w (u i)=2:=by
   have H:u i∈univ.filter (fun i=>w i=2):=hU ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
   exact (mem_filter.mp H).2
 have hVw (i:Fin 6):w (v i)=1:=by
   have H:v i∈univ.filter (fun i=>w i=1):=hV ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
   exact (mem_filter.mp H).2
 let tag (i:Fin 6):Nat:=d12tag Q u (v i)
 have hTag (i:Fin 6):tag i∈m3Allowed:=m3TagAllowed Q hm.1 u hD (v i)
 have hbit (i j:Fin 6):(tag i).testBit j.val=decide (Q.Adj (v i) (u j)):=d12tag_bit Q u (v i) j
 have hmap2 (a b:Fin 6)(hne:a≠b)(g:Fin 10→Fin 14)(hgi:Function.Injective g)
   (hg:∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→m3Upper2 (tag a) (tag b) (g i) (g j)=false):False:=by
   apply hn
   let e:Fin 10↪Fin 14:=⟨g,hgi⟩
   apply firstD12lift Q f w hw hf u v hU hV (e.trans ⟨cpInc a b,cpInc_inj a b hne⟩)
   intro i j hij hb had
   have H:=m3Upper2Sound Q hm.1 u v hD a b (e i) (e j) had
   exact Bool.noConfusion (H.symm.trans (hg i j hij hb))
 have hTriple (i:Fin 6):tag i∈m3Triple:=by
   rcases m3Partition (tag i) (hTag i) with hl|hp|ht
   · obtain ⟨j,hj⟩:=exists_ne i
     obtain ⟨hgi,hg⟩:=m3LowCheck (tag i) hl (tag j) (hTag j)
     exact (hmap2 i j hj.symm _ hgi hg).elim
   · obtain ⟨hne,hn,hnc⟩:=m3WitnessNo (tag i) hp
     obtain ⟨j,h1,h2⟩:=doubleMustSingleton Q w hm hw u v hU hV 1184 hD (m3W (tag i)).1 (m3W (tag i)).2 hne hn hnc
     obtain ⟨hne',hgi,hg⟩:=m3PairCheck (tag i) hp (tag j) (hTag j) h1 h2
     exact (hmap2 i j (fun h=>hne' (congrArg tag h)) _ hgi hg).elim
   · exact ht
 have hInj:Function.Injective tag:=by
   intro a b he
   by_contra hne
   obtain ⟨hcard,hind,k,hk⟩:=m3TripleComplement (tag a) (hTriple a)
   let I:Finset (Fin 6):=univ.filter fun i=>(tag a).testBit i.val=false
   let T:Finset (Fin n):=I.map u
   have hT:T.card=3:=by simpa [T,I] using hcard
   have hwT (x:Fin n)(hx:x∈T):w x=2:=by
     obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
     exact hUw i
   have hTI:Q.IsIndepSet (T:Set (Fin n)):=by
     intro x hx y hy hne had
     obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
     obtain ⟨j,hj,rfl⟩:=mem_map.mp hy
     exact Bool.noConfusion ((hind i j (mem_filter.mp hi).2 (mem_filter.mp hj).2).symm.trans ((hD i j).mpr had))
   have hNo (x:Fin 6)(hx:tag x=tag a)(z:Fin n)(hz:z∈T):¬Q.Adj (v x) z:=by
     obtain ⟨i,hi,rfl⟩:=mem_map.mp hz
     intro had
     have H:=(hbit x i).trans (decide_eq_true had)
     rw [hx,(mem_filter.mp hi).2] at H
     contradiction
   have h1:Q.Adj (v a) (u k):=of_decide_eq_true ((hbit a k).symm.trans hk)
   have h2:Q.Adj (v b) (u k):=of_decide_eq_true ((hbit b k).symm.trans (he ▸ hk))
   have hnab:¬Q.Adj (v a) (v b):=Q.isIndepSet_neighborSet_of_triangleFree hm.1 _ h1.symm h2.symm (v.injective.ne hne)
   exact cpWeightedTripleTwo Q w ha T hT hTI hwT _ _ (hVw _) (hVw _) (v.injective.ne hne) hnab (hNo a rfl) (hNo b he.symm)
 let G:Finset Nat:=univ.image tag
 have hGc:G.card=6:=by simp [G,card_image_of_injective _ hInj]
 let S:Finset (Fin 8):=univ.filter fun i=>m3TagIndex i∈G
 have hSG:S.image m3TagIndex=G:=by
   ext a
   simp only [S,mem_image,mem_filter,mem_univ,true_and]
   constructor
   · rintro ⟨i,hi,rfl⟩;exact hi
   · intro ha'
     obtain ⟨j,_,rfl⟩:=mem_image.mp ha'
     obtain ⟨i,hi⟩:=m3TagIndexCover (tag j) (hTriple j)
     exact ⟨i,by rw [hi];exact mem_image.mpr ⟨j,mem_univ _,rfl⟩,hi⟩
 have hSc:S.card=6:=by rw [←card_image_of_injective _ m3TagIndexInj,hSG,hGc]
 obtain ⟨j,hj0,hj1⟩:=doubleMustSingleton Q w hm hw u v hU hV 1184 hD 0 1 (by decide) (by decide) (by decide)
 have h7or11:tag j=7∨tag j=11:=m3Mandatory01 _ (hTriple j) hj0 hj1
 have hS0:0∈S∨1∈S:=by
   rcases h7or11 with h|h
   · left;apply mem_filter.mpr;refine ⟨mem_univ _,mem_image.mpr ⟨j,mem_univ _,?_⟩⟩
     exact h
   · right;apply mem_filter.mpr;refine ⟨mem_univ _,mem_image.mpr ⟨j,mem_univ _,?_⟩⟩
     exact h
 obtain ⟨i,hi,j,hj,k,hk,hp⟩:=m3FindTrip S hSc hS0
 obtain ⟨a,_,hA⟩:=mem_image.mp (mem_filter.mp hi).2
 obtain ⟨b,_,hB⟩:=mem_image.mp (mem_filter.mp hj).2
 obtain ⟨c,_,hC⟩:=mem_image.mp (mem_filter.mp hk).2
 obtain ⟨hab,hac,hbc⟩:=m3TripDistinct _ hp
 have hab':a≠b:=fun he=>hab (hA.symm.trans ((congrArg tag he).trans hB))
 have hac':a≠c:=fun he=>hac (hA.symm.trans ((congrArg tag he).trans hC))
 have hbc':b≠c:=fun he=>hbc (hB.symm.trans ((congrArg tag he).trans hC))
 let s:Fin 3↪Fin 6:=⟨![a,b,c],by intro i j h;fin_cases i <;> fin_cases j <;> simp_all⟩
 have htag:(fun k=>d12tag Q u (v (s k)))=(![m3TagIndex i,m3TagIndex j,m3TagIndex k]:Fin 3→Nat):=by
   funext z;fin_cases z <;> first | exact hA | exact hB | exact hC
 obtain ⟨hgi,hg⟩:=m3TripCheck _ hp
 let e:Fin 10↪Fin 15:=⟨m3TripMap (m3TagIndex i) (m3TagIndex j) (m3TagIndex k),hgi⟩
 apply hn
 apply firstD12lift Q f w hw hf u v hU hV (e.trans ⟨p3Inc s,p3IncInj s⟩)
 intro p q hpq hbit had
 have H:=m3Upper3Sound Q hm.1 u v hD s (e p) (e q) had
 rw [htag] at H
 exact Bool.noConfusion (H.symm.trans (hg p q hpq hbit))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem doubleTripleMissCap {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(ht:Q.CliqueFree 3)
 (ha:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤7)
 (T C:Finset (Fin n))(hT:T.card=3)(hi:Q.IsIndepSet (T:Set (Fin n)))
 (hw:∀ i∈T,w i=2)(hCw:∀ i∈C,w i=1):
 (C.filter fun x=>∀ z∈T,¬Q.Adj x z).card≤2:=by
 classical
 let A:=C.filter fun x=>∀ z∈T,¬Q.Adj x z
 by_contra! h
 change 2<A.card at h
 obtain ⟨B,hBA,hB⟩:=exists_subset_card_eq (show 3≤A.card by omega)
 have hcl:Q.IsNClique 3 B:=by
   refine ⟨?_,hB⟩
   intro x hx y hy hne
   have hAx:=mem_filter.mp (hBA hx)
   have hAy:=mem_filter.mp (hBA hy)
   by_contra hn
   exact cpWeightedTripleTwo Q w ha T hT hi hw x y (hCw x hAx.1) (hCw y hAy.1) hne hn hAx.2 hAy.2
 exact ht B hcl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem doubleK33Impossible {n:Nat}(Q:SimpleGraph (Fin n))(w:Fin n→Nat)(ht:Q.CliqueFree 3)
 (ha:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤7)
 (T U C:Finset (Fin n))(hT:T.card=3)(hU:U.card=3)(hC:5≤C.card)
 (hTI:Q.IsIndepSet (T:Set (Fin n)))(hUI:Q.IsIndepSet (U:Set (Fin n)))
 (hTw:∀ i∈T,w i=2)(hUw:∀ i∈U,w i=2)(hCw:∀ i∈C,w i=1)
 (hB:∀ x∈T,∀ y∈U,Q.Adj x y):False:=by
 classical
 let A:=C.filter fun x=>∀ z∈T,¬Q.Adj x z
 let B:=C.filter fun x=>∀ z∈U,¬Q.Adj x z
 have hA:=doubleTripleMissCap Q w ht ha T C hT hTI hTw hCw
 have hB':=doubleTripleMissCap Q w ht ha U C hU hUI hUw hCw
 have hcov:C⊆A∪B:=by
   intro x hx
   apply mem_union.mpr
   by_cases h:∀ z∈T,¬Q.Adj x z
   · exact Or.inl (mem_filter.mpr ⟨hx,h⟩)
   · push_neg at h
     obtain ⟨z,hz,hxz⟩:=h
     apply Or.inr
     apply mem_filter.mpr
     refine ⟨hx,?_⟩
     intro y hy hxy
     have had:=hB z hz y hy
     exact Q.isIndepSet_neighborSet_of_triangleFree ht x hxz hxy had.ne had
 have H: C.card≤A.card+B.card:=(card_le_card hcov).trans (card_union_le _ _)
 change A.card≤2 at hA
 change B.card≤2 at hB'
 omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem fiveFiniteLocal : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 :=by
 classical
 intro Q hm hα m hM hD
 let w (i:Fin 12):Nat:=if i.val<6 then 2 else 1
 let b (x:Fin 18):Fin 12:=⟨if x.val<12 then x.val/2 else x.val-6,by split <;> omega⟩
 let u:Fin 6↪Fin 12:=⟨fun i=>⟨i.val,by omega⟩,fun i j h=>Fin.ext (congrArg (fun x:Fin 12=>x.val) h)⟩
 let v:Fin 6↪Fin 12:=⟨fun i=>⟨6+i.val,by omega⟩,fun i j h=>Fin.ext (by have H:=congrArg Fin.val h;change 6+i.val=6+j.val at H;omega)⟩
 have hw:∀ i,1≤w i∧w i≤2:=by dsimp [w];decide
 have hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>b x=i)).card=w i:=by
   exact fixedBlowCard
 have hU:univ.image u=univ.filter fun i=>w i=2:=by dsimp [u,w];decide
 have hV:univ.image v=univ.filter fun i=>w i=1:=by dsimp [v,w];decide
 have hD' (i j:Fin 6):tcMask m i j=true↔Q.Adj (u i) (u j):=by
   change tcMask m i j=true↔Q.Adj ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
   rw [hD i j]
   unfold tcMask
   simp only [Bool.and_eq_true,decide_eq_true_eq]
   have H:min i.val j.val < max i.val j.val↔i≠j:=by
     constructor
     · intro h he;subst j;simp at h
     · intro h
       have he:i.val≠j.val:=fun h'=>h (Fin.ext h')
       omega
   rw [H]
 have ha:(∀ A:Finset (Fin 12),Q.IsIndepSet (A:Set (Fin 12))→(∑ i∈A,w i)≤7):=hα
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hM
 rcases hM with rfl|rfl|rfl|rfl|rfl
 · by_contra h
   exact m3CoreImpossible Q w b hm hw hf ha h u v hU hV hD'
 · exact pathCoreEmbedding Q w b hm hw hf u v hU hV hD'
 · by_contra h
   exact cpCoreImpossible Q w b hm hw hf ha h u v hU hV hD'
 · exact pathPairCoreEmbedding Q w b hm hw hf u v hU hV hD'
 · exfalso
   let T:Finset (Fin 12):={u 0,u 1,u 2}
   let U:Finset (Fin 12):={u 3,u 4,u 5}
   let C:Finset (Fin 12):=univ.image v
   have hT:T.card=3:=by dsimp [T,u];decide
   have hU':U.card=3:=by dsimp [U,u];decide
   have hC:5≤C.card:=by dsimp [C,v];decide
   have hTI:Q.IsIndepSet (T:Set (Fin 12)):=by
     intro x hx y hy hne had
     simp only [T,mem_coe,mem_insert,mem_singleton] at hx hy
     rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
     all_goals exact Bool.noConfusion ((hD' _ _).mpr had)
   have hUI:Q.IsIndepSet (U:Set (Fin 12)):=by
     intro x hx y hy hne had
     simp only [U,mem_coe,mem_insert,mem_singleton] at hx hy
     rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
     all_goals exact Bool.noConfusion ((hD' _ _).mpr had)
   have hTw (i:Fin 12)(hi:i∈T):w i=2:=by
     simp only [T,mem_insert,mem_singleton] at hi
     rcases hi with rfl|rfl|rfl <;> decide
   have hUw (i:Fin 12)(hi:i∈U):w i=2:=by
     simp only [U,mem_insert,mem_singleton] at hi
     rcases hi with rfl|rfl|rfl <;> decide
   have hCw (i:Fin 12)(hi:i∈C):w i=1:=by
     have hh:i∈univ.filter (fun i=>w i=1):=hV ▸ hi
     exact (mem_filter.mp hh).2
   have hB:∀ x∈T,∀ y∈U,Q.Adj x y:=by
     intro x hx y hy
     simp only [T,U,mem_insert,mem_singleton] at hx hy
     rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
     all_goals apply (hD' _ _).mp;decide
   exact doubleK33Impossible Q w hm.1 ha T U C hT hU' hC hTI hUI hTw hUw hCw hB
end E18SparseEight

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem result : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := E18SparseEight.fiveFiniteLocal

end Child1

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.main Child0.result Child1.result
