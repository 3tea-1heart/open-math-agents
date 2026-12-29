import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1
/-! Split the normalized configuration by whether its first color block contains the first noncentral point of the triple. -/
open private Point Block Space large pairDegree largeDegree quadDegree
 QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
 QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
 QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
 QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
 Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private c2 b2n bit pop3 pop5 minC2 colCost X g dp3_0 dp3_1 dp3_2 dp3_3 dp3_4 tbl4_3 dp2_0 dp2_1 dp2_2 dp2_3 dp2_4 tbl4_2 dpe_0 dpe_1 dpe_2 dpe_3 dpe_4 tbl4_e1 eA eB mF degW d10 anyUp aR sub3 or3 and3 diff3 and5 or10 edgeBit sub5 bT2 pop3F g8 or3F popAnd3 diff3F bT2b bT2c2 evalN3 evalC2_3 anySup3 anySup3M anyF g17 minR3 minR2 fD mpr vrW vW ewOf9 uhOf0 ovOf score5 cuF clF ceF2 ceF stepCheck0 pminCheck0 stepCheck1 pminCheck1 DpB13Ok mp0 cln2 cU cny2 cm01 anyUp_eq_true aR_eq_true if_false_eq_true anyUp_exists aR_exists G1 G2 G3 G4
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1

open private B13Decide.Cny2sProp B13Decide.CutmProp from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1

private def CanonicalCase (hitsFirst : Bool) : Prop :=
  ∀ (hDp : DpB13Ok) (hCny2s : B13Decide.Cny2sProp) (hG1: G1) (hG2: G2) (hG3: G3) (hG4: G4) {L M: S} (hL: QuadFrame L) (hM: QuadCore L M)
   (hno6: ¬ ∃ c6: Paint M 6,Proper c6)
   {c: Paint M 7} (hc: Proper c)
   (hbal: ∀ c': Paint M 7,Proper c'->balScore c<=balScore c')
   (hpos: ∀ i: I,1<=csz c i)
   (hr6: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F)->∀ v,rdeg M D v<=6)
   (hno63: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F) ->
     ∀ v,rdeg M D v=6->ac D v=3->False)
   {A: Assign} (hA: Valid c A) (hmin: ∀ D,Valid c D->phi M A<=phi M D)
   {x w0 w1 w2 w3 w4: V} {i0 i1 i2: I} {B0 B1 Tx: ↑(Triples M)}
   (hrx: rdeg M A x=6) (hacx: ac A x=2) (htdx: td M x=1)
   (hw01: w0≠w1) (hw02: w0≠w2) (hw03: w0≠w3) (hw04: w0≠w4)
   (hw12: w1≠w2) (hw13: w1≠w3) (hw14: w1≠w4)
   (hw23: w2≠w3) (hw24: w2≠w4) (hw34: w3≠w4)
   (hw0x: w0≠x) (hw1x: w1≠x) (hw2x: w2≠x) (hw3x: w3≠x) (hw4x: w4≠x)
   (hWeq: (univ: Finset V) \ insert x (nb (remaining M A) x)={w0,w1,w2,w3,w4})
   (hi01: i0≠i1) (hi02: i0≠i2) (hi12: i1≠i2)
   (hp0: (({x,w0}: B),i0)∈A) (hp1: (({x,w1}: B),i1)∈A)
   (_h6: Tx.1={x,w2,w3}) (hTxc: c Tx=i2)
   (hB0c: c B0=i0) (hB1c: c B1=i1)
   (hord: (B0.1∩{w0,w1,w2,w3,w4}).card<=(B1.1∩{w0,w1,w2,w3,w4}).card)
   (hw3B0: w3∉B0.1)
   (hw3B1: w2∉B0.1->w3∉B1.1)
   (htie: (B0.1∩{w0,w1,w2,w3,w4}).card=(B1.1∩{w0,w1,w2,w3,w4}).card ->
     4*b2n (decide (w4∈B0.1))+2*b2n (decide (w2∈B0.1)||decide (w3∈B0.1))+b2n (decide (w0∈B0.1)||decide (w1∈B0.1)) <=
     4*b2n (decide (w4∈B1.1))+2*b2n (decide (w2∈B1.1)||decide (w3∈B1.1))+b2n (decide (w0∈B1.1)||decide (w1∈B1.1)))
   (hAY_ex : ∃ f : I, f ∉ used c A x ∧ ∃ y1 ∈ nb (remaining M A) x, ∃ y2 ∈ nb (remaining M A) x, (({y1, y2} : B), f) ∈ A)
   (hFirst : decide (w2 ∈ B0.1) = hitsFirst), False

def H1 : Prop := CanonicalCase true
def H2 : Prop := CanonicalCase false

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
 intro firstHits firstMisses hSound hDp L M hL hM _h9 hno6 c hc hbal hpos hr6 hno63 A hA hmin x hrx hac htd hq0 hAY_ex ⟨hG1, hG2, hG3, hG4⟩
 let Y:=nb (remaining M A) x
 have hY6 : Y.card=6:=(nb_card (fun e he=>pair2 (mem_sdiff.mp he).1) x).trans hrx
 have hxY : x∉Y:=fun hx=>mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
 obtain ⟨q0,q1,hq01,hqeq⟩:=card_eq_two.mp hac
 have hq0_ai : q0∈ai A x:=by rw [hqeq];simp
 have hq1_ai : q1∈ai A x:=by rw [hqeq];simp
 have hq0A : q0∈A:=(mem_filter.mp hq0_ai).1
 have hq1A : q1∈A:=(mem_filter.mp hq1_ai).1
 have hxq0 : x∈q0.1:=(mem_filter.mp hq0_ai).2
 have hxq1 : x∈q1.1:=(mem_filter.mp hq1_ai).2
 obtain ⟨w0,hw0x,hq0_1⟩:=ends (pair2 (hA.1 q0 hq0A).1) hxq0
 obtain ⟨w1,hw1x,hq1_1⟩:=ends (pair2 (hA.1 q1 hq1A).1) hxq1
 let i0:=q0.2;let i1:=q1.2
 have hp0 : (({x,w0} : B),i0)∈A:=(Prod.ext hq0_1.symm rfl : ({x,w0},i0)=q0)▸hq0A
 have hp1 : (({x,w1} : B),i1)∈A:=(Prod.ext hq1_1.symm rfl : ({x,w1},i1)=q1)▸hq1A
 have hi01 : i0≠i1:=fun h=>disjoint_left.mp ((hA.2 q0 hq0A q1 hq1A hq01).2 h) hxq0 hxq1
 have hw01 : w0≠w1:=fun h=>(hA.2 q0 hq0A q1 hq1A hq01).1 (by rw [hq0_1,hq1_1,h])
 have hti1 : (ti (M:=M) x).card=1:=by rw [ti_card,htd]
 obtain ⟨Tx,hTx_uni⟩:=card_eq_one.mp hti1
 have hTx_mem : Tx∈ti (M:=M) x:=(by rw [hTx_uni];simp)
 have hxTx : x∈Tx.1:=(mem_filter.mp hTx_mem).2
 have hTx3 : Tx.1.card=3:=by
   have hge3 : 3<=Tx.1.card:=(mem_filter.mp Tx.2).2
   have hle4 : Tx.1.card<=4:=QuadFrame.maxSize hL Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1)
   by_contra hne
   have h4 : Tx.1.card=4:=by omega
   have hpos4 : 1<=(M.filter fun b=>b.card=4/\x∈b).card :=
      Finset.one_le_card.mpr ⟨Tx.1,mem_filter.mpr ⟨(mem_filter.mp Tx.2).1,h4,hxTx⟩⟩
   omega
 let i2:=c Tx
 have hTxc : c Tx=i2:=rfl
 have hi02 : i0≠i2:=fun h=>disjoint_left.mp ((hA.1 _ hp0).2 Tx h.symm) hxTx (by simp)
 have hi12 : i1≠i2:=fun h=>disjoint_left.mp ((hA.1 _ hp1).2 Tx h.symm) hxTx (by simp)
 let W:=(univ : Finset V) \ insert x Y
 have hW5 : W.card=5:=by
   rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_insert_of_notMem hxY,hY6]
 have hw0W : w0∈W:=mem_sdiff.mpr ⟨mem_univ _,fun h=>by
   rcases mem_insert.mp h with rfl | hY
   · exact hw0x rfl
   · exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_,hp0,rfl⟩)⟩
 have hw1W : w1∈W:=mem_sdiff.mpr ⟨mem_univ _,fun h=>by
   rcases mem_insert.mp h with rfl | hY
   · exact hw1x rfl
   · exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_,hp1,rfl⟩)⟩
 have _h198 : (Tx.1.erase x).card=2:=by rw [card_erase_of_mem hxTx,hTx3]
 obtain ⟨w2,w3,hw23,hTx_er_eq⟩:=card_eq_two.mp _h198
 have _h6 : Tx.1={x,w2,w3}:=by rw [← insert_erase hxTx,hTx_er_eq]
 have _h61 : Tx.1.erase x⊆W:=fun v hv=>by
   obtain ⟨hvx,hvT⟩:=mem_erase.mp hv
   refine mem_sdiff.mpr ⟨mem_univ v,fun h=>?_⟩
   rcases mem_insert.mp h with rfl | hY
   · exact hvx rfl
   · exact E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM hvx.symm hxTx hvT (mem_sdiff.mp (mem_nb.mp hY)).1
 have _h32 : w0∉Tx.1/\w1∉Tx.1:=by
   refine ⟨fun h=>?_,fun h=>?_⟩
   · exact E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM hw0x.symm hxTx h (hA.1 _ hp0).1
   · exact E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM hw1x.symm hxTx h (hA.1 _ hp1).1
 have hw2m : w2∈Tx.1.erase x:=(by rw [hTx_er_eq];simp)
 have hw3m : w3∈Tx.1.erase x:=(by rw [hTx_er_eq];simp)
 have hw2x : w2≠x:=(mem_erase.mp hw2m).1
 have hw3x : w3≠x:=(mem_erase.mp hw3m).1
 have hw02 : w0≠w2:=fun h=>_h32.1 (h▸(mem_erase.mp hw2m).2)
 have hw03 : w0≠w3:=fun h=>_h32.1 (h▸(mem_erase.mp hw3m).2)
 have hw12 : w1≠w2:=fun h=>_h32.2 (h▸(mem_erase.mp hw2m).2)
 have hw13 : w1≠w3:=fun h=>_h32.2 (h▸(mem_erase.mp hw3m).2)
 have h4sub : ({w0,w1,w2,w3} : B)⊆W:=fun v hv=>by
   rcases (show v=w0\/v=w1\/v=w2\/v=w3 by simpa using hv) with rfl | rfl | rfl | rfl
   · exact hw0W
   · exact hw1W
   · exact _h61 hw2m
   · exact _h61 hw3m
 have h4card : ({w0,w1,w2,w3} : B).card=4:=by simp [hw01,hw02,hw03,hw12,hw13,hw23]
 have hw4_card : (W \ {w0,w1,w2,w3}).card=1:=by rw [card_sdiff_of_subset h4sub,hW5,h4card]
 obtain ⟨w4,hw4_eq⟩:=card_eq_one.mp hw4_card
 have hw4_mem : w4∈W \ {w0,w1,w2,w3}:=(by rw [hw4_eq];simp)
 obtain ⟨hw4W,hw4not⟩:=mem_sdiff.mp hw4_mem
 have hw04 : w0≠w4:=fun h=>hw4not (by simp [h])
 have hw14 : w1≠w4:=fun h=>hw4not (by simp [h])
 have hw24 : w2≠w4:=fun h=>hw4not (by simp [h])
 have hw34 : w3≠w4:=fun h=>hw4not (by simp [h])
 have hw4x : w4≠x:=fun h=>(mem_sdiff.mp hw4W).2 (by simp [h])
 have hWeq : W={w0,w1,w2,w3,w4}:=by
   have hsub : ({w0,w1,w2,w3,w4} : B)⊆W:=fun v hv=>by
     rcases (show v=w0\/v=w1\/v=w2\/v=w3\/v=w4 by simpa using hv) with rfl | rfl | rfl | rfl | rfl
     · exact hw0W
     · exact hw1W
     · exact _h61 hw2m
     · exact _h61 hw3m
     · exact hw4W
   have hc5 : ({w0,w1,w2,w3,w4} : B).card=5:=by
     simp [hw01,hw02,hw03,hw04,hw12,hw13,hw14,hw23,hw24,hw34]
   exact (eq_of_subset_of_card_le hsub (by rw [hc5,hW5])).symm
 obtain ⟨B0,hB0⟩:=card_pos.mp (hpos i0)
 obtain ⟨B1,hB1⟩:=card_pos.mp (hpos i1)
 have hB0c : c B0=i0:=(mem_filter.mp hB0).2
 have hB1c : c B1=i1:=(mem_filter.mp hB1).2
 have _h127 : ∀ (a b c d e : V),({a,b,c,d,e} : B)={b,a,c,d,e}:=fun a b c d e=>by
   rw [insert_comm a b]
 have _h78 : ∀ (a b c d e : V),({a,b,c,d,e} : B)={a,b,d,c,e}:=fun a b c d e=>by
   rw [insert_comm c d]
 have _h173 : ∀ (a b c : V),({a,b,c} : B)={a,c,b}:=fun a b c=>by
   rw [Finset.pair_comm b c]
 have hrun : ∀ (a0 a1 : V) (j0 j1 : I) (T0 T1 : ↑(Triples M)),
     a0≠a1->a0≠w2->a0≠w3->a0≠w4->a1≠w2->a1≠w3->a1≠w4 ->
     a0≠x->a1≠x->W={a0,a1,w2,w3,w4} ->
     j0≠j1->j0≠i2->j1≠i2 ->
     (({x,a0} : B),j0)∈A->(({x,a1} : B),j1)∈A ->
     c T0=j0->c T1=j1 ->
     (T0.1∩{a0,a1,w2,w3,w4}).card<=(T1.1∩{a0,a1,w2,w3,w4}).card ->
     ((T0.1∩{a0,a1,w2,w3,w4}).card=(T1.1∩{a0,a1,w2,w3,w4}).card ->
       4*b2n (decide (w4∈T0.1))+2*b2n (decide (w2∈T0.1)||decide (w3∈T0.1))+b2n (decide (a0∈T0.1)||decide (a1∈T0.1)) <=
       4*b2n (decide (w4∈T1.1))+2*b2n (decide (w2∈T1.1)||decide (w3∈T1.1))+b2n (decide (a0∈T1.1)||decide (a1∈T1.1))) ->
     False:=by
   intro a0 a1 j0 j1 T0 T1 ha01 ha02 ha03 ha04 ha12 ha13 ha14 ha0x ha1x hWe hj01 hj02 hj12 hpa0 hpa1 hT0c hT1c hle htie
   have _h201 : T0.1≠Tx.1:=fun h=>hj02 (hT0c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
   have hlin0:=QuadFrame.linear hL T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1)
     Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) _h201
   have hno2_0 : ∀ {u v : V},u≠v->u∈Tx.1->v∈Tx.1->u∈T0.1->v∈T0.1->False:=fun huv huT hvT hu0 hv0=>by
     have:=card_le_card (insert_subset (mem_inter.mpr ⟨hu0,huT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0,hvT⟩)))
     rw [card_pair huv] at this;omega
   have _h200 : T1.1≠Tx.1:=fun h=>hj12 (hT1c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
   have hlin1:=QuadFrame.linear hL T1.1 (QuadCore.subset hM (mem_filter.mp T1.2).1)
     Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) _h200
   have hno2_1 : ∀ {u v : V},u≠v->u∈Tx.1->v∈Tx.1->u∈T1.1->v∈T1.1->False:=fun huv huT hvT hu1 hv1=>by
     have:=card_le_card (insert_subset (mem_inter.mpr ⟨hu1,huT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv1,hvT⟩)))
     rw [card_pair huv] at this;omega
   have _h168 : (T0.1∩{a0,a1,w3,w2,w4}).card=(T1.1∩{a0,a1,w3,w2,w4}).card ->
       4*b2n (decide (w4∈T0.1))+2*b2n (decide (w3∈T0.1)||decide (w2∈T0.1))+b2n (decide (a0∈T0.1)||decide (a1∈T0.1)) <=
       4*b2n (decide (w4∈T1.1))+2*b2n (decide (w3∈T1.1)||decide (w2∈T1.1))+b2n (decide (a0∈T1.1)||decide (a1∈T1.1)):=by
     intro heq
     rw [← _h78 a0 a1 w2 w3 w4] at heq
     rw [Bool.or_comm (decide (w3∈T0.1)),Bool.or_comm (decide (w3∈T1.1))]
     exact htie heq
   by_cases c3 : w3∈T0.1
   · have hc2 : w2∉T0.1:=fun h=>hno2_0 hw23 (by rw [_h6];simp) (by rw [_h6];simp) h c3
     exact firstHits hDp (show B13Decide.Cny2sProp ∧ B13Decide.CutmProp from hSound).1 hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
       ha01 ha03 ha02 ha04 ha13 ha12 ha14 hw23.symm hw34 hw24 ha0x ha1x hw3x hw2x hw4x
       (hWe.trans (_h78 a0 a1 w2 w3 w4)) hj01 hj02 hj12 hpa0 hpa1 (_h6.trans (_h173 x w2 w3))
       hTxc hT0c hT1c (by rw [← _h78 a0 a1 w2 w3 w4];exact hle)
       hc2 (fun h=>(h c3).elim) _h168 hAY_ex (decide_eq_true c3)
   · by_cases c2 : w2∈T0.1
     · exact firstHits hDp (show B13Decide.Cny2sProp ∧ B13Decide.CutmProp from hSound).1 hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
         ha01 ha02 ha03 ha04 ha12 ha13 ha14 hw23 hw24 hw34 ha0x ha1x hw2x hw3x hw4x
         hWe hj01 hj02 hj12 hpa0 hpa1 _h6 hTxc hT0c hT1c hle c3 (fun h=>(h c2).elim) htie hAY_ex (decide_eq_true c2)
     · by_cases d3 : w3∈T1.1
       · have hd2 : w2∉T1.1:=fun h=>hno2_1 hw23 (by rw [_h6];simp) (by rw [_h6];simp) h d3
         exact firstMisses hDp (show B13Decide.Cny2sProp ∧ B13Decide.CutmProp from hSound).1 hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
           ha01 ha03 ha02 ha04 ha13 ha12 ha14 hw23.symm hw34 hw24 ha0x ha1x hw3x hw2x hw4x
           (hWe.trans (_h78 a0 a1 w2 w3 w4)) hj01 hj02 hj12 hpa0 hpa1 (_h6.trans (_h173 x w2 w3))
           hTxc hT0c hT1c (by rw [← _h78 a0 a1 w2 w3 w4];exact hle)
           c2 (fun _=>hd2) _h168 hAY_ex (decide_eq_false c3)
       · exact firstMisses hDp (show B13Decide.Cny2sProp ∧ B13Decide.CutmProp from hSound).1 hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
           ha01 ha02 ha03 ha04 ha12 ha13 ha14 hw23 hw24 hw34 ha0x ha1x hw2x hw3x hw4x
           hWe hj01 hj02 hj12 hpa0 hpa1 _h6 hTxc hT0c hT1c hle c3 (fun _=>d3) htie hAY_ex (decide_eq_false c2)
 let sc (T : ↑(Triples M)) : Nat :=
   4*b2n (decide (w4∈T.1))+2*b2n (decide (w2∈T.1)||decide (w3∈T.1))+b2n (decide (w0∈T.1)||decide (w1∈T.1))
 by_cases hord : (B0.1∩{w0,w1,w2,w3,w4}).card<(B1.1∩{w0,w1,w2,w3,w4}).card \/
     ((B0.1∩{w0,w1,w2,w3,w4}).card=(B1.1∩{w0,w1,w2,w3,w4}).card/\sc B0<=sc B1)
 · exact hrun w0 w1 i0 i1 B0 B1 hw01 hw02 hw03 hw04 hw12 hw13 hw14 hw0x hw1x hWeq hi01 hi02 hi12 hp0 hp1 hB0c hB1c
     (by rcases hord with h | ⟨h,_⟩ <;> omega)
     (fun heq=>hord.elim (fun h=>by omega) (fun ⟨_,hsc⟩=>hsc))
 · push_neg at hord
   exact hrun w1 w0 i1 i0 B1 B0 hw01.symm hw12 hw13 hw14 hw02 hw03 hw04 hw1x hw0x (hWeq.trans (_h127 w0 w1 w2 w3 w4))
     hi01.symm hi12 hi02 hp1 hp0 hB1c hB0c
     (by rw [← _h127 w0 w1 w2 w3 w4];omega)
     (fun heq=>by
       rw [← _h127 w0 w1 w2 w3 w4] at heq
       rw [Bool.or_comm (decide (w1∈B1.1)),Bool.or_comm (decide (w1∈B0.1))]
       have:=hord.2 heq.symm;dsimp only [sc] at this;omega)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
