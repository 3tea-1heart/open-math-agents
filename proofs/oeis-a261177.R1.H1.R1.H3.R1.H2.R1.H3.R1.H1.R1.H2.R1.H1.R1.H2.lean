import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
/- OEIS A261177. Uses the merged Delacorte four-corner labeling of @thehalvo and original contributors. Actual physical seat and divisor invoices prove the upper bound. -/
namespace GenuineSparseHallPairs
abbrev Cell := Fin 64
def eraseAt (i:Cell) : List (Cell×Cell)→Nat
 | [] => 0
 | (j,p)::tail => (if i=j then 2^p.val else 0) ||| eraseAt i tail
theorem test (i p:Cell)(ls:List (Cell×Cell)):
 (eraseAt i ls).testBit p.val=decide ((i,p)∈ls) := by
 induction ls with
 | nil => simp [eraseAt]
 | cons x ls ih =>
    obtain ⟨j,t⟩:=x
    by_cases id:i=j
    · subst j
      by_cases pos:p=t
      · subst t
        simp [eraseAt,Nat.testBit_or,Nat.testBit_two_pow,ih]
      · have diff:p.val≠t.val:=fun h=>pos (Fin.ext h)
        simp [eraseAt,Nat.testBit_or,Nat.testBit_two_pow,ih,diff,Ne.symm diff,pos,Ne.symm pos]
    · simp [eraseAt,id,Nat.testBit_or,ih,Ne.symm id]
end GenuineSparseHallPairs

section
open Finset
namespace Del8
open Finset
abbrev Cell := Fin 64
abbrev Board := Equiv.Perm Cell
def x (s : Cell) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
def y (s : Cell) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def mass (i : Cell) : ℤ := ∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0
def moment (i s : Cell) : ℤ := mass i * (x s ^ 2 + y s ^ 2)
def scatter (d : ℕ) (q : Board) : ℤ := (d.totient : ℤ) *
  ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)
def original (q : Board) : ℤ := (∑ i, moment i (q i)) - ∑ d ∈ Icc 1 32, scatter d q
abbrev Wage := ℕ → Cell → Cell → ℤ
def prize (scale : ℤ) (w : Wage) (i s : Cell) : ℤ :=
  scale * moment i s + ∑ d ∈ Icc 1 32, w d i s
def bank (scale : ℤ) (w : Wage) (q : Board) (d : ℕ) : ℤ :=
  scale * scatter d q + ∑ i, w d i (q i)
theorem exactPayroll (q : Board) (scale : ℤ) (w : Wage) :
    scale * original q = (∑ i, prize scale w i (q i)) - ∑ d ∈ Icc 1 32, bank scale w q d := by
  simp only [original, prize, bank, mul_sub, Finset.mul_sum, Finset.sum_add_distrib]
  have swap : (∑ i : Cell, ∑ d ∈ Icc 1 32, w d i (q i)) =
    ∑ d ∈ Icc 1 32, ∑ i : Cell, w d i (q i) := Finset.sum_comm
  rw [swap]
  abel
end Del8
namespace OriginalGridArithmetic
abbrev Cell := Fin 64
abbrev Board := Equiv.Perm Cell
def column (s : Cell) : ℤ := (s.val % 8 : ℕ)
def row (s : Cell) : ℤ := (s.val / 8 : ℕ)
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def registered (q : Board) : ℤ :=
  let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
  let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
  let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
def dispersion (s : Finset Cell) (f : Cell → ℤ) : ℤ :=
  (s.card : ℤ) * (∑ i ∈ s, (f i)^2) - (∑ i ∈ s, f i)^2
theorem translateThenDouble (s : Finset Cell) (f : Cell → ℤ) :
    dispersion s (fun i => 2 * f i - 7) = 4 * dispersion s f := by
  have ha : (∑ i ∈ s, (2 * f i - 7)) = 2 * (∑ i ∈ s, f i) - (s.card : ℤ)*7 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    simp
  have hb : (∑ i ∈ s, (2 * f i - 7)^2) =
      4 * (∑ i ∈ s,(f i)^2) - 28 * (∑ i ∈ s,f i) + (s.card : ℤ)*49 := by
    calc
      _ = ∑ i ∈ s, (4*(f i)^2 - 28*f i + 49) := by apply Finset.sum_congr rfl;intro i hi;ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum];simp
  unfold dispersion
  change (s.card:ℤ)*(∑ i ∈ s,(2*f i-7)^2)-(∑i ∈ s,(2*f i-7))^2 = _
  rw [ha,hb]
  ring
theorem interchange (f : Cell → ℤ) :
    (∑ i : Cell, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) * f i)
      = ∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((labels d).card : ℤ) * (∑ i ∈ labels d, f i) := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  simp only [ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp
def original (q : Board) : ℤ :=
  ∑ d ∈ Icc 1 32, (d.totient : ℤ) * (dispersion (labels d) (fun i => row (q i)) + dispersion (labels d) (fun i => column (q i)))
theorem genuineCenteredValueIsFourTimesAnInteger (q : Board) : registered q = 4 * original q := by
  unfold registered
  change (∑ i : Cell, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((2*row (q i)-7)^2+(2*column (q i)-7)^2)) -
       (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, (2*row (q i)-7))^2+(∑ i ∈ labels d,(2*column (q i)-7))^2)) = _
  rw [interchange,←Finset.sum_sub_distrib]
  unfold original
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have a:=translateThenDouble (labels d) (fun i => row (q i))
  have b:=translateThenDouble (labels d) (fun i => column (q i))
  simp only [dispersion] at a b ⊢
  rw [Finset.sum_add_distrib]
  linear_combination (d.totient : ℤ)*a + (d.totient : ℤ)*b
end OriginalGridArithmetic
namespace DelacortePhysicalChannels
end DelacortePhysicalChannels
end
section
open Finset
namespace LiteralDelacorteSalary
abbrev Cell := Del8.Cell
def allMass : Array ℕ := #[16384,24576,27136,32768,28672,40448,30208,40960,37888,43008,29184,53760,28672,44544,47616,49152,28672,55808,30208,57344,50176,42496,27648,66048,38912,43008,47104,58880,30720,71168,31744,57344,39936,36864,42496,69120,16384,38400,39424,65536,16384,69632,16384,50688,58368,35840,16384,74240,30208,53248,39424,51200,16384,65024,41472,67072,40960,38912,16384,90624,16384,39936,60928,57344]
def memberDivs (i : Cell) : List Nat := match i.val with
  | 0 => [1]
  | 1 => [1, 2]
  | 2 => [1, 3]
  | 3 => [1, 2, 4]
  | 4 => [1, 5]
  | 5 => [1, 2, 3, 6]
  | 6 => [1, 7]
  | 7 => [1, 2, 4, 8]
  | 8 => [1, 3, 9]
  | 9 => [1, 2, 5, 10]
  | 10 => [1, 11]
  | 11 => [1, 2, 3, 4, 6, 12]
  | 12 => [1, 13]
  | 13 => [1, 2, 7, 14]
  | 14 => [1, 3, 5, 15]
  | 15 => [1, 2, 4, 8, 16]
  | 16 => [1, 17]
  | 17 => [1, 2, 3, 6, 9, 18]
  | 18 => [1, 19]
  | 19 => [1, 2, 4, 5, 10, 20]
  | 20 => [1, 3, 7, 21]
  | 21 => [1, 2, 11, 22]
  | 22 => [1, 23]
  | 23 => [1, 2, 3, 4, 6, 8, 12, 24]
  | 24 => [1, 5, 25]
  | 25 => [1, 2, 13, 26]
  | 26 => [1, 3, 9, 27]
  | 27 => [1, 2, 4, 7, 14, 28]
  | 28 => [1, 29]
  | 29 => [1, 2, 3, 5, 6, 10, 15, 30]
  | 30 => [1, 31]
  | 31 => [1, 2, 4, 8, 16, 32]
  | 32 => [1, 3, 11]
  | 33 => [1, 2, 17]
  | 34 => [1, 5, 7]
  | 35 => [1, 2, 3, 4, 6, 9, 12, 18]
  | 36 => [1]
  | 37 => [1, 2, 19]
  | 38 => [1, 3, 13]
  | 39 => [1, 2, 4, 5, 8, 10, 20]
  | 40 => [1]
  | 41 => [1, 2, 3, 6, 7, 14, 21]
  | 42 => [1]
  | 43 => [1, 2, 4, 11, 22]
  | 44 => [1, 3, 5, 9, 15]
  | 45 => [1, 2, 23]
  | 46 => [1]
  | 47 => [1, 2, 3, 4, 6, 8, 12, 16, 24]
  | 48 => [1, 7]
  | 49 => [1, 2, 5, 10, 25]
  | 50 => [1, 3, 17]
  | 51 => [1, 2, 4, 13, 26]
  | 52 => [1]
  | 53 => [1, 2, 3, 6, 9, 18, 27]
  | 54 => [1, 5, 11]
  | 55 => [1, 2, 4, 7, 8, 14, 28]
  | 56 => [1, 3, 19]
  | 57 => [1, 2, 29]
  | 58 => [1]
  | 59 => [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30]
  | 60 => [1]
  | 61 => [1, 2, 31]
  | 62 => [1, 3, 7, 9, 21]
  | 63 => [1, 2, 4, 8, 16, 32]
  | _ => []
theorem exactMembers : ∀i:Cell, (memberDivs i).Nodup ∧ (memberDivs i).toFinset=(Icc 1 32).filter (fun d=>d∣i.val+1) := by decide +kernel
theorem sizesOfDivisors : ∀ j:Fin 32, (Del8.labels (j.val+1)).card=64/(j.val+1) := by decide +kernel
theorem cardExact (d:Nat) (hd:d∈Icc 1 32) : (Del8.labels d).card=64/d := by
  obtain ⟨hl,hu⟩:=mem_Icc.mp hd
  let j:Fin 32:=⟨d-1,by omega⟩
  have he:j.val+1=d:=by dsimp [j]; omega
  simpa only [he] using sizesOfDivisors j
theorem paidMassTable : ∀i:Cell, (256:Int)*((memberDivs i).map (fun d=>(d.totient:Int)*(64/d:Nat))).sum=(allMass[i.val]! : ℤ) := by decide +kernel
theorem trueMass (i:Cell) : (256:Int)*Del8.mass i=(allMass[i.val]! : ℤ) := by
  rw [←paidMassTable i]
  congr 1
  unfold Del8.mass
  simp only [Del8.labels,mem_filter,mem_univ,true_and]
  have changeCard : (∑d∈Icc 1 32,if d∣i.val+1 then (d.totient:Int)*((univ.filter (fun j:Cell=>d∣j.val+1)).card:Int) else 0) = ∑d∈Icc 1 32,if d∣i.val+1 then (d.totient:Int)*(64/d:Nat) else 0 := by
    apply sum_congr rfl; intro d hd; change _ = _; rw [show (univ.filter (fun j:Cell=>d∣j.val+1)).card=64/d from cardExact d hd]
  rw [changeCard,←sum_filter,←(exactMembers i).2,List.sum_toFinset _ (exactMembers i).1]
def payoff (w : Del8.Wage) (i s : Cell) :=
  ((allMass[i.val]! : ℤ))*(Del8.x s^2+Del8.y s^2)+((memberDivs i).map (fun d=>w d i s)).sum
def gated (w : Del8.Wage) : Del8.Wage := fun d i s=>if d∣i.val+1 then w d i s else 0
theorem trueCost (i s : Cell) (w : Del8.Wage) : Del8.prize 256 (gated w) i s=payoff w i s := by
  unfold Del8.prize payoff Del8.moment
  rw [←mul_assoc,trueMass]
  congr 1
  unfold gated
  rw [←sum_filter,←(exactMembers i).2,List.sum_toFinset _ (exactMembers i).1]
end LiteralDelacorteSalary
end
section
open Finset
namespace Del8.TrueNames
open Finset
end Del8.TrueNames
namespace TwentyFourCanonicalOriginalRows
abbrev Cell := Del8.Cell
def edges : List (Cell×Cell) := [(0,36),(36,40),(40,42),(42,46),(46,52),(52,58),(58,60),(6,48),(31,63)]
end TwentyFourCanonicalOriginalRows
end
section
open Finset
namespace OriginalGridDisjointPhysicalMenus
abbrev Cell := Del8.Cell
abbrev Board := Del8.Board
def allowed (D:Array ℕ)(i s:Cell) : Prop := (D[i.val]!).testBit s.val=true
instance (D:Array ℕ)(i s:Cell) : Decidable (allowed D i s) := by unfold allowed;infer_instance
def fits (D:Array ℕ)(q:Board):Prop := ∀i,allowed D i (q i)
end OriginalGridDisjointPhysicalMenus
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples
open Del8 (Cell Board Wage)
abbrev DS := Icc 1 (32:ℕ)
def loss (w c:Wage) (a r:Cell→ℤ) (i s:Cell) : ℤ :=
 a i+r s-Del8.prize 256 w i s+∑d∈DS,c d i s
def invoice (w c:Wage)(q:Board)(d:ℕ) : ℤ :=
 Del8.bank 256 w q d-∑i:Cell,c d i (q i)
theorem exactPhysicalBudget (w c:Wage)(a r:Cell→ℤ)(q:Board) :
 (∑i:Cell,loss w c a r i (q i))+(∑d∈DS,invoice w c q d) =
 (∑i,a i)+(∑s,r s)-1024*OriginalGridArithmetic.original q := by
  have E := Del8.exactPayroll q 256 w
  have O := OriginalGridArithmetic.genuineCenteredValueIsFourTimesAnInteger q
  change Del8.original q=4*OriginalGridArithmetic.original q at O
  have comm : (∑i:Cell,∑d∈DS,c d i (q i))=∑d∈DS,∑i:Cell,c d i (q i) := sum_comm
  simp only [loss,invoice,sum_add_distrib,sum_sub_distrib,Equiv.sum_comp q r,comm]
  dsimp only [DS] at *
  linarith
structure Slip where
 owners : Finset Cell
 atSeat : Cell→Cell
def follows (q:Board)(T:Slip) : Prop := ∀ i∈T.owners,T.atSeat i=q i
end OriginalGridLinkedDivisorTuples
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour
open Del8 (Cell Board Wage)
def corners : Finset Cell := {59,29,47,23}
def assigned : Cell→Cell := fun i=>if i=59 then 0 else if i=29 then 63 else if i=47 then 7 else 56
def realPins (q:Board) : Prop := ∀i∈corners,q i=assigned i
theorem pins_of_raw (q:Board)(a:q 59=0)(b:q 29=63)(c:q 47=7)(d:q 23=56) : realPins q := by
 intro i hi; simp only [corners,mem_insert,mem_singleton] at hi
 rcases hi with h|h|h|h <;> subst i <;> first | exact a | exact b | exact c | exact d
def free (d:ℕ) : Finset Cell := Del8.labels d \ corners
def anchors (d:ℕ) : Finset Cell := Del8.labels d ∩ corners
def onlyFree (w:Wage) : Wage := fun d i s => if i∈free d then w d i s else 0
theorem onlyFreeTotal (w:Wage)(q:Board)(d:ℕ) :
 (∑i:Cell,onlyFree w d i (q i))=∑i∈free d,w d i (q i) := by
 classical
 simp [onlyFree,Finset.sum_ite_mem]
theorem decompose (q:Board)(pin:realPins q)(d:ℕ)(v:Cell→ℤ):
 (∑i∈Del8.labels d,v (q i))=(∑i∈anchors d,v (assigned i))+(∑i∈free d,v (q i)) := by
 classical
 have H:anchors d∪free d=Del8.labels d:=by ext i; simp [anchors,free];tauto
 have dis:Disjoint (anchors d) (free d) := by simp [disjoint_left,anchors,free];tauto
 conv_lhs=>rw [← H,sum_union dis]
 rw [show (∑i∈anchors d,v (q i))=∑i∈anchors d,v (assigned i) by
        apply sum_congr rfl
        intro i hi
        rw [pin i (mem_inter.mp hi).2]]
def amount (w c:Wage)(d:ℕ)(T:Slip) : ℤ :=
 let sx:=(∑i∈anchors d,Del8.x (assigned i))+(∑i∈free d,Del8.x (T.atSeat i))
 let sy:=(∑i∈anchors d,Del8.y (assigned i))+(∑i∈free d,Del8.y (T.atSeat i))
 256*(d.totient:ℤ)*(sx^2+sy^2)+(∑i∈free d,(w d i (T.atSeat i)-c d i (T.atSeat i)))
theorem trueAmount (q:Board)(pin:realPins q)(w c:Wage)(d:ℕ)(T:Slip)
 (scope:free d⊆T.owners)(good:follows q T):
 amount w c d T = invoice (onlyFree w) (onlyFree c) q d := by
 have px : (∑i∈free d,Del8.x (T.atSeat i))=∑i∈free d,Del8.x (q i) := sum_congr rfl fun i hi=>by rw [good i (scope hi)]
 have py : (∑i∈free d,Del8.y (T.atSeat i))=∑i∈free d,Del8.y (q i) := sum_congr rfl fun i hi=>by rw [good i (scope hi)]
 have ww : (∑i∈free d,(w d i (T.atSeat i)-c d i (T.atSeat i)))=∑i∈free d,(w d i (q i)-c d i (q i)) := sum_congr rfl fun i hi=>by rw [good i (scope hi)]
 simp only [amount,invoice,Del8.bank,Del8.scatter,onlyFreeTotal,px,py,ww,← decompose q pin d,sum_sub_distrib]
 ring
def short : List ℕ := [10,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32]
end OriginalGridLinkedDivisorTuples.RawTwentyFour
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal
open Del8 (Cell Board Wage)
def wage (d:ℕ)(i s:Cell) : ℤ := match d,i.val with
 | 9,8 => ((#[-399,-285,-171,-57,57,171,285,399] : Array ℤ)[s.val % 8]!)
 | 9,17 => ((#[-399,-285,-171,-57,57,171,285,399] : Array ℤ)[s.val % 8]!)
 | 9,26 => ((#[-399,-285,-171,-57,57,171,285,399] : Array ℤ)[s.val % 8]!)
 | 9,35 => ((#[-399,-285,-171,-57,57,171,285,399] : Array ℤ)[s.val % 8]!)
 | 9,44 => ((#[-399,-285,-171,-57,57,171,285,399] : Array ℤ)[s.val % 8]!)
 | 9,53 => ((#[-399,-285,-171,-57,57,171,285,399] : Array ℤ)[s.val % 8]!)
 | 9,62 => ((#[-399,-285,-171,-57,57,171,285,399] : Array ℤ)[s.val % 8]!)
 | 12,11 => ((#[-1736,-1240,-744,-248,248,744,1240,1736] : Array ℤ)[s.val / 8]!)+((#[-560,-400,-240,-80,80,240,400,560] : Array ℤ)[s.val % 8]!)
 | 12,35 => ((#[-1736,-1240,-744,-248,248,744,1240,1736] : Array ℤ)[s.val / 8]!)+((#[-560,-400,-240,-80,80,240,400,560] : Array ℤ)[s.val % 8]!)
 | 13,12 => ((#[-2745740,-2993548,-3005836,-3005836,-3005836,-3005836,-2993548,-2745740] : Array ℤ)[s.val / 8]!)+((#[0,12288,0,0,0,0,0,0] : Array ℤ)[s.val % 8]!)
 | 13,25 => ((#[0,0,29104,0,0,0,0,0] : Array ℤ)[s.val / 8]!)
 | 13,38 => ((#[16384,0,0,16384,0,0,0,0] : Array ℤ)[s.val / 8]!)
 | 13,51 => (3005836:ℤ)+((#[0,0,0,11856,0,0,0,0] : Array ℤ)[s.val % 8]!)
 | 14,13 => ((#[-3536674,-3538413,-3537601,-3539340,-3539340,-3533196,-3534935,-3536674] : Array ℤ)[s.val / 8]!)+((#[0,-927,-1050,-2666,-2666,246,123,0] : Array ℤ)[s.val % 8]!)
 | 14,27 => ((#[0,-1739,4405,4405,2666,3478,1739,0] : Array ℤ)[s.val / 8]!)+((#[804,681,3593,3593,3470,3347,1731,1608] : Array ℤ)[s.val % 8]!)
 | 14,41 => ((#[0,-1739,4405,286112,286112,5274,1739,0] : Array ℤ)[s.val / 8]!)+((#[-804,-927,1985,1985,1862,1739,123,0] : Array ℤ)[s.val % 8]!)
 | 14,55 => ((#[0,-1739,4405,10549,8810,5274,1739,0] : Array ℤ)[s.val / 8]!)+((#[-804,-927,5217,248322,5217,1739,123,0] : Array ℤ)[s.val % 8]!)
 | 15,14 => ((#[0,-8192,-15282,-23474,-23474,-12906,-4714,3478] : Array ℤ)[s.val / 8]!)+((#[-3676556,-3684748,-3692549,-3700741,-3699599,-3691407,-3683698,-3675506] : Array ℤ)[s.val % 8]!)
 | 15,44 => ((#[-3478,4714,15282,23474,23474,15282,8192,0] : Array ℤ)[s.val / 8]!)+((#[-1050,7954,14852,97229,97114,15994,8192,0] : Array ℤ)[s.val % 8]!)
 | 16,15 => ((#[75601,63931,35979,55574,55574,47814,67409,75601] : Array ℤ)[s.val / 8]!)+((#[-3825313,-3833670,-3853100,-3845340,-3845340,-3853100,-3832620,-3825313] : Array ℤ)[s.val % 8]!)
 | 16,31 => ((#[-75601,-56006,-47814,-28219,-20027,-27787,-8192,0] : Array ℤ)[s.val / 8]!)+((#[-4176283,-4184640,-4204070,-4196310,-4134735,-4223932,-4232289,-4251719] : Array ℤ)[s.val % 8]!)
 | 16,63 => ((#[-75601,-56006,-47814,-27787,29125,-27787,-8192,0] : Array ℤ)[s.val / 8]!)+((#[8077197,8068840,8049410,8057170,8048978,8029548,8021191,8001761] : Array ℤ)[s.val % 8]!)
 | 17,16 => ((#[256000,-4096,-4096,-4096,-4096,-4096,-4096,-4096] : Array ℤ)[s.val / 8]!)+((#[-3001740,-2989452,-3001740,-3001740,-3001740,-3001740,-2989452,-2741644] : Array ℤ)[s.val % 8]!)
 | 17,33 => ((#[57344,0,0,6144,6144,0,0,0] : Array ℤ)[s.val / 8]!)
 | 17,50 => ((#[0,0,0,16384,16384,0,0,0] : Array ℤ)[s.val / 8]!)+(2997644:ℤ)
 | 18,17 => ((#[-60556,-37014,-13824,21998,-1536,-13824,-37022,-60212] : Array ℤ)[s.val / 8]!)+((#[-4149322,-4073239,-4103163,-4042270,-4088685,-4103163,-4073001,-4150125] : Array ℤ)[s.val % 8]!)
 | 18,35 => ((#[0,23190,203831,370838,59020,46732,23534,0] : Array ℤ)[s.val / 8]!)+((#[-1386,22952,46962,69110,59250,202380,22386,0] : Array ℤ)[s.val % 8]!)
 | 18,53 => ((#[0,23198,46732,59020,59020,46732,23198,0] : Array ℤ)[s.val / 8]!)+((#[4089339,4113350,4137688,4149976,4149976,4137688,4113112,4090726] : Array ℤ)[s.val % 8]!)
 | 19,18 => ((#[206336,-4608,-4608,-4608,-4608,-4608,-4608,-4608] : Array ℤ)[s.val / 8]!)+((#[-2817932,-3028876,-3028876,-3028876,-3028876,-3028876,-3028876,-2817932] : Array ℤ)[s.val % 8]!)
 | 19,37 => ((#[4608,0,0,0,0,0,0,0] : Array ℤ)[s.val / 8]!)+((#[32768,0,0,0,0,0,0,0] : Array ℤ)[s.val % 8]!)
 | 19,56 => ((#[0,0,8192,0,0,0,0,0] : Array ℤ)[s.val / 8]!)+(3024268:ℤ)
 | 20,19 => ((#[-100352,-51200,-18432,0,-2048,-18432,-51200,-95947] : Array ℤ)[s.val / 8]!)+((#[-4238608,-4148321,-4156688,-4140304,-4083393,-4156688,-4147509,-4234203] : Array ℤ)[s.val % 8]!)
 | 20,39 => ((#[-3478,44747,77515,306284,93899,77515,44747,0] : Array ℤ)[s.val / 8]!)+((#[-4405,44747,167452,306284,93899,77515,45559,0] : Array ℤ)[s.val % 8]!)
 | 21,20 => ((#[-117082,-71583,-24170,406,406,-24170,-67930,-117082] : Array ℤ)[s.val / 8]!)+((#[-3821346,-3749532,-3719810,-3703858,-3703858,-3728434,-3772883,-3821346] : Array ℤ)[s.val % 8]!)
 | 21,41 => ((#[-3478,45499,92912,117488,117488,92912,43760,0] : Array ℤ)[s.val / 8]!)+((#[3700786,3749074,3797299,3821875,3821875,3797299,3748836,3704387] : Array ℤ)[s.val % 8]!)
 | 21,62 => ((#[-3478,43935,92912,117488,194879,92912,45674,0] : Array ℤ)[s.val / 8]!)+((#[-3601,44624,93486,118062,118062,93486,44862,0] : Array ℤ)[s.val % 8]!)
 | 22,21 => ((#[0,-10240,0,-10240,-10240,0,-10240,0] : Array ℤ)[s.val / 8]!)+((#[-3426700,-3436940,-3393932,-3436940,-3436940,-3426700,-3436507,-3426700] : Array ℤ)[s.val % 8]!)
 | 22,43 => ((#[0,10240,0,20048,10240,0,10240,0] : Array ℤ)[s.val / 8]!)+((#[0,9808,0,10240,10240,0,10240,0] : Array ℤ)[s.val % 8]!)
 | 23,22 => ((#[0,0,-22528,-30720,-30720,-22528,0,-22528] : Array ℤ)[s.val / 8]!)+((#[-2964876,-2936204,-2964876,-2973068,-2973068,-2964876,-2942348,-2964876] : Array ℤ)[s.val % 8]!)
 | 23,45 => ((#[22528,0,32768,30720,30720,32768,0,0] : Array ℤ)[s.val / 8]!)+((#[-53248,-75776,-43008,-45056,-45056,-53248,-75776,0] : Array ℤ)[s.val % 8]!)
 | 25,24 => ((#[0,-20480,-40960,-36864,-57344,-40960,-20480,0] : Array ℤ)[s.val / 8]!)+((#[-3220876,-3241356,-3261836,-3282316,-3282316,-3261836,-3241356,-3220876] : Array ℤ)[s.val % 8]!)
 | 25,49 => ((#[0,20480,40960,81488,36864,40960,64486,0] : Array ℤ)[s.val / 8]!)+((#[0,20480,40960,81488,81488,40960,20480,0] : Array ℤ)[s.val % 8]!)
 | 26,25 => ((#[-3450252,-3450252,-3450252,-3462540,-3462540,-3421147,-3462540,-3450252] : Array ℤ)[s.val / 8]!)+((#[0,-12288,28672,-12288,-12288,28672,-11238,0] : Array ℤ)[s.val % 8]!)
 | 26,51 => ((#[0,12906,0,24144,24144,0,0,0] : Array ℤ)[s.val / 8]!)+((#[0,11238,0,12288,12288,0,12288,0] : Array ℤ)[s.val % 8]!)
 | 27,26 => ((#[8943607,8925175,8906743,8851447,8854925,8910221,8928653,8947085] : Array ℤ)[s.val / 8]!)+((#[-12573795,-12592227,-12610659,-12614367,-12623922,-12605490,-12591751,-12573319] : Array ℤ)[s.val % 8]!)
 | 27,53 => ((#[-8947085,-8928653,-8873357,-8713487,-8851447,-8835935,-8925175,-8943607] : Array ℤ)[s.val / 8]!)+((#[-476,17956,31695,230349,230234,108154,18432,0] : Array ℤ)[s.val % 8]!)
 | 28,27 => ((#[-4352592,-4361402,-4349598,-4264014,-4262275,-4348671,-4361402,-4349114] : Array ℤ)[s.val / 8]!)+((#[0,-9499,-21787,-58651,-58889,4526,-9737,1862] : Array ℤ)[s.val % 8]!)
 | 28,55 => ((#[4349114,4361402,4504277,4336383,4337310,4349598,4361402,4352592] : Array ℤ)[s.val / 8]!)+((#[-1862,9737,46601,58889,58651,46363,9499,0] : Array ℤ)[s.val % 8]!)
 | 29,28 => ((#[0,2048,-26624,-55296,-55296,-26624,2048,0] : Array ℤ)[s.val / 8]!)+((#[-2993548,-2991500,-3016076,-3048844,-3048844,-3020172,-2991500,-2993548] : Array ℤ)[s.val % 8]!)
 | 29,57 => ((#[0,-2048,32768,55296,55296,26624,-2048,0] : Array ℤ)[s.val / 8]!)+((#[0,-2048,26624,55296,55296,26624,-2048,0] : Array ℤ)[s.val % 8]!)
 | 31,30 => ((#[0,-30720,-53248,-83968,-83968,-53248,-30720,-8192] : Array ℤ)[s.val / 8]!)+((#[-2958732,-2989452,-3011980,-3042700,-3042700,-3007884,-2989452,-2966924] : Array ℤ)[s.val % 8]!)
 | 31,61 => ((#[8192,30720,53248,83968,83968,53248,30720,0] : Array ℤ)[s.val / 8]!)+((#[8192,30720,53248,83968,83968,53248,30720,0] : Array ℤ)[s.val % 8]!)
 | 32,31 => ((#[0,-16384,-28538,-44922,16971,-48565,-60720,-75118] : Array ℤ)[s.val / 8]!)+((#[0,12495,26553,10169,30513,46897,60956,75436] : Array ℤ)[s.val % 8]!)
 | 32,63 => ((#[75118,60720,48565,32181,44922,28538,16384,0] : Array ℤ)[s.val / 8]!)+((#[-75436,-60956,-46897,-26553,-10169,-26553,-12495,0] : Array ℤ)[s.val % 8]!)
 | _,_ => 0
def credit (d:ℕ)(i s:Cell) : ℤ := match d,i.val with
 | 10,9 => match s.val with
   | 14 | 49 | 54 => -891
   | _ => 0
 | 10,19 => match s.val with
   | 47 => -891
   | _ => 0
 | 10,39 => match s.val with
   | 15 => 891
   | _ => 0
 | 10,49 => match s.val with
   | 3 => 891
   | _ => 0
 | 12,11 => match s.val with
   | 40 => 368
   | 47 => 1488
   | 58 => 1680
   | 61 => 2160
   | _ => 0
 | 12,35 => match s.val with
   | 15 => -5602
   | 48 => -222
   | 55 => -3122
   | 57 => -3586
   | 62 => -3584
   | _ => 0
 | 13,51 => match s.val with
   | 3 | 59 => 4538
   | _ => 0
 | 14,13 => match s.val with
   | 14 | 49 | 54 => -3540
   | _ => 0
 | 14,27 => match s.val with
   | 6 => -3540
   | 8 => -1616
   | 15 => -4746
   | 48 => -2272
   | 55 => -5402
   | 57 => -3478
   | 62 => -4438
   | _ => 0
 | 14,41 => match s.val with
   | 6 => -3540
   | 8 => -1616
   | 15 => -4746
   | 48 => -2272
   | 55 => -5402
   | 57 => -3478
   | 62 => -4438
   | _ => 0
 | 14,55 => match s.val with
   | 6 => -3540
   | 8 => -1616
   | 15 => -4746
   | 48 => -2272
   | 55 => -5402
   | 57 => -3478
   | 62 => -4438
   | _ => 0
 | 15,14 => match s.val with
   | 9 => 4538
   | 14 => 998
   | 49 => 960
   | 59 => 215
   | 60 => 1357
   | 61 => 483
   | _ => 0
 | 15,44 => match s.val with
   | 1 => 5350
   | 5 => 82
   | 6 => 3578
   | 8 => 2300
   | 16 | 40 => 1228
   | 23 | 47 => 3076
   | 48 => 3540
   | 58 => 2076
   | 61 => 3560
   | _ => 0
 | 16,15 => match s.val with
   | 24 | 32 | 59 | 60 => 4538
   | 49 => 960
   | _ => 0
 | 16,31 => match s.val with
   | 1 => 960
   | 5 | 16 => 3578
   | 6 => 4080
   | 47 => 3579
   | _ => 0
 | 16,63 => match s.val with
   | 6 => 5388
   | 40 | 61 => 3578
   | 48 => 458
   | _ => 0
 | 18,17 => match s.val with
   | 5 => 2
   | 16 | 40 => 5
   | 58 => 4
   | 61 => 346
   | _ => 0
 | 18,35 => match s.val with
   | 15 => 1902
   | 48 => -466
   | 55 => 8
   | 57 => -802
   | _ => 0
 | 18,53 => match s.val with
   | 1 => 808
   | 8 => -2243
   | 15 => -770
   | 48 => -5
   | 55 => 470
   | 57 => -808
   | _ => 0
 | 20,19 => match s.val with
   | 47 => 891
   | _ => 0
 | 20,39 => match s.val with
   | 15 => 891
   | 48 => 869
   | 62 => 812
   | _ => 0
 | 21,41 => match s.val with
   | 6 => 1772
   | 8 => -1435
   | 15 => 370
   | 48 => -1278
   | 55 => 527
   | 57 => -2680
   | 62 => -908
   | _ => 0
 | 21,62 => match s.val with
   | 1 => 4452
   | 6 => 2680
   | 8 => 1402
   | 15 => 71
   | 23 | 47 => 2178
   | 48 => 903
   | 58 => 2182
   | 61 => 2524
   | _ => 0
 | 22,21 => match s.val with
   | 9 | 14 | 49 | 54 => -4537
   | _ => 0
 | 22,43 => match s.val with
   | 9 | 24 | 31 => 4538
   | 14 => 380
   | _ => 0
 | 25,49 => match s.val with
   | 3 => 3647
   | 4 | 59 | 60 => 4538
   | _ => 0
 | 26,25 => match s.val with
   | 14 => -3540
   | 49 | 54 => -3920
   | _ => 0
 | 26,51 => match s.val with
   | 9 | 24 | 31 | 32 | 39 => 4538
   | 14 => 998
   | _ => 0
 | 27,26 => match s.val with
   | 9 => 4542
   | 14 => 998
   | 49 => 964
   | 61 => 483
   | _ => 0
 | 27,53 => match s.val with
   | 1 | 8 => 4542
   | 6 => 3578
   | 48 => 3544
   | _ => 0
 | 28,27 => match s.val with
   | 6 => 1772
   | 8 => -1435
   | 15 => -1369
   | 48 => 461
   | 55 => 527
   | 57 => -2680
   | 62 => -908
   | _ => 0
 | 28,55 => match s.val with
   | 6 => 1772
   | 8 => -1435
   | 15 => -1369
   | 48 => 461
   | 55 => 527
   | 57 => -2680
   | 62 => -908
   | _ => 0
 | 32,31 => match s.val with
   | 1 => 4888
   | 2 => 3096
   | 8 => 2797
   | 16 => 1
   | 23 | 40 | 58 => 3579
   | 48 => 4037
   | 61 => 500000
   | _ => 0
 | 32,63 => match s.val with
   | 2 => 500000
   | 5 | 16 | 23 | 47 => 4887
   | 8 => 4106
   | 40 => 1309
   | 48 | 58 => 4888
   | 61 => 1792
   | _ => 0
 | _,_ => 0
def owners (d:ℕ) : List Cell := match d with
 | 10 => [9,19,39,49]
 | 12 => [11,35]
 | 13 => [12,25,38,51]
 | 14 => [13,27,41,55]
 | 15 => [14,44]
 | 16 => [15,31,63]
 | 17 => [16,33,50]
 | 18 => [17,35,53]
 | 19 => [18,37,56]
 | 20 => [19,39]
 | 21 => [20,41,62]
 | 22 => [21,43]
 | 23 => [22,45]
 | 25 => [24,49]
 | 26 => [25,51]
 | 27 => [26,53]
 | 28 => [27,55]
 | 29 => [28,57]
 | 31 => [30,61]
 | 32 => [31,63]
 | _ => []
def rx (d:ℕ) : ℤ := match d with
 | 12 | 16 | 20 => -7
 | _ => 0
def ry (d:ℕ) : ℤ := match d with
 | 12 | 20 => -7
 | 16 => 7
 | _ => 0
def rate (d:ℕ) : ℤ := match d with
 | 10 | 12 => 1024
 | 14 | 18 => 1536
 | 15 | 16 | 20 => 2048
 | 22 => 2560
 | 13 | 21 | 26 | 28 => 3072
 | 17 | 32 => 4096
 | 19 | 27 => 4608
 | 25 => 5120
 | 23 => 5632
 | 29 => 7168
 | 31 => 7680
 | _ => 0
theorem originals : ∀d∈short,(owners d).Nodup ∧ (owners d).toFinset=free d ∧
  rx d=(∑i∈anchors d,Del8.x (assigned i)) ∧ ry d=(∑i∈anchors d,Del8.y (assigned i)) ∧
  rate d=256*(d.totient:ℤ) := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.TwoNeighbors
open Del8 (Cell Board)
def energy (r sl off z:ℤ):ℤ:=r*z^2-sl*(z-off)
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.TwoNeighbors
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.LongParity
open Del8 (Cell Board)
def long : List ℕ := [1,2,3,4,5,6,7,8,9,11,24,30]
def charge (d:ℕ):ℤ := if (Del8.labels d).card%2=1 then 512*(d.totient:ℤ) - (if d=9 then 57 else 0) else 0
theorem zeroFees {d:ℕ}(hd:d∈long) (i s:Cell) : credit d i s=0 := by
 simp [long] at hd
 rcases hd with h|h|h|h|h|h|h|h|h|h|h|h <;> subst d <;> rfl
theorem zeroWork {d:ℕ}(hd:d∈long)(ne:d≠9) (i s:Cell) : wage d i s=0 := by
 simp [long] at hd
 rcases hd with h|h|h|h|h|h|h|h|h|h|h|h <;> subst d <;> first | rfl | contradiction
theorem ninthWorkers : free 9=Del8.labels 9 := by decide +kernel
theorem ninthWage : ∀i s:Cell,i∈free 9 → wage 9 i s=57*Del8.y s := by decide +kernel
theorem signedWages (q:Board){d:ℕ}(hd:d∈long):
 (∑i:Cell,onlyFree wage d i (q i))=if d=9 then 57*(∑i∈Del8.labels d,Del8.y (q i)) else 0 := by
 rw [onlyFreeTotal]
 by_cases e:d=9
 · subst d
   rw [← ninthWorkers,mul_sum]
   exact sum_congr rfl fun i hi=>ninthWage i _ hi
 · simp [if_neg e,zeroWork hd e]
theorem unpaid (q:Board){d:ℕ}(hd:d∈long): (∑i:Cell,onlyFree credit d i (q i))=0 := by
 simp only [onlyFreeTotal,zeroFees hd,sum_const_zero]
theorem parityNonzero (S:Finset Cell)(coord:Cell→ℤ)(repr:Cell→ℤ)(h:∀i,coord i=2*repr i-7)
 (odd:S.card%2=1): (∑i∈S,coord i)≠0 := by
 have ident : (∑i∈S,coord i)=2*(∑i∈S,repr i)-7*(S.card:ℤ) := by
  simp only [h,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring
 intro e
 omega
theorem quadratic (v:ℤ)(h:v≠0): 1 ≤ v^2 ∧ 1479 ≤ 1536*v^2+57*v := by
 rcases lt_or_gt_of_ne h with neg|pos
 · have a:v ≤  -1:=by omega
   have p : 0 ≤ (v+1)*(v-1):=mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
   have b : 0 ≤ v*(v+1):=mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
   constructor <;> nlinarith
 · have a:1 ≤ v:=by omega
   have p:0 ≤ (v+1)*(v-1):=mul_nonneg (by omega) (by omega)
   constructor <;> nlinarith
theorem individual (q:Board){d:ℕ}(hd:d∈long) : charge d  ≤  invoice (onlyFree wage) (onlyFree credit) q d := by
 let S:=Del8.labels d
 let X:ℤ:=∑i∈S,Del8.x (q i)
 let Y:ℤ:=∑i∈S,Del8.y (q i)
 have form : invoice (onlyFree wage) (onlyFree credit) q d =
  256*(d.totient:ℤ)*(X^2+Y^2) + (if d=9 then 57*Y else 0) := by
  simp only [invoice,Del8.bank,unpaid q hd,signedWages q hd,sub_zero,Del8.scatter,X,Y,S]
  ring
 rw [form]
 have hφ:0 ≤ (d.totient:ℤ):=by positivity
 by_cases odd:S.card%2=1
 · have xx:=parityNonzero S (fun i=>Del8.x (q i)) (fun i=>(↑((q i).val/8):ℤ)) (fun _=>rfl) odd
   have yy:=parityNonzero S (fun i=>Del8.y (q i)) (fun i=>(↑((q i).val%8):ℤ)) (fun _=>rfl) odd
   have hx:=quadratic X xx
   have hy:=quadratic Y yy
   simp only [charge,show (Del8.labels d).card%2=1 from odd,if_true]
   by_cases nine:d=9
   · subst d
     have phi:Nat.totient 9=6:=by decide
     norm_num [phi]
     nlinarith only [hx.1,hy.2]
   · simp only [if_neg nine,sub_zero,add_zero]
     have a:0 ≤ (d.totient:ℤ)*(X^2+Y^2-2):=mul_nonneg hφ (by linarith [hx.1,hy.1])
     nlinarith
 · have other:d≠9:=by
     intro eq
     subst d
     have canon:(Del8.labels 9).card%2=1:=by decide +kernel
     exact odd canon
   simp only [charge,show ¬(Del8.labels d).card%2=1 from odd,if_false,if_neg other,add_zero]
   positivity
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.LongParity
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.LongBoundary
open Del8 (Cell Board)
open TwoNeighbors (energy)
def slope (d:ℕ) : ℤ := if d=9 then -57 else 0
def anchor (d:ℕ)(v:Cell→ℤ) : ℤ := ∑i∈anchors d,v (assigned i)
def center (q:Board)(d:ℕ)(v:Cell→ℤ):ℤ := ∑i∈Del8.labels d,v (q i)
def rt (d:ℕ):ℤ := 256*(d.totient:ℤ)
theorem twoCoordinates (q:Board) {d:ℕ} (long:d∈LongParity.long) :
 invoice (onlyFree wage) (onlyFree credit) q d =
  energy (rt d) 0 (anchor d Del8.x) (center q d Del8.x)+
  energy (rt d) (slope d) (anchor d Del8.y) (center q d Del8.y) := by
 simp only [invoice,Del8.bank,LongParity.unpaid q long,LongParity.signedWages q long,sub_zero]
 unfold Del8.scatter energy rt center slope
 by_cases h:d=9
 · subst d
   have b:anchor 9 Del8.y=0 := by decide +kernel
   simp [b] <;> ring
 · simp only [if_neg h]
   ring
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.LongBoundary
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal
open Del8 (Cell Board)
def billEntries (d:ℕ) : List Cell→List Cell→ℤ
 | i::us,s::ts=>wage d i s-credit d i s+billEntries d us ts
 | _,_=>0
def printedCost (d:ℕ) (seats:List Cell) : ℤ :=
 rate d*((rx d+(seats.map Del8.x).sum)^2+(ry d+(seats.map Del8.y).sum)^2)+billEntries d (owners d) seats
theorem mapSumToFinset (F:List Cell) (v:Cell→ℤ)(nd:F.Nodup): (F.map v).sum=∑i∈F.toFinset,v i := by
 induction F with
 | nil => simp
 | cons i us ih =>
   have h:=List.nodup_cons.mp nd
   simp [List.toFinset_cons,Finset.sum_insert, h.1, ih h.2]
theorem entriesOnRealChairs (d:ℕ)(L:List Cell)(q:Board):
 billEntries d L (L.map q) = (L.map fun i=>wage d i (q i)-credit d i (q i)).sum := by
 induction L with
 | nil=>rfl
 | cons i L ih=>simp [billEntries,ih]
theorem printedCorrect (d:ℕ)(hd:d∈short)(q:Board)(pin:realPins q):
 printedCost d ((owners d).map q)=invoice (onlyFree wage) (onlyFree credit) q d := by
 rcases originals d hd with ⟨nd,own,X,Y,K⟩
 let A:Slip:=⟨free d,q⟩
 have follow:follows q A:=fun _ _=>rfl
 have actual:=trueAmount q pin wage credit d A (fun _ h=>h) follow
 rw [← actual]
 unfold printedCost amount
 rw [X,Y,K,entriesOnRealChairs]
 simp only [List.map_map,mapSumToFinset _ _ nd,own,Function.comp_apply,A]
def choices (m:Array ℕ)(i:Cell):List Cell :=
 (List.finRange 64).filter (fun s=>(m[i.val]!).testBit s.val)
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.PhysicalPayroll
open Del8 (Cell Board Wage)
open LiteralDelacorteSalary (memberDivs allMass)
def rawPay (w : Wage) (d : ℕ) (i s : Cell) : ℤ := if i∈corners then 0 else w d i s
theorem gatedExact (w: Wage) : onlyFree w = LiteralDelacorteSalary.gated (rawPay w) := by
 funext d i s
 by_cases h : d∣i.val+1 <;> by_cases c : i∈corners <;>
 simp [onlyFree,free,Del8.labels,LiteralDelacorteSalary.gated,rawPay,h,c]
def book (w c:Wage) (i s:Cell) : ℤ :=
 let base := (allMass[i.val]! : ℤ)*(Del8.x s^2+Del8.y s^2)
 if i∈corners then base else base+((memberDivs i).map (fun d=>w d i s)).sum-((memberDivs i).map (fun d=>c d i s)).sum
theorem fromNumberedScore (w c:Wage)(i s:Cell) :
 Del8.prize 256 (onlyFree w) i s - (∑d∈DS,onlyFree c d i s) = book w c i s := by
 rw [gatedExact,gatedExact,LiteralDelacorteSalary.trueCost]
 unfold LiteralDelacorteSalary.payoff LiteralDelacorteSalary.gated
 change _ - (∑ d∈Icc 1 (32:ℕ), if d ∣ i.val + 1 then rawPay c d i s else 0) = _
 rw [←sum_filter,←(LiteralDelacorteSalary.exactMembers i).2,List.sum_toFinset _ (LiteralDelacorteSalary.exactMembers i).1]
 by_cases h:i∈corners <;> simp [rawPay,book,h]
theorem trueLoss (a r:Cell→ℤ)(i s:Cell) :
 loss (onlyFree wage) (onlyFree credit) a r i s = a i+r s-book wage credit i s := by
 have b:=fromNumberedScore wage credit i s
 dsimp [loss]
 omega
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.PhysicalPayroll
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.PhysicalPayroll
open Del8 (Cell Board)
def salaries : Array (Array ℤ) := #[#[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1194392,-2850188,-2846648,-2850188,-2850187,-2850188,-2849688,-2850188,-2850187,-2850188,-2850188,-2850188,6472704,-2850188,-2846648,-2850187,-2847918,-2850188,6974464,-2850188,-2853766,466944,362496,586752,2290007,32768,414720,449536,2045963,32768,6053809,32768,1016400,1474445,284672,32768,7275520,183296,1205840,3447180,4051932,32768,-2853266,535552,6477624,3534220,462848,32768,8881152,32768,550912,1701453,9400073],#[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1189854,-2850188,-2850188,-2854726,-2854725,-2850188,-2854728,-2850188,-2854725,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2854727,-2852456,-2850188,6974464,-2850188,-2858304,466944,362496,586752,2285469,32768,414720,449536,2040999,32768,6049271,32768,1011862,1469907,284672,32768,7275520,183296,1201302,3447180,4047394,32768,-2857804,535552,6473086,3534220,462848,32768,8881152,32768,550912,1696915,9395535],#[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1189854,-2850188,-2850188,-2854726,-2854725,-2850188,-2854728,-2850188,-2854725,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2854727,-2852456,-2850188,6974464,-2850188,-2858304,466944,362496,586752,2285469,32768,414720,449536,2036609,32768,6049271,32768,1011862,1469907,284672,32768,7275520,183296,1201302,3447180,4047394,32768,-2857804,535552,6473086,3534220,462848,32768,8881152,32768,550912,1696915,9395535],#[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1189854,-2850188,-2850188,-2854726,-2854725,-2850188,-2854728,-2850188,-2854725,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2854727,-2852456,-2850188,6974464,-2850188,-2858304,466944,362496,586752,2285469,32768,414720,449536,2036609,32768,6049271,32768,1011862,1469907,284672,32768,7275520,183296,1201302,3447180,4047394,32768,-2857804,535552,6473086,3534220,462848,32768,8881152,32768,550912,1696915,9395535],#[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1189854,-2850188,-2850188,-2854726,-2854725,-2850188,-2854728,-2850188,-2854725,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2854727,-2852456,-2850188,6974464,-2850188,-2858304,466944,362496,586752,5141489,32768,414720,449536,2036609,32768,6049271,32768,1011862,1469907,284672,32768,7275520,183296,1201302,3447180,4047394,32768,-2857804,535552,6473086,3534220,462848,32768,8881152,32768,550912,1696915,9395535],#[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1189854,-2850188,-2850188,-2854726,-2854725,-2850188,-2854728,-2850188,-2854725,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2854727,-4290,-2850188,6974464,-2850188,-2858304,466944,362496,586752,5141489,32768,414720,449536,4884775,32768,8902227,32768,1011862,4318073,284672,32768,7275520,183296,1201302,3447180,4047394,32768,-7514,535552,9321252,3534220,462848,32768,8881152,32768,550912,4549443,9395535],#[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1189854,-2850188,-2846489,-2854726,-2854725,-2850188,-2854728,-2850188,-2854725,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2854727,5346,-2850188,6974464,-2850188,-2858304,466944,362496,586752,5141489,32768,414720,449536,4894411,32768,8902227,32768,1011862,4318073,284672,32768,7275520,183296,1201302,3447180,4047394,32768,-7514,535552,9321252,3534220,462848,32768,8881152,32768,550912,4549443,9395535],#[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1189854,-2850188,-2846489,-2854726,-2854725,-2850188,-2854728,-2850188,-2854725,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2854727,5346,-2850188,6974464,-2850188,-2858304,466944,362496,586752,5141489,32768,414720,449536,4894411,32768,8902227,32768,1011862,4318073,284672,32768,7275520,183296,1201302,3447180,4047394,32768,-7514,535552,9321252,3534220,462848,32768,8881152,32768,550912,4549443,9395535],#[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1189854,-2850188,-2850188,-2854726,-2854725,-2850188,-2854728,-2850188,-2854725,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2854727,-2852456,-2850188,6974464,-2850188,-2858304,466944,362496,586752,5143727,32768,414720,449536,2036609,32768,6049271,32768,1011862,1469907,284672,32768,7275520,183296,1201302,3447180,4047394,32768,-2857804,535552,6473086,3534220,462848,32768,8881152,32768,550912,1696915,9395535],#[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1189854,-2850188,-1304072,-2854726,-2854725,-2850188,-2854728,-2850188,-2854725,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-1312089,-4290,-2850188,6974464,-2850188,-2858304,466944,362496,586752,5143727,32768,414720,449536,4884775,32768,8899561,32768,1011862,4318073,284672,32768,7275520,183296,1201302,3447180,4047394,32768,-5276,535552,9321252,3534220,462848,32768,8881152,32768,550912,4552935,9395535],#[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1189854,-2850188,-2850188,-2854726,-2854725,-2850188,-2854728,-2850188,-2854725,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2854727,-2852456,-2850188,6974464,-2850188,-2858304,466944,362496,586752,5143271,32768,414720,449536,2036609,32768,6049271,32768,1011862,1469907,284672,32768,7275520,183296,1201302,3447180,4047394,32768,-2857804,535552,6473086,3534220,462848,32768,8881152,32768,550912,1696915,9395535],#[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1189892,-2850188,-2850188,-2851027,-2854687,-2850188,-2854690,-2850188,-2854687,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2851028,-2852418,-2850188,6974464,-2850188,-2858266,466944,362496,586752,5143271,32768,414720,449536,2036647,32768,8900915,32768,1011900,1469945,284672,32768,7275520,183296,1201340,3447180,4047432,32768,-9638,535552,6473124,3534220,462848,32768,8881152,32768,550912,4547661,9395573],#[32768,114688,140288,249856,155648,484352,183296,509952,397483,612352,164864,1193553,-2850188,-1312140,-2851027,-1309621,-2850188,-2851029,-2850188,-2851026,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2851028,-2848757,-2850188,6974464,-2850188,-2854605,466944,362496,586752,5143271,32768,414720,449536,2040308,32768,8907073,32768,1015561,1473606,284672,32768,7275520,183296,1205001,3447180,4051093,32768,-9638,535552,6476785,3534220,462848,32768,8881152,32768,550912,4547661,9399234],#[32768,114688,140288,249856,155648,484352,183296,509952,397483,612352,164864,1193553,-2850188,-1312140,-2851027,-1309621,-2850188,-2851029,-2850188,-2851026,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2851028,-2166,-2850188,6974464,-2850188,-2854605,466944,362496,586752,5143271,32768,414720,449536,4886899,32768,8907073,32768,1015561,4320197,284672,32768,7275520,183296,1205001,3447180,4051093,32768,-9638,535552,9323376,3534220,462848,32768,8881152,32768,550912,4547661,9399234],#[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1189854,-2850188,-2850188,-2854726,-2854725,-2850188,-2854728,-2850188,-2854725,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2854727,-2852456,-2850188,6974464,-2850188,-2858304,466944,362496,586752,5143271,32768,414720,449536,2036609,32768,6049271,32768,1011862,1469907,284672,32768,7275520,183296,1201302,3447180,4047394,32768,-2857804,535552,6473086,3534220,462848,32768,8881152,32768,550912,1696915,9395535],#[32768,114688,140288,249856,155648,484352,183296,509952,397597,612352,164864,1189854,-2850188,-2846489,-2850029,-2854725,-2850188,-2854728,-2850188,-2854725,-2850188,-2850188,-2850188,6472704,-2850188,-2850188,-2854727,-2852456,-2850188,6974464,-2850188,-2858304,466944,362496,586752,5143271,32768,414720,449536,2036609,32768,8899143,32768,1011862,1469907,284672,32768,7275520,183296,1201302,3447180,4047394,32768,-7058,535552,6473086,3534220,462848,32768,8881152,32768,550912,4545081,9395535]]
def rents : Array (Array ℤ) := #[#[0,2844970,1923504,1538048,1538048,1923504,2846208,0,2845752,1538048,890880,602112,602112,890880,1539098,2851482,1923504,890880,360448,131072,131072,360448,890880,1923504,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1923504,890880,360448,131072,131072,360448,890880,1923504,2847990,1541526,890880,602112,602112,890880,1542576,2853720,0,2853264,1923504,1538048,1538048,1923504,2853264,0],#[0,2848166,1928042,1538048,1538048,1928042,2850746,0,2850290,1538048,890880,602112,602112,890880,1542638,2856020,1928042,890880,360448,131072,131072,360448,890880,1928042,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1928042,890880,360448,131072,131072,360448,890880,1928042,2852528,1545104,890880,602112,602112,890880,1547114,2858258,0,2857802,1928042,1538048,1538048,1928042,2857802,0],#[0,2848166,1928042,1538048,1538048,1928042,2850746,0,2850290,1538048,890880,602112,602112,890880,1542638,2856020,1928042,890880,360448,131072,131072,360448,890880,1928042,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1928042,890880,360448,131072,131072,360448,890880,1928042,2852528,1545104,890880,602112,602112,890880,1547114,2858258,0,2857802,1928042,1538048,1538048,1928042,2857802,0],#[0,2848166,1928042,1538048,1538048,1928042,2850746,0,2850290,1538048,890880,602112,602112,890880,1542638,2856020,1928042,890880,360448,131072,131072,360448,890880,1928042,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1928042,890880,360448,131072,131072,360448,890880,1928042,2852528,1545104,890880,602112,602112,890880,1547114,2858258,0,2857802,1928042,1538048,1538048,1928042,2857802,0],#[0,2848166,1928042,1538048,1538048,1928042,2850746,0,2850290,1538048,890880,602112,602112,890880,1542638,0,1928042,890880,360448,131072,131072,360448,890880,1928042,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1928042,890880,360448,131072,131072,360448,890880,1928042,2852528,1545104,890880,602112,602112,890880,1547114,2858258,0,2857802,1928042,1538048,1538048,1928042,2857802,0],#[0,0,1928042,1538048,1538048,1928042,2580,0,0,1538048,890880,602112,602112,890880,1542638,0,1928042,890880,360448,131072,131072,360448,890880,1928042,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1928042,890880,360448,131072,131072,360448,890880,1928042,0,1545104,890880,602112,602112,890880,1547114,5302,0,9636,1928042,1538048,1538048,1928042,9636,0],#[0,0,1928042,1538048,1538048,1928042,2580,0,0,1538048,890880,602112,602112,890880,1538939,0,1928042,890880,360448,131072,131072,360448,890880,1928042,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1928042,890880,360448,131072,131072,360448,890880,1928042,0,1545104,890880,602112,602112,890880,1547114,5302,0,0,1928042,1538048,1538048,1928042,0,0],#[0,0,1928042,1538048,1538048,1928042,2580,0,0,1538048,890880,602112,602112,890880,1538939,0,1928042,890880,360448,131072,131072,360448,890880,1928042,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1928042,890880,360448,131072,131072,360448,890880,1928042,0,1545104,890880,602112,602112,890880,1547114,5302,0,0,1928042,1538048,1538048,1928042,0,0],#[0,2848166,1928042,1538048,1538048,1928042,2850746,0,2850290,1538048,890880,602112,602112,890880,1542638,2856020,1928042,890880,360448,131072,131072,360448,890880,1928042,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1928042,890880,360448,131072,131072,360448,890880,1928042,2852528,1545104,890880,602112,602112,890880,1547114,0,0,2857802,1928042,1538048,1538048,1928042,2857802,0],#[0,0,1928042,1538048,1538048,1928042,2580,0,0,1538048,890880,602112,602112,890880,0,0,1928042,890880,360448,131072,131072,360448,890880,1928042,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1928042,890880,360448,131072,131072,360448,890880,1928042,0,1545104,890880,602112,602112,890880,0,0,0,9636,1928042,1538048,1538048,1928042,9636,0],#[0,2848166,1928042,1538048,1538048,1928042,2850746,0,2850290,1538048,890880,602112,602112,890880,1542638,2856020,1928042,890880,360448,131072,131072,360448,890880,1928042,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1928042,890880,360448,131072,131072,360448,890880,1928042,2852528,1545104,890880,602112,602112,890880,1547114,2858258,0,0,1928042,1538048,1538048,1928042,2857802,0],#[0,0,1928004,1538048,1538048,1928004,0,0,2850252,1538048,890880,602112,602112,890880,1538939,2855982,1928004,890880,360448,131072,131072,360448,890880,1928004,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1928004,890880,360448,131072,131072,360448,890880,1928004,2852490,1545066,890880,602112,602112,890880,1543415,2858220,0,0,1928004,1538048,1538048,1928004,6158,0],#[0,0,1924343,1538048,1538048,1924343,0,0,2846591,0,890880,602112,602112,890880,1538939,2852321,1924343,890880,360448,131072,131072,360448,890880,1924343,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1924343,890880,360448,131072,131072,360448,890880,1924343,2848829,0,890880,602112,602112,890880,1543415,2854559,0,0,1924343,1538048,1538048,1924343,0,0],#[0,0,1924343,1538048,1538048,1924343,0,0,0,0,890880,602112,602112,890880,1538939,5730,1924343,890880,360448,131072,131072,360448,890880,1924343,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1924343,890880,360448,131072,131072,360448,890880,1924343,2238,0,890880,602112,602112,890880,1543415,7968,0,0,1924343,1538048,1538048,1924343,0,0],#[0,2848166,1928042,1538048,1538048,1928042,2850746,0,2850290,1538048,890880,602112,602112,890880,1542638,2856020,1928042,890880,360448,131072,131072,360448,890880,1928042,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1928042,890880,360448,131072,131072,360448,890880,1928042,2852528,1545104,890880,602112,602112,890880,1547114,2858258,0,2857802,1928042,1538048,1538048,1928042,0,0],#[0,0,1928042,1538048,1538048,1928042,0,0,2850290,1538048,890880,602112,602112,890880,1538939,2856020,1928042,890880,360448,131072,131072,360448,890880,1928042,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1928042,890880,360448,131072,131072,360448,890880,1928042,2852528,1545104,890880,602112,602112,890880,1542417,2858258,0,7930,1928042,1538048,1538048,1928042,0,0]]
def totals : Array ℤ := #[98004186,97992876,97988486,97988486,97988486,97988486,97988486,97988486,97988486,97987488,97988486,97988486,97988372,97988372,97988486,97988486]
def a (j:ℕ)(i:Cell):ℤ := (salaries[j]!)[i.val]!
def r (j:ℕ)(s:Cell):ℤ := (rents[j]!)[s.val]!
def fee (j:ℕ)(i s:Cell):ℤ := a j i+r j s-book wage credit i s
theorem feeExact (j:ℕ)(i s:Cell) : fee j i s = loss (onlyFree wage) (onlyFree credit) (a j) (r j) i s := (trueLoss _ _ _ _).symm
theorem totalProof : ∀j:Fin 16, (∑i:Cell,a j i)+(∑s:Cell,r j s)=totals[j.val]! := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.PhysicalPayroll
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalFinitePage
open Del8 (Cell Board)
open LongBoundary (anchor rt slope)
abbrev Menu := Cell→List Cell
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalFinitePage
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.RealChairScreen
open Del8 (Cell Board)
abbrev Menu := OriginalFinitePage.Menu
abbrev Pair := Cell×Cell
def physical (T:List Pair) (q:Board):Prop := ∀e∈T,q e.1=e.2
def compat (A B:List Pair):Bool := A.all fun a => B.all fun b=>
 decide ((a.1=b.1 ↔ a.2=b.2) ∧ ((a.1,b.1)∈TwentyFourCanonicalOriginalRows.edges → a.2<b.2) ∧ ((b.1,a.1)∈TwentyFourCanonicalOriginalRows.edges → b.2<a.2))
theorem compatibleOfBoard (q:Board)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (A B:List Pair)(pa:physical A q)(pb:physical B q):compat A B=true := by
 apply List.all_eq_true.mpr
 intro a ha
 apply List.all_eq_true.mpr
 intro b hb
 apply decide_eq_true
 rw [←pa _ ha,←pb _ hb]
 exact ⟨q.injective.eq_iff.symm,fun h=>ord _ h,fun h=>ord _ h⟩
theorem zipBoard (q:Board)(F:List Cell):
 F.zip (F.map q)= F.map (fun i=>(i,q i)) := by
 induction F with
 | nil=>rfl
 | cons i t ih=>simp [ih]
theorem truePrintedTuple (q:Board)(F:List Cell):physical (F.zip (F.map q)) q := by
 rw [zipBoard]
 intro e he
 obtain ⟨i,hi,rfl⟩:=List.mem_map.mp he
 rfl
def scan (D:Menu)(ok:List Cell→Bool): List Cell→List Cell→Bool
 | [],rev=>ok rev.reverse
 | i::us,rev=>(D i).all fun s=>scan D ok us (s::rev)
theorem scanTrue (D:Menu)(ok:List Cell→Bool)(q:Board)(fit:∀i,q i∈D i)(L:List Cell):
 ∀prev,scan D ok L prev=true → ok (prev.reverse++L.map q)=true := by
 induction L with
 | nil=>intro p h;simpa [scan] using h
 | cons i us ih=>
  intro p h
  have K:=List.all_eq_true.mp h (q i) (fit i)
  simpa [List.reverse_cons,List.append_assoc] using ih (q i::p) K
def forwardName(i:Cell):Nat:=match i.val with
 | 0=>36 | 36=>40 | 40=>42 | 42=>46 | 46=>52 | 52=>58 | 58=>60 | 6=>48 | 31=>63 | _=>64
theorem physicalForwardName:∀a b:Cell,forwardName a=b.val ↔ (a,b)∈TwentyFourCanonicalOriginalRows.edges:=by decide +kernel
def together(a b:Pair):Bool:=decide ((a.1=b.1 ↔ a.2=b.2) ∧ (forwardName a.1=b.1.val → a.2<b.2) ∧ (forwardName b.1=a.1.val → b.2<a.2))
theorem trueTogether(q:Board)(o:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(i:Cell)(b:Pair)(isReal:q b.1=b.2):
 together (i,q i) b=true:=by
 apply decide_eq_true
 change (i=b.1 ↔ q i=b.2) ∧ (forwardName i=b.1.val → q i<b.2) ∧ (forwardName b.1=i.val → b.2<q i)
 rw [←isReal]
 exact ⟨q.injective.eq_iff.symm,fun h=>o (i,b.1) ((physicalForwardName _ _).mp h),fun h=>o (b.1,i) ((physicalForwardName _ _).mp h)⟩
def pricedPrefix (D:Menu)(pred:List Cell→Bool):List Cell→List Pair→Bool
 | [],rev=>pred (rev.reverse.map Prod.snd)
 | i::us,rev=>(D i).all fun s=> !(rev.all fun a=>together (i,s) a) || pricedPrefix D pred us ((i,s)::rev)
theorem truePricedPrefix(D:Menu)(pred:List Cell→Bool)(q:Board)(fit:∀i,q i∈D i)
 (o:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(L:List Cell):
 ∀rev,physical rev q → pricedPrefix D pred L rev=true → pred ((rev.reverse.map Prod.snd)++L.map q)=true:=by
 induction L with
 | nil => intro p hp h;simpa [pricedPrefix] using h
 | cons i us ih =>
   intro p hp h
   have now:=List.all_eq_true.mp h (q i) (fit i)
   have test:(p.all fun a=>together (i,q i) a)=true:=List.all_eq_true.mpr (fun b hb=>trueTogether q o i b (hp _ hb))
   simp only [test,Bool.not_true,Bool.false_or] at now
   have rest:physical ((i,q i)::p) q:=by
     intro a ha
     rcases List.mem_cons.mp ha with e|e
     · subst a;rfl
     · exact hp a e
   simpa [List.reverse_cons,List.append_assoc] using ih ((i,q i)::p) rest now
def physicalBookTest(D:Menu)(d:ℕ)(pred:List Cell→Bool):Bool:=pricedPrefix D pred (owners d) []
theorem physicalBookSound(D:Menu)(d:ℕ)(pred:List Cell→Bool)(q:Board)(fit:∀i,q i∈D i)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(tab:physicalBookTest D d pred=true):pred ((owners d).map q)=true:=by
 simpa using truePricedPrefix D pred q fit ord (owners d) [] (by simp [physical]) tab
theorem oneEdge (q:Board) (high:137618≤OriginalGridArithmetic.original q)
 (j:ℕ)(i:Cell)(extra:ℕ→Cell→Cell→ℤ)(floor:ℕ→ℤ)
 (paid:∀d∈DS,floor d+extra d i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q d)
 (allDebits:∀h,0≤PhysicalPayroll.fee j h (q h)) :
 PhysicalPayroll.fee j i (q i)+(∑d∈DS,extra d i (q i)) ≤
 (∑h:Cell,PhysicalPayroll.a j h)+(∑s:Cell,PhysicalPayroll.r j s)-(∑d∈DS,floor d)-1024*137618 := by
 have E:=exactPhysicalBudget (onlyFree wage) (onlyFree credit) (PhysicalPayroll.a j) (PhysicalPayroll.r j) q
 simp only [←PhysicalPayroll.feeExact] at E
 have V: (∑d∈DS,(floor d+extra d i (q i))) ≤ ∑d∈DS,invoice (onlyFree wage) (onlyFree credit) q d := sum_le_sum paid
 rw [sum_add_distrib] at V
 have R : PhysicalPayroll.fee j i (q i) ≤ ∑h:Cell,PhysicalPayroll.fee j h (q h) :=
  single_le_sum (f:=fun h=>PhysicalPayroll.fee j h (q h)) (fun h _=>allDebits h) (mem_univ i)
 omega
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.RealChairScreen
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows
open Del8 (Cell Board)
structure Row where
  seat : Cell
  x : ℤ
  y : ℤ
  net : ℤ
  bonus : ℤ
deriving DecidableEq, Repr, Inhabited
def real (E:ℕ→Cell→Cell→ℤ)(d:ℕ)(i s:Cell):Row :=
 ⟨s,Del8.x s,Del8.y s,wage d i s-credit d i s,E d i s⟩
def premium (L:List Row) : ℤ := L.foldr (fun r z=>max r.bonus z) 0
theorem premZero (L:List Row) : 0≤premium L := by
 induction L with
 | nil=>rfl
 | cons a t ih=>exact ih.trans (le_max_right _ _)
theorem premOne (L:List Row)(r:Row)(h:r∈L) : r.bonus≤premium L := by
 induction L with
 | nil=>simp at h
 | cons a t ih=>
  rcases List.mem_cons.mp h with e|e
  · subst r; exact le_max_left _ _
  · exact (ih e).trans (le_max_right _ _)
def permitted (d:ℕ)(L:List Row):Bool :=
 decide ((L.map Row.seat).Nodup) && (if d=16 then decide ((L[1]!).seat<(L[2]!).seat)
 else if d=32 then decide ((L[0]!).seat<(L[1]!).seat) else true)
def afford (d:ℕ)(cut:ℤ)(L:List Row):Bool := decide
 (cut+premium L ≤ rate d*((rx d+(L.map Row.x).sum)^2 + (ry d+(L.map Row.y).sum)^2)+(L.map Row.net).sum)
def scan (d:ℕ)(cut:ℤ)(T:Cell→List Row):List Cell→List Row→Bool
 | [],rev=> !permitted d rev.reverse || afford d cut rev.reverse
 | i::us,rev=>(T i).all fun p=>scan d cut T us (p::rev)
theorem premiumLast (L:List Row)(p:Row):premium (L++[p])=max p.bonus (premium L):=by
 induction L with
 | nil => rfl
 | cons t ts ih =>
   change max t.bonus (premium (ts++[p]))=max p.bonus (max t.bonus (premium ts))
   rw [ih,max_left_comm]
def onePass (d:ℕ)(cut r:ℤ)(T:Cell→List Row): List Cell→List Row→ℤ→ℤ→ℤ→ℤ→Bool
 | [],rev,x,y,net,bonus=> !permitted d rev.reverse || decide (cut+bonus≤r*(x^2+y^2)+net)
 | i::us,rev,x,y,net,bonus=> (T i).all fun p=>onePass d cut r T us (p::rev) (x+p.x) (y+p.y) (net+p.net) (max p.bonus bonus)
theorem onePassCorrect(d:ℕ)(cut:ℤ)(T:Cell→List Row)(U:List Cell):∀ rev,
 onePass d cut (rate d) T U rev (rx d+(rev.reverse.map Row.x).sum) (ry d+(rev.reverse.map Row.y).sum) (rev.reverse.map Row.net).sum (premium rev.reverse) = scan d cut T U rev:=by
 induction U with
 | nil=>intro rev; rfl
 | cons i us ih=>
   intro rev
   simp only [onePass,scan]
   apply congrArg (fun f:Row→Bool=>(T i).all f)
   funext p
   simpa only [List.reverse_cons,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,premiumLast,add_assoc] using ih (p::rev)
theorem paysFromSingleRead(d:ℕ)(cut:ℤ)(T:Cell→List Row)
    (h:onePass d cut (rate d) T (owners d) [] (rx d) (ry d) 0 0=true):scan d cut T (owners d) []=true:=by
 rw [←onePassCorrect]
 simpa only [List.reverse_nil,List.map_nil,List.sum_nil,add_zero,premium,List.foldr_nil] using h
theorem scanActual (d:ℕ)(cut:ℤ)(T:Cell→List Row)(p:Cell→Row)(h:∀i∈(owners d),p i∈T i)
 (U:List Cell)(sub:∀i∈U,i∈owners d) :
 ∀rev,scan d cut T U rev=true → (!permitted d (rev.reverse++U.map p) || afford d cut (rev.reverse++U.map p))=true := by
 induction U with
 | nil=>intro rev c;simpa [scan] using c
 | cons i us ih=>
  intro rev c
  have K:=List.all_eq_true.mp c (p i) (h i (sub _ (.head _)))
  simpa [List.reverse_cons,List.append_assoc] using ih (fun z hz=>sub z (.tail _ hz)) (p i::rev) K
theorem ordered (E:ℕ→Cell→Cell→ℤ)(d:ℕ)(hd:d∈short)(q:Board)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2) :
 permitted d ((owners d).map fun i=>real E d i (q i))=true := by
 have nd := (originals d hd).1.map q.injective
 have t : q 31 < q 63 := ord (31,63) (by decide)
 unfold permitted
 simp only [Bool.and_eq_true]
 refine ⟨?_,?_⟩
 · apply decide_eq_true
   simpa [List.map_map,Function.comp_def,real] using nd
 · by_cases u:d=16
   · subst d; simpa [owners,real] using t
   · by_cases v:d=32
     · subst d; simpa [owners,real] using t
     · simp [u,v]
theorem finance (E:ℕ→Cell→Cell→ℤ)(d:ℕ)(hd:d∈short)(q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (T:Cell→List Row)(cut:ℤ)(mem:∀i∈owners d,real E d i (q i)∈T i)
 (off:∀i,i∉owners d → E d i (q i)=0)
 (tab:scan d cut T (owners d) []=true) :
 ∀i,cut+E d i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q d := by
 let L := (owners d).map (fun i=>real E d i (q i))
 have order : permitted d L=true := ordered E d hd q ord
 have K:=scanActual d cut T _ mem _ (fun _ z=>z) [] tab
 simp only [List.reverse_nil,List.nil_append] at K
 change (!permitted d L || afford d cut L)=true at K
 simp only [order,Bool.not_true,Bool.false_or] at K
 have V:=of_decide_eq_true K
 have eq : rate d*((rx d+(L.map Row.x).sum)^2 + (ry d+(L.map Row.y).sum)^2)+(L.map Row.net).sum =
       invoice (onlyFree wage) (onlyFree credit) q d := by
  rw [← printedCorrect d hd q pin]
  simp [L,printedCost,List.map_map,Function.comp_def,real,entriesOnRealChairs]
 change cut+premium L ≤ _ at V
 rw [eq] at V
 intro i
 apply le_trans _ V
 apply add_le_add_right
 by_cases hi:i∈owners d
 · exact premOne L _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
 · rw [off i hi]
   exact premZero L
theorem repeatedPrefixPays(d:ℕ)(cut r:ℤ)(T:Cell→List Row)(us:List Cell):
  ∀rev:List Row,¬(rev.map Row.seat).Nodup → ∀x y net bonus:ℤ,onePass d cut r T us rev x y net bonus=true:=by
 induction us with
 | nil =>
   intro rev bad x y net bonus
   simp [onePass,permitted,List.map_reverse,bad]
 | cons i us ih =>
   intro rev bad x y net bonus
   apply List.all_eq_true.mpr
   intro p hp
   apply ih
   intro distinct
   apply bad
   exact (List.nodup_cons.mp distinct).2
def injectionPass(d:ℕ)(cut r:ℤ)(T:Cell→List Row): List Cell→List Row→ℤ→ℤ→ℤ→ℤ→Bool
 | [],rev,x,y,net,bonus=> !permitted d rev.reverse || decide (cut+bonus≤r*(x^2+y^2)+net)
 | i::us,rev,x,y,net,bonus=> (T i).all fun p=>
    if p.seat∈rev.map Row.seat then true else
    injectionPass d cut r T us (p::rev) (x+p.x) (y+p.y) (net+p.net) (max p.bonus bonus)
theorem injectionCorrect(d:ℕ)(cut r:ℤ)(T:Cell→List Row)(us:List Cell):∀rev x y net bonus,
 injectionPass d cut r T us rev x y net bonus=onePass d cut r T us rev x y net bonus:=by
 induction us with
 | nil => intro rev x y net bonus;rfl
 | cons i us ih =>
   intro rev x y net bonus
   simp only [injectionPass,onePass]
   apply congrArg (fun f:Row→Bool=>(T i).all f)
   funext p
   by_cases here:p.seat∈rev.map Row.seat
   · rw [if_pos here]
     symm
     apply repeatedPrefixPays
     intro nd
     exact (List.nodup_cons.mp nd).1 here
   · rw [if_neg here]
     apply ih
theorem paysFromInjections(d:ℕ)(cut:ℤ)(T:Cell→List Row)
    (h:injectionPass d cut (rate d) T (owners d) [] (rx d) (ry d) 0 0=true):scan d cut T (owners d) []=true:=by
 apply paysFromSingleRead
 rwa [←injectionCorrect]
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows
end
section
open Finset
namespace OriginalGridTwentyFourEightTwentyTwo
open OriginalGridDisjointPhysicalMenus
def tight : Array ℕ := #[202899456,26543503441920,66125924401152,6795266437158912,6821809940600832,1758165828521584152,2318210313230336,1758165828521584152,16961350949551104,1747960161588232728,6821809940600832,2594215222373777440,6821809940600832,1747960161588232728,4342175383962075708,4324019696052535296,6821809940600832,2594215222373842980,6821809940600832,2594214122862149632,4323598035499155516,1747960161588232728,6821809940600832,72057594037927936,28783572718593024,1747960161588232728,2612792570836763172,4792111478498951490,17000933370510336,9223372036854775808,17000933370510336,2774640682445406566,1758165828521584152,16961350949551104,1747960161588232728,4792111478498951232,470810624,16961350949551104,1758165828521584152,4792111478498951168,18186502144,4792111478498951490,52479131648,4342175383962075708,7386326700872794470,16961350949551104,121064390656,128,6821809940598784,4323597479284113468,1758165828521584152,4342175383962075708,258234908672,4792111478498951490,1758165828521584152,4792111478498951490,1758165828521584152,16961350949551104,9036611190784,1,26594437496832,1746344164074863640,7386326700872794470,7386326700872794468]
end OriginalGridTwentyFourEightTwentyTwo
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook10
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 9 => [⟨3,-7,-1,0,0⟩,⟨4,-7,1,0,0⟩,⟨9,-5,-5,0,0⟩,⟨14,-5,5,891,0⟩,⟨24,-1,-7,0,0⟩,⟨31,-1,7,0,4096⟩,⟨32,1,-7,0,0⟩,⟨39,1,7,0,0⟩,⟨49,5,-5,891,0⟩,⟨54,5,5,891,4987⟩,⟨59,7,-1,0,3205⟩,⟨60,7,1,0,3205⟩]
 | 19 => [⟨23,-3,7,0,0⟩,⟨47,3,7,891,0⟩,⟨58,7,-3,0,0⟩,⟨61,7,3,0,0⟩]
 | 39 => [⟨15,-5,7,-891,0⟩,⟨48,5,-7,0,0⟩,⟨55,5,7,0,0⟩,⟨57,7,-5,0,0⟩,⟨62,7,5,0,0⟩]
 | 49 => [⟨2,-7,-3,0,0⟩,⟨3,-7,-1,-891,0⟩,⟨4,-7,1,0,0⟩,⟨5,-7,3,0,0⟩,⟨16,-3,-7,0,0⟩,⟨23,-3,7,0,4987⟩,⟨40,3,-7,0,0⟩,⟨47,3,7,0,4096⟩,⟨58,7,-3,0,8192⟩,⟨59,7,-1,0,4096⟩,⟨60,7,1,0,4096⟩,⟨61,7,3,0,8192⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 10 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 10,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 10 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 10 (0:ℤ) entries (owners 10) []=true := paysFromInjections 10 (0:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(0:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 10 := by
 apply finance (fun _=>delta) 10 (by decide) q pin ord _ (0:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook10
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook12
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 11 => [⟨5,-7,3,-1496,13788⟩,⟨23,-3,7,-184,0⟩,⟨40,3,-7,-184,13788⟩,⟨47,3,7,-184,0⟩,⟨58,7,-3,-184,0⟩,⟨61,7,3,-184,0⟩]
 | 35 => [⟨6,-7,5,-1336,10126⟩,⟨15,-5,7,4922,0⟩,⟨48,5,-7,902,12364⟩,⟨55,5,7,4922,0⟩,⟨57,7,-5,4922,0⟩,⟨62,7,5,5720,798⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 12 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 12,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 12 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 12 (39554:ℤ) entries (owners 12) []=true := paysFromInjections 12 (39554:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(39554:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 12 := by
 apply finance (fun _=>delta) 12 (by decide) q pin ord _ (39554:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook12
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook13
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 12 => [⟨11,-5,-1,-2993548,12288⟩,⟨12,-5,1,-2993548,12288⟩,⟨18,-3,-3,-3005836,0⟩,⟨19,-3,-1,-3005836,0⟩,⟨20,-3,1,-3005836,0⟩,⟨21,-3,3,-3005836,0⟩,⟨25,-1,-5,-2993548,12288⟩,⟨26,-1,-3,-3005836,0⟩,⟨29,-1,3,-3005836,0⟩,⟨30,-1,5,-3005836,0⟩,⟨33,1,-5,-2993548,12288⟩,⟨34,1,-3,-3005836,0⟩,⟨37,1,3,-3005836,0⟩,⟨38,1,5,-3005836,0⟩,⟨42,3,-3,-3005836,0⟩,⟨43,3,-1,-3005836,0⟩,⟨44,3,1,-3005836,0⟩,⟨45,3,3,-3005836,0⟩,⟨51,5,-1,-2993548,12288⟩,⟨52,5,1,-2993548,12288⟩]
 | 25 => [⟨3,-7,-1,0,0⟩,⟨4,-7,1,0,0⟩,⟨9,-5,-5,0,0⟩,⟨14,-5,5,0,0⟩,⟨24,-1,-7,0,0⟩,⟨31,-1,7,0,0⟩,⟨32,1,-7,0,0⟩,⟨39,1,7,0,0⟩,⟨49,5,-5,0,0⟩,⟨54,5,5,0,0⟩,⟨59,7,-1,0,0⟩,⟨60,7,1,0,0⟩]
 | 38 => [⟨3,-7,-1,16384,13788⟩,⟨4,-7,1,16384,13788⟩,⟨9,-5,-5,0,0⟩,⟨10,-5,-3,0,0⟩,⟨13,-5,3,0,0⟩,⟨14,-5,5,0,0⟩,⟨17,-3,-5,0,0⟩,⟨22,-3,5,0,0⟩,⟨24,-1,-7,16384,13788⟩,⟨31,-1,7,16384,13788⟩,⟨32,1,-7,0,0⟩,⟨39,1,7,0,0⟩,⟨41,3,-5,0,0⟩,⟨46,3,5,0,0⟩,⟨49,5,-5,0,0⟩,⟨50,5,-3,0,0⟩,⟨53,5,3,0,0⟩,⟨54,5,5,0,0⟩,⟨59,7,-1,0,0⟩,⟨60,7,1,0,0⟩]
 | 51 => [⟨2,-7,-3,3005836,0⟩,⟨3,-7,-1,3013154,7318⟩,⟨4,-7,1,3005836,0⟩,⟨5,-7,3,3005836,0⟩,⟨9,-5,-5,3005836,0⟩,⟨14,-5,5,3005836,0⟩,⟨16,-3,-7,3005836,0⟩,⟨23,-3,7,3005836,0⟩,⟨24,-1,-7,3005836,0⟩,⟨31,-1,7,3005836,0⟩,⟨32,1,-7,3005836,0⟩,⟨39,1,7,3005836,0⟩,⟨40,3,-7,3005836,0⟩,⟨47,3,7,3005836,0⟩,⟨49,5,-5,3005836,0⟩,⟨54,5,5,3005836,0⟩,⟨58,7,-3,3005836,0⟩,⟨59,7,-1,3013154,7318⟩,⟨60,7,1,3005836,0⟩,⟨61,7,3,3005836,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 13 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook13
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook13
open Del8 (Cell Board)
def reserve (i:Cell):ℤ := if i=12 then -3005836 else if i=51 then 3005836 else 0
theorem costs : ∀ i∈owners 13,∀ s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
  reserve i + delta i s ≤ wage 13 i s-credit 13 i s ∧ 0≤delta i s := by decide +kernel
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(0:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 13 := by
 let F:Finset Cell := (owners 13).toFinset
 have h:∀i∈F, reserve i+delta i (q i)≤wage 13 i (q i)-credit 13 i (q i) ∧ 0≤delta i (q i) := by
  intro i hi
  exact costs i (List.mem_toFinset.mp hi) (q i) (List.mem_filter.mpr ⟨List.mem_finRange _, fit i⟩)
 have b:=sum_le_sum (fun i (hi:i∈F)=>(h i hi).1)
 rw [sum_add_distrib] at b
 have z : (∑i∈F,reserve i)=0 := by decide +kernel
 rw [z,zero_add] at b
 let S:List Cell:=(owners 13).map q
 have P : (0:ℤ) ≤ rate 13*((rx 13+(S.map Del8.x).sum)^2+(ry 13+(S.map Del8.y).sum)^2) := by
  have hn : (0:ℤ) ≤ rate 13 := by decide
  positivity
 have printed := printedCorrect 13 (by decide) q pin
 unfold printedCost at printed
 rw [entriesOnRealChairs, mapSumToFinset _ _ (originals 13 (by decide)).1] at printed
 change rate 13*((rx 13+(S.map Del8.x).sum)^2+(ry 13+(S.map Del8.y).sum)^2) +
    (∑i∈F,(wage 13 i (q i)-credit 13 i (q i))) = _ at printed
 intro i
 by_cases hi:i∈F
 · have v:=single_le_sum (f:=fun i=>delta i (q i)) (fun k (hk:k∈F)=>(h k hk).2) hi
   omega
 · have ni:i∉owners 13 := fun hi2=>hi (List.mem_toFinset.mpr hi2)
   have e:delta i (q i)=0 := by simp [delta,ni]
   have p:0≤∑k∈F,delta k (q k) := sum_nonneg fun k hk=>(h k hk).2
   omega
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook13
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook14
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 13 => [⟨3,-7,-1,-3539340,6800⟩,⟨4,-7,1,-3539340,4134⟩,⟨9,-5,-5,-3539340,0⟩,⟨14,-5,5,-3534750,0⟩,⟨24,-1,-7,-3539340,9380⟩,⟨31,-1,7,-3539340,4790⟩,⟨32,1,-7,-3539340,2010⟩,⟨39,1,7,-3539340,0⟩,⟨49,5,-5,-3532322,2884⟩,⟨54,5,5,-3531272,0⟩,⟨59,7,-1,-3539340,2666⟩,⟨60,7,1,-3539340,0⟩]
 | 27 => [⟨1,-7,-5,681,0⟩,⟨6,-7,5,5271,0⟩,⟨8,-5,-7,681,0⟩,⟨15,-5,7,4615,0⟩,⟨48,5,-7,4815,0⟩,⟨55,5,7,8749,0⟩,⟨57,7,-5,4159,0⟩,⟨62,7,5,6169,0⟩]
 | 41 => [⟨1,-7,-5,-927,0⟩,⟨6,-7,5,3663,0⟩,⟨8,-5,-7,-927,0⟩,⟨15,-5,7,3007,0⟩,⟨48,5,-7,3207,0⟩,⟨55,5,7,7141,0⟩,⟨57,7,-5,2551,0⟩,⟨62,7,5,4561,0⟩]
 | 55 => [⟨1,-7,-5,-927,0⟩,⟨6,-7,5,3663,0⟩,⟨8,-5,-7,-927,0⟩,⟨15,-5,7,3007,0⟩,⟨48,5,-7,3207,0⟩,⟨55,5,7,7141,0⟩,⟨57,7,-5,2551,0⟩,⟨62,7,5,4561,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 14 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 14,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 14 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 14 (-3520813:ℤ) entries (owners 14) []=true := paysFromInjections 14 (-3520813:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(-3520813:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 14 := by
 apply finance (fun _=>delta) 14 (by decide) q pin ord _ (-3520813:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook14
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook15
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 14 => [⟨2,-7,-3,-3692549,979⟩,⟨3,-7,-1,-3700741,979⟩,⟨4,-7,1,-3699599,2463⟩,⟨5,-7,3,-3691407,2463⟩,⟨9,-5,-5,-3697478,0⟩,⟨14,-5,5,-3692888,0⟩,⟨16,-3,-7,-3691838,1462⟩,⟨23,-3,7,-3690788,2100⟩,⟨24,-1,-7,-3700030,1462⟩,⟨31,-1,7,-3698980,3310⟩,⟨32,1,-7,-3700030,1462⟩,⟨39,1,7,-3698980,3310⟩,⟨40,3,-7,-3689462,3838⟩,⟨47,3,7,-3688412,2238⟩,⟨49,5,-5,-3690422,0⟩,⟨54,5,5,-3688412,0⟩,⟨58,7,-3,-3689071,1351⟩,⟨59,7,-1,-3697478,4242⟩,⟨60,7,1,-3697478,3182⟩,⟨61,7,3,-3688412,0⟩]
 | 44 => [⟨1,-7,-5,-874,0⟩,⟨2,-7,-3,11374,3182⟩,⟨5,-7,3,12434,4242⟩,⟨6,-7,5,1136,0⟩,⟨8,-5,-7,1364,2238⟩,⟨15,-5,7,4714,3578⟩,⟨16,-3,-7,13004,3310⟩,⟨23,-3,7,12206,1462⟩,⟨40,3,-7,13004,3310⟩,⟨47,3,7,12206,1462⟩,⟨48,5,-7,3602,0⟩,⟨55,5,7,8192,0⟩,⟨57,7,-5,7954,4352⟩,⟨58,7,-3,12776,2463⟩,⟨61,7,3,12434,979⟩,⟨62,7,5,8192,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 15 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 15,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 15 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 15 (-3681094:ℤ) entries (owners 15) []=true := paysFromInjections 15 (-3681094:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(-3681094:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 15 := by
 apply finance (fun _=>delta) 15 (by decide) q pin ord _ (-3681094:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook15
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook16
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 15 => [⟨16,-3,-7,-3789334,8858⟩,⟨24,-1,-7,-3774277,8357⟩,⟨32,1,-7,-3774277,165⟩,⟨40,3,-7,-3777499,1125⟩,⟨49,5,-5,-3767221,0⟩,⟨58,7,-3,-3777499,0⟩,⟨59,7,-1,-3774277,0⟩,⟨60,7,1,-3774277,8192⟩,⟨61,7,3,-3777499,13788⟩]
 | 31 => [⟨1,-7,-5,-4261201,0⟩,⟨2,-7,-3,-4279671,0⟩,⟨5,-7,3,-4303111,0⟩,⟨6,-7,5,-4311970,0⟩,⟨8,-5,-7,-4232289,9684⟩,⟨15,-5,7,-4307725,4538⟩,⟨16,-3,-7,-4227675,0⟩,⟨23,-3,7,-4299533,0⟩,⟨40,3,-7,-4204070,165⟩,⟨47,3,7,-4283085,8858⟩,⟨48,5,-7,-4184475,13788⟩,⟨55,5,7,-4259911,13788⟩,⟨57,7,-5,-4184640,13788⟩,⟨58,7,-3,-4204070,13788⟩,⟨61,7,3,-4223932,13788⟩]
 | 63 => [⟨2,-7,-3,7973809,13788⟩,⟨5,-7,3,7953947,13788⟩,⟨6,-7,5,7940202,13788⟩,⟨8,-5,-7,8021191,13788⟩,⟨15,-5,7,7945755,13788⟩,⟨16,-3,-7,8029383,13788⟩,⟨23,-3,7,7953947,13788⟩,⟨40,3,-7,8045832,0⟩,⟨47,3,7,7973974,0⟩,⟨48,5,-7,8068547,0⟩,⟨55,5,7,7993569,1125⟩,⟨57,7,-5,8068840,960⟩,⟨58,7,-3,8049410,0⟩,⟨61,7,3,8025970,0⟩,⟨62,7,5,8021191,9519⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 16 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 16,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 16 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 16 (-4538:ℤ) entries (owners 16) []=true := paysFromInjections 16 (-4538:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(-4538:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 16 := by
 apply finance (fun _=>delta) 16 (by decide) q pin ord _ (-4538:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook16
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook17
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 16 => [⟨11,-5,-1,-3005836,0⟩,⟨12,-5,1,-3005836,0⟩,⟨18,-3,-3,-3005836,0⟩,⟨19,-3,-1,-3005836,0⟩,⟨20,-3,1,-3005836,0⟩,⟨21,-3,3,-3005836,0⟩,⟨25,-1,-5,-2993548,12288⟩,⟨26,-1,-3,-3005836,0⟩,⟨29,-1,3,-3005836,0⟩,⟨30,-1,5,-2993548,12288⟩,⟨33,1,-5,-2993548,12288⟩,⟨34,1,-3,-3005836,0⟩,⟨37,1,3,-3005836,0⟩,⟨38,1,5,-2993548,12288⟩,⟨42,3,-3,-3005836,0⟩,⟨43,3,-1,-3005836,0⟩,⟨44,3,1,-3005836,0⟩,⟨45,3,3,-3005836,0⟩,⟨51,5,-1,-3005836,0⟩,⟨52,5,1,-3005836,0⟩]
 | 33 => [⟨10,-5,-3,0,0⟩,⟨11,-5,-1,0,0⟩,⟨12,-5,1,0,0⟩,⟨13,-5,3,0,0⟩,⟨17,-3,-5,0,0⟩,⟨22,-3,5,0,0⟩,⟨25,-1,-5,6144,6144⟩,⟨30,-1,5,6144,6144⟩,⟨33,1,-5,6144,6144⟩,⟨38,1,5,6144,6144⟩,⟨41,3,-5,0,0⟩,⟨46,3,5,0,0⟩,⟨50,5,-3,0,0⟩,⟨51,5,-1,0,0⟩,⟨52,5,1,0,0⟩,⟨53,5,3,0,0⟩]
 | 50 => [⟨3,-7,-1,2997644,0⟩,⟨4,-7,1,2997644,0⟩,⟨9,-5,-5,2997644,0⟩,⟨10,-5,-3,2997644,0⟩,⟨13,-5,3,2997644,0⟩,⟨14,-5,5,2997644,0⟩,⟨17,-3,-5,2997644,0⟩,⟨22,-3,5,2997644,0⟩,⟨24,-1,-7,3014028,13788⟩,⟨31,-1,7,3014028,13788⟩,⟨32,1,-7,3014028,13788⟩,⟨39,1,7,3014028,13788⟩,⟨41,3,-5,2997644,0⟩,⟨46,3,5,2997644,0⟩,⟨49,5,-5,2997644,0⟩,⟨50,5,-3,2997644,0⟩,⟨53,5,3,2997644,0⟩,⟨54,5,5,2997644,0⟩,⟨59,7,-1,2997644,0⟩,⟨60,7,1,2997644,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 17 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook17
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook17
open Del8 (Cell Board)
def reserve (i:Cell):ℤ := match i.val with
 | 16 => -3005836
 | 33 => 0
 | 50 => 2997644
 | _ => 0
theorem costs : ∀ i∈owners 17,∀ s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
  reserve i + delta i s ≤ wage 17 i s-credit 17 i s ∧ 0≤delta i s := by decide +kernel
theorem bill (q:Board)(pin:realPins q)
 (_ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(0:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 17 := by
 let F:Finset Cell := (owners 17).toFinset
 have h:∀i∈F, reserve i+delta i (q i)≤wage 17 i (q i)-credit 17 i (q i) ∧ 0≤delta i (q i) := by
  intro i hi
  exact costs i (List.mem_toFinset.mp hi) (q i) (List.mem_filter.mpr ⟨List.mem_finRange _, fit i⟩)
 have b:=sum_le_sum (fun i (hi:i∈F)=>(h i hi).1)
 rw [sum_add_distrib] at b
 have z : (∑i∈F,reserve i)=(-8192:ℤ) := by decide +kernel
 rw [z] at b
 let S:List Cell:=(owners 17).map q
 have oddX : rx 17+(S.map Del8.x).sum≠0 := by
  simp [S,owners,rx,Del8.x]
  omega
 have oddY : ry 17+(S.map Del8.y).sum≠0 := by
  simp [S,owners,ry,Del8.y]
  omega
 have PX:=(LongParity.quadratic _ oddX).1
 have PY:=(LongParity.quadratic _ oddY).1
 have P : (8192:ℤ) ≤ rate 17*((rx 17+(S.map Del8.x).sum)^2+(ry 17+(S.map Del8.y).sum)^2) := by
  rw [show rate 17=(4096:ℤ) by decide]
  omega
 have printed := printedCorrect 17 (by decide) q pin
 unfold printedCost at printed
 rw [entriesOnRealChairs, mapSumToFinset _ _ (originals 17 (by decide)).1] at printed
 change rate 17*((rx 17+(S.map Del8.x).sum)^2+(ry 17+(S.map Del8.y).sum)^2) +
    (∑i∈F,(wage 17 i (q i)-credit 17 i (q i))) = _ at printed
 intro i
 by_cases hi:i∈F
 · have v:=single_le_sum (f:=fun i=>delta i (q i)) (fun k (hk:k∈F)=>(h k hk).2) hi
   omega
 · have ni:i∉owners 17 := fun hi2=>hi (List.mem_toFinset.mpr hi2)
   have e:delta i (q i)=0 := by simp [delta,ni]
   have p:0≤∑k∈F,delta k (q k) := sum_nonneg fun k hk=>(h k hk).2
   omega
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook17
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook18
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 17 => [⟨2,-7,-3,-4163719,2⟩,⟨5,-7,3,-4163721,0⟩,⟨16,-3,-7,-4163151,0⟩,⟨23,-3,7,-4163949,0⟩,⟨40,3,-7,-4163151,0⟩,⟨47,3,7,-4163949,0⟩,⟨58,7,-3,-4163379,342⟩,⟨61,7,3,-4163721,0⟩]
 | 35 => [⟨6,-7,5,22386,0⟩,⟨15,-5,7,21288,0⟩,⟨48,5,-7,22614,0⟩,⟨55,5,7,23526,0⟩,⟨57,7,-5,23754,0⟩,⟨62,7,5,22386,0⟩]
 | 53 => [⟨1,-7,-5,4112542,0⟩,⟨6,-7,5,4113112,0⟩,⟨8,-5,-7,4114780,0⟩,⟨15,-5,7,4114694,13788⟩,⟨48,5,-7,4112542,0⟩,⟨55,5,7,4113454,0⟩,⟨57,7,-5,4114158,11668⟩,⟨62,7,5,4113112,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 18 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 18,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 18 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 18 (-5:ℤ) entries (owners 18) []=true := paysFromInjections 18 (-5:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(-5:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 18 := by
 apply finance (fun _=>delta) 18 (by decide) q pin ord _ (-5:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook18
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook19
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 18 => [⟨11,-5,-1,-3033484,0⟩,⟨12,-5,1,-3033484,0⟩,⟨18,-3,-3,-3033484,0⟩,⟨19,-3,-1,-3033484,0⟩,⟨20,-3,1,-3033484,0⟩,⟨21,-3,3,-3033484,0⟩,⟨25,-1,-5,-3033484,0⟩,⟨26,-1,-3,-3033484,0⟩,⟨29,-1,3,-3033484,0⟩,⟨30,-1,5,-3033484,0⟩,⟨33,1,-5,-3033484,0⟩,⟨34,1,-3,-3033484,0⟩,⟨37,1,3,-3033484,0⟩,⟨38,1,5,-3033484,0⟩,⟨42,3,-3,-3033484,0⟩,⟨43,3,-1,-3033484,0⟩,⟨44,3,1,-3033484,0⟩,⟨45,3,3,-3033484,0⟩,⟨51,5,-1,-3033484,0⟩,⟨52,5,1,-3033484,0⟩]
 | 37 => [⟨10,-5,-3,0,0⟩,⟨11,-5,-1,0,0⟩,⟨12,-5,1,0,0⟩,⟨13,-5,3,0,0⟩,⟨17,-3,-5,0,0⟩,⟨22,-3,5,0,0⟩,⟨25,-1,-5,0,0⟩,⟨30,-1,5,0,0⟩,⟨33,1,-5,0,0⟩,⟨38,1,5,0,0⟩,⟨41,3,-5,0,0⟩,⟨46,3,5,0,0⟩,⟨50,5,-3,0,0⟩,⟨51,5,-1,0,0⟩,⟨52,5,1,0,0⟩,⟨53,5,3,0,0⟩]
 | 56 => [⟨3,-7,-1,3024268,0⟩,⟨4,-7,1,3024268,0⟩,⟨9,-5,-5,3024268,0⟩,⟨10,-5,-3,3024268,0⟩,⟨13,-5,3,3024268,0⟩,⟨14,-5,5,3024268,0⟩,⟨17,-3,-5,3032460,8192⟩,⟨22,-3,5,3032460,8192⟩,⟨24,-1,-7,3024268,0⟩,⟨31,-1,7,3024268,0⟩,⟨32,1,-7,3024268,0⟩,⟨39,1,7,3024268,0⟩,⟨41,3,-5,3024268,0⟩,⟨46,3,5,3024268,0⟩,⟨49,5,-5,3024268,0⟩,⟨50,5,-3,3024268,0⟩,⟨53,5,3,3024268,0⟩,⟨54,5,5,3024268,0⟩,⟨59,7,-1,3024268,0⟩,⟨60,7,1,3024268,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 19 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook19
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook19
open Del8 (Cell Board)
def reserve (i:Cell):ℤ := match i.val with
 | 18 => -3033484
 | 37 => 0
 | 56 => 3024268
 | _ => 0
theorem costs : ∀ i∈owners 19,∀ s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
  reserve i + delta i s ≤ wage 19 i s-credit 19 i s ∧ 0≤delta i s := by decide +kernel
theorem bill (q:Board)(pin:realPins q)
 (_ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(0:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 19 := by
 let F:Finset Cell := (owners 19).toFinset
 have h:∀i∈F, reserve i+delta i (q i)≤wage 19 i (q i)-credit 19 i (q i) ∧ 0≤delta i (q i) := by
  intro i hi
  exact costs i (List.mem_toFinset.mp hi) (q i) (List.mem_filter.mpr ⟨List.mem_finRange _, fit i⟩)
 have b:=sum_le_sum (fun i (hi:i∈F)=>(h i hi).1)
 rw [sum_add_distrib] at b
 have z : (∑i∈F,reserve i)=(-9216:ℤ) := by decide +kernel
 rw [z] at b
 let S:List Cell:=(owners 19).map q
 have oddX : rx 19+(S.map Del8.x).sum≠0 := by
  simp [S,owners,rx,Del8.x]
  omega
 have oddY : ry 19+(S.map Del8.y).sum≠0 := by
  simp [S,owners,ry,Del8.y]
  omega
 have PX:=(LongParity.quadratic _ oddX).1
 have PY:=(LongParity.quadratic _ oddY).1
 have P : (9216:ℤ) ≤ rate 19*((rx 19+(S.map Del8.x).sum)^2+(ry 19+(S.map Del8.y).sum)^2) := by
  rw [show rate 19=(4608:ℤ) by decide]
  omega
 have printed := printedCorrect 19 (by decide) q pin
 unfold printedCost at printed
 rw [entriesOnRealChairs, mapSumToFinset _ _ (originals 19 (by decide)).1] at printed
 change rate 19*((rx 19+(S.map Del8.x).sum)^2+(ry 19+(S.map Del8.y).sum)^2) +
    (∑i∈F,(wage 19 i (q i)-credit 19 i (q i))) = _ at printed
 intro i
 by_cases hi:i∈F
 · have v:=single_le_sum (f:=fun i=>delta i (q i)) (fun k (hk:k∈F)=>(h k hk).2) hi
   omega
 · have ni:i∉owners 19 := fun hi2=>hi (List.mem_toFinset.mpr hi2)
   have e:delta i (q i)=0 := by simp [delta,ni]
   have p:0≤∑k∈F,delta k (q k) := sum_nonneg fun k hk=>(h k hk).2
   omega
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook19
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook20
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 19 => [⟨23,-3,7,-4252635,891⟩,⟨47,3,7,-4253526,0⟩,⟨58,7,-3,-4252635,0⟩,⟨61,7,3,-4252635,0⟩]
 | 39 => [⟨15,-5,7,43856,0⟩,⟨48,5,-7,39473,13788⟩,⟨55,5,7,44747,891⟩,⟨57,7,-5,44747,0⟩,⟨62,7,5,44747,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 20 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 20,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 20 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 20 (-4139147:ℤ) entries (owners 20) []=true := paysFromInjections 20 (-4139147:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(-4139147:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 20 := by
 apply finance (fun _=>delta) 20 (by decide) q pin ord _ (-4139147:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook20
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook21
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 20 => [⟨2,-7,-3,-3836892,8966⟩,⟨3,-7,-1,-3820940,342⟩,⟨4,-7,1,-3820940,342⟩,⟨5,-7,3,-3845516,342⟩,⟨16,-3,-7,-3845516,0⟩,⟨23,-3,7,-3845516,0⟩,⟨24,-1,-7,-3820940,0⟩,⟨31,-1,7,-3820940,0⟩,⟨32,1,-7,-3820940,0⟩,⟨39,1,7,-3820940,0⟩,⟨40,3,-7,-3845516,0⟩,⟨47,3,7,-3845516,0⟩,⟨58,7,-3,-3836892,8624⟩,⟨59,7,-1,-3820940,0⟩,⟨60,7,1,-3820940,0⟩,⟨61,7,3,-3845516,0⟩]
 | 41 => [⟨1,-7,-5,3745596,1772⟩,⟨6,-7,5,3743586,0⟩,⟨8,-5,-7,3747720,3136⟩,⟨15,-5,7,3749516,0⟩,⟨48,5,-7,3745824,3050⟩,⟨55,5,7,3747620,342⟩,⟨57,7,-5,3751754,0⟩,⟨62,7,5,3749744,0⟩]
 | 62 => [⟨1,-7,-5,36694,0⟩,⟨2,-7,-3,90008,13788⟩,⟨5,-7,3,90008,13788⟩,⟨6,-7,5,38704,0⟩,⟨8,-5,-7,38932,0⟩,⟨15,-5,7,43864,3136⟩,⟨16,-3,-7,89311,13788⟩,⟨23,-3,7,90734,13788⟩,⟨40,3,-7,89311,13788⟩,⟨47,3,7,90734,13788⟩,⟨48,5,-7,41170,342⟩,⟨55,5,7,45674,3050⟩,⟨57,7,-5,44624,1772⟩,⟨58,7,-3,91304,13788⟩,⟨61,7,3,90962,13788⟩,⟨62,7,5,44862,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 21 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 21,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 21 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 21 (-1772:ℤ) entries (owners 21) []=true := paysFromInjections 21 (-1772:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(-1772:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 21 := by
 apply finance (fun _=>delta) 21 (by decide) q pin ord _ (-1772:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook21
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook22
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 21 => [⟨3,-7,-1,-3436940,0⟩,⟨4,-7,1,-3436940,0⟩,⟨9,-5,-5,-3442643,4537⟩,⟨14,-5,5,-3442210,4538⟩,⟨24,-1,-7,-3436940,0⟩,⟨31,-1,7,-3436940,0⟩,⟨32,1,-7,-3436940,0⟩,⟨39,1,7,-3436940,0⟩,⟨49,5,-5,-3442643,4157⟩,⟨54,5,5,-3442210,0⟩,⟨59,7,-1,-3436940,0⟩,⟨60,7,1,-3436940,0⟩]
 | 43 => [⟨2,-7,-3,0,0⟩,⟨3,-7,-1,10240,0⟩,⟨4,-7,1,10240,0⟩,⟨5,-7,3,0,0⟩,⟨9,-5,-5,15510,0⟩,⟨14,-5,5,20100,4157⟩,⟨16,-3,-7,0,0⟩,⟨23,-3,7,0,0⟩,⟨24,-1,-7,15510,5270⟩,⟨31,-1,7,15510,5270⟩,⟨32,1,-7,10240,0⟩,⟨39,1,7,10240,0⟩,⟨40,3,-7,0,0⟩,⟨47,3,7,0,0⟩,⟨49,5,-5,20048,4538⟩,⟨54,5,5,20480,4537⟩,⟨58,7,-3,0,0⟩,⟨59,7,-1,10240,0⟩,⟨60,7,1,10240,0⟩,⟨61,7,3,0,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 22 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 22,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 22 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 22 (-3426700:ℤ) entries (owners 22) []=true := paysFromInjections 22 (-3426700:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(-3426700:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 22 := by
 apply finance (fun _=>delta) 22 (by decide) q pin ord _ (-3426700:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook22
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook23
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 22 => [⟨11,-5,-1,-2973068,0⟩,⟨12,-5,1,-2973068,0⟩,⟨18,-3,-3,-2987404,0⟩,⟨19,-3,-1,-2995596,0⟩,⟨20,-3,1,-2995596,0⟩,⟨21,-3,3,-2987404,10240⟩,⟨25,-1,-5,-2966924,6144⟩,⟨26,-1,-3,-2995596,0⟩,⟨29,-1,3,-2995596,0⟩,⟨30,-1,5,-2973068,0⟩,⟨33,1,-5,-2966924,6144⟩,⟨34,1,-3,-2995596,0⟩,⟨37,1,3,-2995596,0⟩,⟨38,1,5,-2973068,0⟩,⟨42,3,-3,-2987404,0⟩,⟨43,3,-1,-2995596,0⟩,⟨44,3,1,-2995596,0⟩,⟨45,3,3,-2987404,10240⟩,⟨51,5,-1,-2973068,0⟩,⟨52,5,1,-2973068,0⟩]
 | 45 => [⟨10,-5,-3,-43008,10240⟩,⟨11,-5,-1,-45056,0⟩,⟨12,-5,1,-45056,0⟩,⟨13,-5,3,-53248,0⟩,⟨17,-3,-5,-43008,10240⟩,⟨22,-3,5,-43008,10240⟩,⟨25,-1,-5,-45056,0⟩,⟨30,-1,5,-45056,0⟩,⟨33,1,-5,-45056,0⟩,⟨38,1,5,-45056,0⟩,⟨41,3,-5,-43008,10240⟩,⟨46,3,5,-43008,10240⟩,⟨50,5,-3,-43008,10240⟩,⟨51,5,-1,-45056,0⟩,⟨52,5,1,-45056,0⟩,⟨53,5,3,-53248,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 23 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 23,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 23 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 23 (-3018124:ℤ) entries (owners 23) []=true := paysFromInjections 23 (-3018124:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(-3018124:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 23 := by
 apply finance (fun _=>delta) 23 (by decide) q pin ord _ (-3018124:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook23
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook25
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 24 => [⟨10,-5,-3,-3282316,0⟩,⟨13,-5,3,-3282316,0⟩,⟨17,-3,-5,-3282316,0⟩,⟨22,-3,5,-3282316,0⟩,⟨24,-1,-7,-3257740,13788⟩,⟨25,-1,-5,-3278220,13788⟩,⟨30,-1,5,-3278220,13788⟩,⟨31,-1,7,-3257740,13788⟩,⟨32,1,-7,-3278220,4096⟩,⟨39,1,7,-3278220,4096⟩,⟨41,3,-5,-3282316,0⟩,⟨46,3,5,-3282316,0⟩,⟨49,5,-5,-3261836,13788⟩,⟨50,5,-3,-3282316,0⟩,⟨53,5,3,-3282316,0⟩,⟨54,5,5,-3261836,13788⟩]
 | 49 => [⟨2,-7,-3,40960,0⟩,⟨3,-7,-1,77841,13788⟩,⟨4,-7,1,76950,13788⟩,⟨5,-7,3,40960,0⟩,⟨16,-3,-7,40960,0⟩,⟨23,-3,7,40960,0⟩,⟨40,3,-7,40960,0⟩,⟨47,3,7,40960,0⟩,⟨58,7,-3,40960,0⟩,⟨59,7,-1,76950,13788⟩,⟨60,7,1,76950,13788⟩,⟨61,7,3,40960,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 25 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 25,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 25 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 25 (-3220876:ℤ) entries (owners 25) []=true := paysFromInjections 25 (-3220876:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(-3220876:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 25 := by
 apply finance (fun _=>delta) 25 (by decide) q pin ord _ (-3220876:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook25
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook26
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 25 => [⟨3,-7,-1,-3462540,0⟩,⟨4,-7,1,-3462540,0⟩,⟨9,-5,-5,-3462540,0⟩,⟨14,-5,5,-3457950,3540⟩,⟨24,-1,-7,-3462540,0⟩,⟨31,-1,7,-3462540,0⟩,⟨32,1,-7,-3462540,0⟩,⟨39,1,7,-3462540,0⟩,⟨49,5,-5,-3470908,3540⟩,⟨54,5,5,-3469858,0⟩,⟨59,7,-1,-3462540,0⟩,⟨60,7,1,-3462540,0⟩]
 | 51 => [⟨2,-7,-3,0,0⟩,⟨3,-7,-1,12288,0⟩,⟨4,-7,1,12288,0⟩,⟨5,-7,3,0,0⟩,⟨9,-5,-5,19606,0⟩,⟨14,-5,5,24196,3540⟩,⟨16,-3,-7,0,0⟩,⟨23,-3,7,0,0⟩,⟨24,-1,-7,19606,7318⟩,⟨31,-1,7,19606,7318⟩,⟨32,1,-7,19606,7318⟩,⟨39,1,7,19606,7318⟩,⟨40,3,-7,0,0⟩,⟨47,3,7,0,0⟩,⟨49,5,-5,11238,3540⟩,⟨54,5,5,12288,0⟩,⟨58,7,-3,0,0⟩,⟨59,7,-1,12288,0⟩,⟨60,7,1,12288,0⟩,⟨61,7,3,0,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 26 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 26,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 26 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 26 (-3450252:ℤ) entries (owners 26) []=true := paysFromInjections 26 (-3450252:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(-3450252:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 26 := by
 apply finance (fun _=>delta) 26 (by decide) q pin ord _ (-3450252:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook26
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook27
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 26 => [⟨2,-7,-3,-3667052,4542⟩,⟨5,-7,3,-3661883,9235⟩,⟨9,-5,-5,-3671594,0⟩,⟨14,-5,5,-3667574,0⟩,⟨16,-3,-7,-3667052,4542⟩,⟨23,-3,7,-3666576,998⟩,⟨40,3,-7,-3663574,4542⟩,⟨47,3,7,-3663098,0⟩,⟨49,5,-5,-3664538,0⟩,⟨54,5,5,-3663098,0⟩,⟨58,7,-3,-3663574,964⟩,⟨61,7,3,-3658888,4210⟩]
 | 53 => [⟨1,-7,-5,-8933671,0⟩,⟨6,-7,5,-8932231,0⟩,⟨8,-5,-7,-8933671,0⟩,⟨15,-5,7,-8928653,3578⟩,⟨48,5,-7,-8929195,0⟩,⟨55,5,7,-8925175,0⟩,⟨57,7,-5,-8925651,3544⟩,⟨62,7,5,-8925175,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 27 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 27,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 27 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 27 (-12578337:ℤ) entries (owners 27) []=true := paysFromInjections 27 (-12578337:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(-12578337:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 27 := by
 apply finance (fun _=>delta) 27 (by decide) q pin ord _ (-12578337:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook27
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook28
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 27 => [⟨1,-7,-5,-4362091,0⟩,⟨6,-7,5,-4364101,0⟩,⟨8,-5,-7,-4359967,0⟩,⟨15,-5,7,-4358171,0⟩,⟨48,5,-7,-4361863,0⟩,⟨55,5,7,-4360067,0⟩,⟨57,7,-5,-4355933,0⟩,⟨62,7,5,-4357943,0⟩]
 | 55 => [⟨1,-7,-5,4358851,0⟩,⟨6,-7,5,4356841,0⟩,⟨8,-5,-7,4360975,0⟩,⟨15,-5,7,4362771,0⟩,⟨48,5,-7,4359079,0⟩,⟨55,5,7,4360875,0⟩,⟨57,7,-5,4365009,0⟩,⟨62,7,5,4362999,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 28 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 28,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 28 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 28 (908:ℤ) entries (owners 28) []=true := paysFromInjections 28 (908:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(908:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 28 := by
 apply finance (fun _=>delta) 28 (by decide) q pin ord _ (908:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook28
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook29
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 28 => [⟨10,-5,-3,-3014028,4096⟩,⟨11,-5,-1,-3046796,0⟩,⟨12,-5,1,-3046796,0⟩,⟨13,-5,3,-3018124,0⟩,⟨17,-3,-5,-3018124,0⟩,⟨18,-3,-3,-3042700,4096⟩,⟨21,-3,3,-3046796,0⟩,⟨22,-3,5,-3018124,0⟩,⟨25,-1,-5,-3046796,0⟩,⟨30,-1,5,-3046796,0⟩,⟨33,1,-5,-3046796,0⟩,⟨38,1,5,-3046796,0⟩,⟨41,3,-5,-3018124,6144⟩,⟨42,3,-3,-3042700,4096⟩,⟨45,3,3,-3046796,0⟩,⟨46,3,5,-3018124,6144⟩,⟨50,5,-3,-3014028,4096⟩,⟨51,5,-1,-3046796,0⟩,⟨52,5,1,-3046796,0⟩,⟨53,5,3,-3018124,0⟩]
 | 57 => [⟨10,-5,-3,24576,0⟩,⟨11,-5,-1,53248,0⟩,⟨12,-5,1,53248,0⟩,⟨13,-5,3,24576,0⟩,⟨17,-3,-5,30720,6144⟩,⟨22,-3,5,30720,6144⟩,⟨25,-1,-5,53248,0⟩,⟨30,-1,5,53248,0⟩,⟨33,1,-5,53248,0⟩,⟨38,1,5,53248,0⟩,⟨41,3,-5,24576,0⟩,⟨46,3,5,24576,0⟩,⟨50,5,-3,24576,0⟩,⟨51,5,-1,53248,0⟩,⟨52,5,1,53248,0⟩,⟨53,5,3,24576,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 29 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 29,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 29 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 29 (-2993548:ℤ) entries (owners 29) []=true := paysFromInjections 29 (-2993548:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(-2993548:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 29 := by
 apply finance (fun _=>delta) 29 (by decide) q pin ord _ (-2993548:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook29
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook31
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 30 => [⟨10,-5,-3,-3042700,0⟩,⟨11,-5,-1,-3073420,0⟩,⟨12,-5,1,-3073420,0⟩,⟨13,-5,3,-3038604,4096⟩,⟨17,-3,-5,-3042700,0⟩,⟨18,-3,-3,-3065228,8192⟩,⟨21,-3,3,-3061132,12288⟩,⟨22,-3,5,-3042700,0⟩,⟨25,-1,-5,-3073420,0⟩,⟨30,-1,5,-3073420,0⟩,⟨33,1,-5,-3073420,0⟩,⟨38,1,5,-3073420,0⟩,⟨41,3,-5,-3042700,0⟩,⟨42,3,-3,-3065228,8192⟩,⟨45,3,3,-3061132,12288⟩,⟨46,3,5,-3042700,0⟩,⟨50,5,-3,-3042700,0⟩,⟨51,5,-1,-3073420,0⟩,⟨52,5,1,-3073420,0⟩,⟨53,5,3,-3038604,4096⟩]
 | 61 => [⟨3,-7,-1,92160,8192⟩,⟨4,-7,1,92160,8192⟩,⟨10,-5,-3,83968,0⟩,⟨11,-5,-1,114688,0⟩,⟨12,-5,1,114688,0⟩,⟨13,-5,3,83968,0⟩,⟨17,-3,-5,83968,0⟩,⟨22,-3,5,83968,0⟩,⟨24,-1,-7,92160,8192⟩,⟨25,-1,-5,114688,0⟩,⟨30,-1,5,114688,0⟩,⟨31,-1,7,83968,0⟩,⟨32,1,-7,92160,8192⟩,⟨33,1,-5,114688,0⟩,⟨38,1,5,114688,0⟩,⟨39,1,7,83968,0⟩,⟨41,3,-5,83968,0⟩,⟨46,3,5,83968,0⟩,⟨50,5,-3,83968,0⟩,⟨51,5,-1,114688,0⟩,⟨52,5,1,114688,0⟩,⟨53,5,3,83968,0⟩,⟨59,7,-1,83968,0⟩,⟨60,7,1,83968,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 31 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 31,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 31 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 31 (-2958732:ℤ) entries (owners 31) []=true := paysFromInjections 31 (-2958732:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(-2958732:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 31 := by
 apply finance (fun _=>delta) 31 (by decide) q pin ord _ (-2958732:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook31
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook32
open Del8 (Cell Board)
def entries (i:Cell): List Row := match i.val with
 | 31 => [⟨1,-7,-5,7607,0⟩,⟨2,-7,-3,23457,0⟩,⟨5,-7,3,46897,0⟩,⟨6,-7,5,60956,4888⟩,⟨8,-5,-7,-19181,2091⟩,⟨15,-5,7,59052,0⟩,⟨16,-3,-7,-28539,0⟩,⟨23,-3,7,43319,0⟩,⟨40,3,-7,-52144,13788⟩,⟨47,3,7,26871,13788⟩,⟨48,5,-7,-64757,13788⟩,⟨55,5,7,14716,13788⟩,⟨57,7,-5,-62623,13788⟩,⟨58,7,-3,-52144,13788⟩,⟨61,7,3,-528221,13788⟩]
 | 63 => [⟨2,-7,-3,-471779,13788⟩,⟨5,-7,3,43678,13788⟩,⟨6,-7,5,62623,13788⟩,⟨8,-5,-7,-18822,13788⟩,⟨15,-5,7,60720,13788⟩,⟨16,-3,-7,-31758,13788⟩,⟨23,-3,7,43678,13788⟩,⟨40,3,-7,-48207,0⟩,⟨47,3,7,23651,0⟩,⟨48,5,-7,-63940,0⟩,⟨55,5,7,16384,2091⟩,⟨57,7,-5,-60956,4888⟩,⟨58,7,-3,-51785,0⟩,⟨61,7,3,-28345,0⟩,⟨62,7,5,-12495,0⟩]
 | _ => []
def delta (i s:Cell):ℤ := if i∈owners 32 then (((entries i).find? fun r=>r.seat=s).map Row.bonus).getD 0 else 0
theorem authentic : ∀i∈owners 32,∀s∈choices OriginalGridTwentyFourEightTwentyTwo.tight i,
 real (fun _=>delta) 32 i s ∈ entries i := by decide +kernel
theorem exhaustive : scan 32 (-4888:ℤ) entries (owners 32) []=true := paysFromInjections 32 (-4888:ℤ) entries (by decide +kernel)
theorem bill (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀i,(-4888:ℤ)+delta i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q 32 := by
 apply finance (fun _=>delta) 32 (by decide) q pin ord _ (-4888:ℤ)
 · intro i hi
   exact authentic i hi _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit i⟩)
 · intro i h; simp [delta,h]
 · exact exhaustive
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.PhysicalBook32
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
def floor (d:ℕ):ℤ := match d with
 | 10 => 0
 | 12 => 39554
 | 13 => 0
 | 14 => -3520813
 | 15 => -3681094
 | 16 => -4538
 | 17 => 0
 | 18 => -5
 | 19 => 0
 | 20 => -4139147
 | 21 => -1772
 | 22 => -3426700
 | 23 => -3018124
 | 25 => -3220876
 | 26 => -3450252
 | 27 => -12578337
 | 28 => 908
 | 29 => -2993548
 | 31 => -2958732
 | 32 => -4888
 | n => LongParity.charge n
def extra (d:ℕ)(i t:Cell):ℤ := match d with
 | 10 => PhysicalBook10.delta i t
 | 12 => PhysicalBook12.delta i t
 | 13 => PhysicalBook13.delta i t
 | 14 => PhysicalBook14.delta i t
 | 15 => PhysicalBook15.delta i t
 | 16 => PhysicalBook16.delta i t
 | 17 => PhysicalBook17.delta i t
 | 18 => PhysicalBook18.delta i t
 | 19 => PhysicalBook19.delta i t
 | 20 => PhysicalBook20.delta i t
 | 21 => PhysicalBook21.delta i t
 | 22 => PhysicalBook22.delta i t
 | 23 => PhysicalBook23.delta i t
 | 25 => PhysicalBook25.delta i t
 | 26 => PhysicalBook26.delta i t
 | 27 => PhysicalBook27.delta i t
 | 28 => PhysicalBook28.delta i t
 | 29 => PhysicalBook29.delta i t
 | 31 => PhysicalBook31.delta i t
 | 32 => PhysicalBook32.delta i t
 | _ => 0
def remaining : Array ℕ := #[202899456,26543503441920,66125924401152,6755684016199680,6821809940600832,1758165828521584152,2318210313230336,1758165828521584152,10205666933351424,1747960161588232728,6821809940600832,2594214122862149632,6821809940600832,1747960161588232728,4342175383962075708,2018176686838775808,6821809940600832,2594215222373842980,6821809940600832,2594214122862149632,4323598035499155516,1729382813125313048,6821809940600832,72057594037927936,10205666933351424,1729382813125329432,2612792570836763172,4792111478498951490,6795266437158912,9223372036854775808,17000933370510336,8487270,1739588480058680856,16961350949551104,1747960161588232728,4792111478498951232,470810624,10205666933351424,10205666933351424,4791830003522240512,18186502144,4792111478498951490,52479131648,4342175383962075708,7386326700872794470,16961350949551104,121064390656,128,6821809940598784,2594215222373842980,10205666933351424,4323598035499172412,258234908672,4647996290423062850,1747960161588232728,4792111478498951490,1758165828521584152,16961350949551104,9036611190784,1,26594437496832,1746344164074863640,4792111478498951490,7386326700864307200]
theorem basicNoLoss : ∀i s:Cell,allowed OriginalGridTwentyFourEightTwentyTwo.tight i s → 0≤PhysicalPayroll.fee 2 i s := by decide +kernel
theorem slack : (∑i:Cell,PhysicalPayroll.a 2 i)+(∑t:Cell,PhysicalPayroll.r 2 t)-(∑d∈DS,floor d)-1024*137618=13787 := by decide +kernel
theorem admissible : ∀i s:Cell,allowed OriginalGridTwentyFourEightTwentyTwo.tight i s →
 PhysicalPayroll.fee 2 i s+(∑d∈DS,extra d i s) ≤ 13787 → allowed remaining i s := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
theorem allBills (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q) :
 ∀d∈DS,∀i,floor d+extra d i (q i) ≤ invoice (onlyFree wage) (onlyFree credit) q d := by
 intro d hd
 obtain ⟨lo,hi⟩:=mem_Icc.mp hd
 interval_cases d
 · intro i; simpa only [floor,extra,add_zero] using LongParity.individual q (d:=1) (by decide)
 · intro i; simpa only [floor,extra,add_zero] using LongParity.individual q (d:=2) (by decide)
 · intro i; simpa only [floor,extra,add_zero] using LongParity.individual q (d:=3) (by decide)
 · intro i; simpa only [floor,extra,add_zero] using LongParity.individual q (d:=4) (by decide)
 · intro i; simpa only [floor,extra,add_zero] using LongParity.individual q (d:=5) (by decide)
 · intro i; simpa only [floor,extra,add_zero] using LongParity.individual q (d:=6) (by decide)
 · intro i; simpa only [floor,extra,add_zero] using LongParity.individual q (d:=7) (by decide)
 · intro i; simpa only [floor,extra,add_zero] using LongParity.individual q (d:=8) (by decide)
 · intro i; simpa only [floor,extra,add_zero] using LongParity.individual q (d:=9) (by decide)
 · exact PhysicalBook10.bill q pin ord fit
 · intro i; simpa only [floor,extra,add_zero] using LongParity.individual q (d:=11) (by decide)
 · exact PhysicalBook12.bill q pin ord fit
 · exact PhysicalBook13.bill q pin ord fit
 · exact PhysicalBook14.bill q pin ord fit
 · exact PhysicalBook15.bill q pin ord fit
 · exact PhysicalBook16.bill q pin ord fit
 · exact PhysicalBook17.bill q pin ord fit
 · exact PhysicalBook18.bill q pin ord fit
 · exact PhysicalBook19.bill q pin ord fit
 · exact PhysicalBook20.bill q pin ord fit
 · exact PhysicalBook21.bill q pin ord fit
 · exact PhysicalBook22.bill q pin ord fit
 · exact PhysicalBook23.bill q pin ord fit
 · intro i; simpa only [floor,extra,add_zero] using LongParity.individual q (d:=24) (by decide)
 · exact PhysicalBook25.bill q pin ord fit
 · exact PhysicalBook26.bill q pin ord fit
 · exact PhysicalBook27.bill q pin ord fit
 · exact PhysicalBook28.bill q pin ord fit
 · exact PhysicalBook29.bill q pin ord fit
 · intro i; simpa only [floor,extra,add_zero] using LongParity.individual q (d:=30) (by decide)
 · exact PhysicalBook31.bill q pin ord fit
 · exact PhysicalBook32.bill q pin ord fit
theorem through (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q) : fits remaining q := by
 intro i
 have b:=RealChairScreen.oneEdge q high 2 i extra floor (fun d hd=>allBills q pin ord fit d hd i)
  (fun h=>basicNoLoss h _ (fit h))
 rw [slack] at b
 exact admissible i _ (fit i) b
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.RealChairScreen
open Del8 (Cell Board)
theorem twoEdges (q:Board) (high:137618≤OriginalGridArithmetic.original q)
 (j:ℕ)(i k:Cell)(ne:i≠k)(extra:ℕ→Cell→Cell→ℤ)(floor:ℕ→ℤ)
 (paid:∀d∈DS,∀h,floor d+extra d h (q h) ≤ invoice (onlyFree wage) (onlyFree credit) q d)
 (allDebits:∀h,0≤PhysicalPayroll.fee j h (q h)) :
 PhysicalPayroll.fee j i (q i)+PhysicalPayroll.fee j k (q k)+
 (∑d∈DS,max (extra d i (q i)) (extra d k (q k))) ≤
 (∑h:Cell,PhysicalPayroll.a j h)+(∑s:Cell,PhysicalPayroll.r j s)-(∑d∈DS,floor d)-1024*137618 := by
 have b:=exactPhysicalBudget (onlyFree wage) (onlyFree credit) (PhysicalPayroll.a j) (PhysicalPayroll.r j) q
 simp only [←PhysicalPayroll.feeExact] at b
 have w : (∑d∈DS,(floor d+max (extra d i (q i)) (extra d k (q k)))) ≤
            (∑d∈DS,invoice (onlyFree wage) (onlyFree credit) q d) := by
  apply sum_le_sum
  intro d hd
  rcases le_total (extra d i (q i)) (extra d k (q k)) with h|h
  · rw [max_eq_right h]; exact paid d hd k
  · rw [max_eq_left h]; exact paid d hd i
 rw [sum_add_distrib] at w
 have z : (∑h∈({i,k}:Finset Cell),PhysicalPayroll.fee j h (q h)) ≤ (∑h:Cell,PhysicalPayroll.fee j h (q h)) :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun h _ _=>allDebits h)
 simp [ne] at z
 omega
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.RealChairScreen
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
def pairOK (i s k t:Cell):Prop :=
 (i=k ↔ s=t) ∧ ((i,k)∈TwentyFourCanonicalOriginalRows.edges → s<t) ∧
 ((k,i)∈TwentyFourCanonicalOriginalRows.edges → t<s) ∧
 (i≠k → PhysicalPayroll.fee 2 i s+PhysicalPayroll.fee 2 k t+(∑d∈DS,max (extra d i s) (extra d k t))≤13787)
instance (i s k t:Cell) : Decidable (pairOK i s k t) := by unfold pairOK;infer_instance
theorem actualPair (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(i k:Cell) : pairOK i (q i) k (q k) := by
 refine ⟨q.injective.eq_iff.symm,fun h=>ord _ h,fun h=>ord _ h,fun h=>?_⟩
 have b:=RealChairScreen.twoEdges q high 2 i k h extra floor (allBills q pin ord fit) (fun h=>basicNoLoss h _ (fit h))
 rwa [slack] at b
def members (m:ℕ):Finset Cell := univ.filter fun i=>m.testBit i.val
structure Witness where
 i:Cell
 s:Cell
 left:ℕ
 right:ℕ
deriving DecidableEq, Inhabited
def valid (w:Witness):Prop :=
 (members w.right).card<(members w.left).card ∧ ∀k∈members w.left,∀t∈choices remaining k,
 t∈members w.right ∨ ¬ pairOK w.i w.s k t
instance (w:Witness):Decidable (valid w) := by unfold valid;infer_instance
theorem removed (q:Board)(ok:∀i k,pairOK i (q i) k (q k))(fit:fits remaining q)
 (w:Witness)(v:valid w):q w.i≠w.s := by
 intro h
 have subset : (members w.left).image q ⊆ members w.right := by
  intro t ht
  obtain ⟨k,hk,rfl⟩:=mem_image.mp ht
  have p:=ok w.i k
  rw [h] at p
  exact (v.2 k hk _ (List.mem_filter.mpr ⟨List.mem_finRange _,fit k⟩)).resolve_right (not_not_intro p)
 have c:=card_le_card subset
 rw [card_image_of_injective _ q.injective] at c
 exact (not_le_of_gt v.1) c
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Hall684
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
def witnesses:Array Witness := #[⟨5,49,13973009984854354560,9133723912507605886⟩,⟨5,54,13973009984854354560,9116272463951545214⟩,⟨32,3,13973009984854354560,9134286862461027190⟩,⟨32,4,13973009984854354560,9134286862461027182⟩,⟨32,9,13973009984854354560,9134286862461026686⟩,⟨32,14,13973009984854354560,9134286862461010814⟩,⟨32,24,13973009984854354560,9134286862444249982⟩,⟨32,31,13973009984854354560,9134286860313543550⟩,⟨32,32,13973009984854354560,9134286858166059902⟩,⟨32,39,13973009984854354560,9134286312705213310⟩,⟨32,59,13973009984854354560,8557826110157603710⟩,⟨32,60,13973009984854354560,7981365357854180222⟩,⟨45,10,13974136309979736992,9144492529394377598⟩,⟨45,13,13974136309979736992,9144492529394370430⟩,⟨45,17,13974136309979736992,9144492529394247550⟩,⟨45,22,13974136309979736992,9144492529390184318⟩,⟨45,41,13974136309979736992,9144490330371123070⟩,⟨45,46,13974136309979736992,9144422160650200958⟩,⟨45,50,13974136309979736992,9143366629487535998⟩,⟨45,53,13974136309979736992,9135485330139637630⟩,⟨61,3,13973009984854354560,9134286862461027190⟩,⟨61,4,13973009984854354560,9134286862461027182⟩,⟨61,24,13973009984854354560,9134286862444249982⟩,⟨61,31,13973009984854354560,9134286860313543550⟩,⟨61,32,13973009984854354560,9134286858166059902⟩,⟨61,39,13973009984854354560,9134286312705213310⟩,⟨61,59,13973009984854354560,8557826110157603710⟩,⟨61,60,13973009984854354560,7981365357854180222⟩]
def printed (j:Fin 28):Witness := witnesses[j.val]!
def smallest : Array ℕ := #[202899456,26543503441920,66125924401152,6755684016199680,6821809940600832,1739588480058680856,2318210313230336,1758165828521584152,10205666933351424,1747960161588232728,6821809940600832,2594214122862149632,6821809940600832,1747960161588232728,4342175383962075708,2018176686838775808,6821809940600832,2594215222373842980,6821809940600832,2594214122862149632,4323598035499155516,1729382813125313048,6821809940600832,72057594037927936,10205666933351424,1729382813125329432,2612792570836763172,4792111478498951490,6795266437158912,9223372036854775808,17000933370510336,8487270,10205666933351424,16961350949551104,1747960161588232728,4792111478498951232,470810624,10205666933351424,10205666933351424,4791830003522240512,18186502144,4792111478498951490,52479131648,4342175383962075708,7386326700872794470,6755684016199680,121064390656,128,6821809940598784,2594215222373842980,10205666933351424,4323598035499172412,258234908672,4647996290423062850,1747960161588232728,4792111478498951490,1758165828521584152,16961350949551104,9036611190784,1,26594437496832,16961350949551104,4792111478498951490,7386326700864307200]
theorem difference : ∀i s:Cell,allowed remaining i s → ¬allowed smallest i s →
 ∃j:Fin 28,(printed j).i=i ∧ (printed j).s=s := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Hall684
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Hall684
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
def actualExits : Array (List (Cell×Cell)) := #[[(7,10),(7,13),(7,17),(7,22),(7,41),(7,46),(7,49),(7,50),(7,53),(9,49),(13,49),(14,49),(15,49),(26,49),(34,49),(43,49),(54,49),(56,10),(56,13),(56,17),(56,22),(56,41),(56,46),(56,49),(56,50),(56,53)],[(7,10),(7,13),(7,17),(7,22),(7,41),(7,46),(7,50),(7,53),(7,54),(9,54),(13,54),(14,54),(26,54),(34,54),(43,54),(54,54),(56,10),(56,13),(56,17),(56,22),(56,41),(56,46),(56,50),(56,53),(56,54)],[(7,3),(7,10),(7,13),(7,17),(7,22),(7,41),(7,46),(7,50),(7,53),(9,3),(13,3),(14,3),(20,3),(21,3),(25,3),(34,3),(43,3),(51,3),(54,3),(56,3),(56,10),(56,13),(56,17),(56,22),(56,41),(56,46),(56,50),(56,53)],[(7,4),(7,10),(7,13),(7,17),(7,22),(7,41),(7,46),(7,50),(7,53),(9,4),(13,4),(14,4),(20,4),(21,4),(25,4),(34,4),(43,4),(51,4),(54,4),(56,4),(56,10),(56,13),(56,17),(56,22),(56,41),(56,46),(56,50),(56,53)],[(7,9),(7,10),(7,13),(7,17),(7,22),(7,41),(7,46),(7,50),(7,53),(9,9),(13,9),(14,9),(21,9),(25,9),(26,9),(34,9),(43,9),(51,9),(54,9),(56,9),(56,10),(56,13),(56,17),(56,22),(56,41),(56,46),(56,50),(56,53)],[(7,10),(7,13),(7,14),(7,17),(7,22),(7,41),(7,46),(7,50),(7,53),(9,14),(13,14),(14,14),(25,14),(26,14),(34,14),(43,14),(51,14),(54,14),(56,10),(56,13),(56,14),(56,17),(56,22),(56,41),(56,46),(56,50),(56,53)],[(7,10),(7,13),(7,17),(7,22),(7,24),(7,41),(7,46),(7,50),(7,53),(9,24),(13,24),(14,24),(15,24),(20,24),(21,24),(25,24),(34,24),(43,24),(51,24),(54,24),(56,10),(56,13),(56,17),(56,22),(56,24),(56,41),(56,46),(56,50),(56,53)],[(7,10),(7,13),(7,17),(7,22),(7,31),(7,41),(7,46),(7,50),(7,53),(9,31),(13,31),(14,31),(20,31),(21,31),(25,31),(34,31),(43,31),(51,31),(54,31),(56,10),(56,13),(56,17),(56,22),(56,31),(56,41),(56,46),(56,50),(56,53)],[(7,10),(7,13),(7,17),(7,22),(7,32),(7,41),(7,46),(7,50),(7,53),(9,32),(13,32),(14,32),(15,32),(20,32),(21,32),(25,32),(34,32),(43,32),(51,32),(54,32),(56,10),(56,13),(56,17),(56,22),(56,32),(56,41),(56,46),(56,50),(56,53)],[(7,10),(7,13),(7,17),(7,22),(7,39),(7,41),(7,46),(7,50),(7,53),(9,39),(13,39),(14,39),(20,39),(21,39),(25,39),(34,39),(43,39),(51,39),(54,39),(56,10),(56,13),(56,17),(56,22),(56,39),(56,41),(56,46),(56,50),(56,53)],[(7,10),(7,13),(7,17),(7,22),(7,41),(7,46),(7,50),(7,53),(7,59),(9,59),(13,59),(14,59),(15,59),(20,59),(21,59),(25,59),(34,59),(43,59),(51,59),(54,59),(56,10),(56,13),(56,17),(56,22),(56,41),(56,46),(56,50),(56,53),(56,59)],[(7,10),(7,13),(7,17),(7,22),(7,41),(7,46),(7,50),(7,53),(7,60),(9,60),(13,60),(14,60),(15,60),(20,60),(21,60),(25,60),(34,60),(43,60),(51,60),(54,60),(56,10),(56,13),(56,17),(56,22),(56,41),(56,46),(56,50),(56,53),(56,60)],[(5,10),(7,10),(8,10),(24,10),(32,10),(33,10),(33,11),(33,12),(33,25),(33,30),(33,33),(33,38),(33,51),(33,52),(37,10),(38,10),(50,10),(56,10)],[(5,13),(7,13),(8,13),(24,13),(32,13),(33,11),(33,12),(33,13),(33,25),(33,30),(33,33),(33,38),(33,51),(33,52),(37,13),(38,13),(50,13),(56,13)],[(5,17),(7,17),(8,17),(24,17),(32,17),(33,11),(33,12),(33,17),(33,25),(33,30),(33,33),(33,38),(33,51),(33,52),(37,17),(38,17),(50,17),(56,17)],[(5,22),(7,22),(8,22),(24,22),(32,22),(33,11),(33,12),(33,22),(33,25),(33,30),(33,33),(33,38),(33,51),(33,52),(37,22),(38,22),(50,22),(56,22)],[(5,41),(7,41),(8,41),(24,41),(32,41),(33,11),(33,12),(33,25),(33,30),(33,33),(33,38),(33,41),(33,51),(33,52),(37,41),(38,41),(50,41),(56,41)],[(5,46),(7,46),(8,46),(24,46),(32,46),(33,11),(33,12),(33,25),(33,30),(33,33),(33,38),(33,46),(33,51),(33,52),(37,46),(38,46),(50,46),(56,46)],[(5,50),(7,50),(8,50),(24,50),(32,50),(33,11),(33,12),(33,25),(33,30),(33,33),(33,38),(33,50),(33,51),(33,52),(37,50),(38,50),(50,50),(56,50)],[(5,53),(7,53),(8,53),(24,53),(32,53),(33,11),(33,12),(33,25),(33,30),(33,33),(33,38),(33,51),(33,52),(33,53),(37,53),(38,53),(50,53),(56,53)],[(7,3),(7,10),(7,13),(7,17),(7,22),(7,41),(7,46),(7,50),(7,53),(9,3),(13,3),(14,3),(20,3),(21,3),(25,3),(34,3),(43,3),(51,3),(54,3),(56,3),(56,10),(56,13),(56,17),(56,22),(56,41),(56,46),(56,50),(56,53)],[(7,4),(7,10),(7,13),(7,17),(7,22),(7,41),(7,46),(7,50),(7,53),(9,4),(13,4),(14,4),(20,4),(21,4),(25,4),(34,4),(43,4),(51,4),(54,4),(56,4),(56,10),(56,13),(56,17),(56,22),(56,41),(56,46),(56,50),(56,53)],[(7,10),(7,13),(7,17),(7,22),(7,24),(7,41),(7,46),(7,50),(7,53),(9,24),(13,24),(14,24),(15,24),(20,24),(21,24),(25,24),(34,24),(43,24),(51,24),(54,24),(56,10),(56,13),(56,17),(56,22),(56,24),(56,41),(56,46),(56,50),(56,53)],[(7,10),(7,13),(7,17),(7,22),(7,31),(7,41),(7,46),(7,50),(7,53),(9,31),(13,31),(14,31),(20,31),(21,31),(25,31),(34,31),(43,31),(51,31),(54,31),(56,10),(56,13),(56,17),(56,22),(56,31),(56,41),(56,46),(56,50),(56,53)],[(7,10),(7,13),(7,17),(7,22),(7,32),(7,41),(7,46),(7,50),(7,53),(9,32),(13,32),(14,32),(15,32),(20,32),(21,32),(25,32),(34,32),(43,32),(51,32),(54,32),(56,10),(56,13),(56,17),(56,22),(56,32),(56,41),(56,46),(56,50),(56,53)],[(7,10),(7,13),(7,17),(7,22),(7,39),(7,41),(7,46),(7,50),(7,53),(9,39),(13,39),(14,39),(20,39),(21,39),(25,39),(34,39),(43,39),(51,39),(54,39),(56,10),(56,13),(56,17),(56,22),(56,39),(56,41),(56,46),(56,50),(56,53)],[(7,10),(7,13),(7,17),(7,22),(7,41),(7,46),(7,50),(7,53),(7,59),(9,59),(13,59),(14,59),(15,59),(20,59),(21,59),(25,59),(34,59),(43,59),(51,59),(54,59),(56,10),(56,13),(56,17),(56,22),(56,41),(56,46),(56,50),(56,53),(56,59)],[(7,10),(7,13),(7,17),(7,22),(7,41),(7,46),(7,50),(7,53),(7,60),(9,60),(13,60),(14,60),(15,60),(20,60),(21,60),(25,60),(34,60),(43,60),(51,60),(54,60),(56,10),(56,13),(56,17),(56,22),(56,41),(56,46),(56,50),(56,53),(56,60)]]
theorem fromActualExits (w:Witness)(out:List (Cell×Cell))
 (small:(members w.right).card<(members w.left).card)
 (covered:∀k∈members w.left,((remaining[k.val]! &&& w.right) ||| GenuineSparseHallPairs.eraseAt k out)=remaining[k.val]!)
 (prices:out.all (fun a=>decide (¬pairOK w.i w.s a.1 a.2))=true):valid w:=by
 refine ⟨small,?_⟩
 intro k hk t ht
 have present:(remaining[k.val]!).testBit t.val=true:=(List.mem_filter.mp ht).2
 by_cases r:w.right.testBit t.val=true
 · left;exact mem_filter.mpr ⟨mem_univ _,r⟩
 · right
   have e:=congrArg (fun n:Nat=>n.testBit t.val) (covered k hk)
   have m:(k,t)∈out:=by
     simpa [Nat.testBit_or,Nat.testBit_and,GenuineSparseHallPairs.test,present,r] using e
   exact of_decide_eq_true (List.all_eq_true.mp prices (k,t) m)
def sparseTest (j:Fin 28):Prop :=
 (members (printed j).right).card<(members (printed j).left).card ∧
 (∀k∈members (printed j).left,((remaining[k.val]! &&& (printed j).right) ||| GenuineSparseHallPairs.eraseAt k (actualExits[j.val]!))=remaining[k.val]!) ∧
 (actualExits[j.val]!).all (fun a=>decide (¬pairOK (printed j).i (printed j).s a.1 a.2))=true
instance (j : Fin 28) : Decidable (sparseTest j) := by unfold sparseTest;infer_instance
theorem soundSparse (j:Fin 28)(ok:sparseTest j):valid (printed j):=
 fromActualExits _ _ ok.1 ok.2.1 ok.2.2
theorem compactPhysicalBlock0 : ∀u:Fin 28,u.val/4=0 → sparseTest u := by decide +kernel
theorem block0 (u:Fin 28)(h:u.val/4=0):valid (printed u):=soundSparse u (compactPhysicalBlock0 u h)
theorem compactPhysicalBlock1 : ∀u:Fin 28,u.val/4=1 → sparseTest u := by decide +kernel
theorem block1 (u:Fin 28)(h:u.val/4=1):valid (printed u):=soundSparse u (compactPhysicalBlock1 u h)
theorem compactPhysicalBlock2 : ∀u:Fin 28,u.val/4=2 → sparseTest u := by decide +kernel
theorem block2 (u:Fin 28)(h:u.val/4=2):valid (printed u):=soundSparse u (compactPhysicalBlock2 u h)
theorem compactPhysicalBlock3 : ∀u:Fin 28,u.val/4=3 → sparseTest u := by decide +kernel
theorem block3 (u:Fin 28)(h:u.val/4=3):valid (printed u):=soundSparse u (compactPhysicalBlock3 u h)
theorem compactPhysicalBlock4 : ∀u:Fin 28,u.val/4=4 → sparseTest u := by decide +kernel
theorem block4 (u:Fin 28)(h:u.val/4=4):valid (printed u):=soundSparse u (compactPhysicalBlock4 u h)
theorem compactPhysicalBlock5 : ∀u:Fin 28,u.val/4=5 → sparseTest u := by decide +kernel
theorem block5 (u:Fin 28)(h:u.val/4=5):valid (printed u):=soundSparse u (compactPhysicalBlock5 u h)
theorem compactPhysicalBlock6 : ∀u:Fin 28,u.val/4=6 → sparseTest u := by decide +kernel
theorem block6 (u:Fin 28)(h:u.val/4=6):valid (printed u):=soundSparse u (compactPhysicalBlock6 u h)
theorem allValid (j:Fin 28): valid (printed j) := by
 have b : j.val/4≤6 := by omega
 interval_cases h:j.val/4 <;> first | exact block0 j h | exact block1 j h | exact block2 j h | exact block3 j h | exact block4 j h | exact block5 j h | exact block6 j h
theorem next (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q) : fits smallest q := by
 have before:=through q pin ord fit high
 have pair:=actualPair q pin ord fit high
 intro i
 by_contra miss
 obtain ⟨j,hi,hs⟩:=difference i (q i) (before i) miss
 have nope:=removed q pair before (printed j) (allValid j)
 exact nope (by rw [hi,hs])
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Hall684
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.PacketSix
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
def invoiceExcess (q:Board)(d:ℕ):ℤ := invoice (onlyFree wage) (onlyFree credit) q d-floor d
theorem zeroSixty : ∀d∈DS,∀s:Cell,extra d 59 s=0 := by decide +kernel
theorem envelope (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(F:Finset ℕ)(sub:F⊆DS) : (∑d∈F,invoiceExcess q d) ≤ 13787 := by
 have b : ∀d∈DS,0 ≤ invoiceExcess q d := by
  intro d hd
  have P:=allBills q pin ord fit d hd 59
  rw [zeroSixty d hd,add_zero] at P
  exact sub_nonneg.mpr P
 have order := sum_le_sum_of_subset_of_nonneg (f:=invoiceExcess q) sub (fun d hd _=>b d hd)
 have paid:=exactPhysicalBudget (onlyFree wage) (onlyFree credit) (PhysicalPayroll.a 2) (PhysicalPayroll.r 2) q
 simp only [←PhysicalPayroll.feeExact] at paid
 have lo : 0 ≤ ∑i:Cell,PhysicalPayroll.fee 2 i (q i) := sum_nonneg fun i _=>basicNoLoss i _ (fit i)
 have cap:=slack
 change _ ≤ ∑d∈DS,(invoice (onlyFree wage) (onlyFree credit) q d-floor d) at order
 rw [sum_sub_distrib] at order
 omega
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.PacketSix
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.SparseLedger
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
open PacketSix (invoiceExcess)
abbrev Key := Cell ⊕ Fin 32
def funds (q:Board):Key→ℤ
 | Sum.inl i => PhysicalPayroll.fee 2 i (q i)
 | Sum.inr k => invoiceExcess q (k.val+1)
theorem numberedDonors (v:ℕ→ℤ) :
 (∑k:Fin 32,v (k.val+1))=∑d∈DS,v d := by
 rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => v (n+1))]
 have I : Icc 1 (32:ℕ)=Ico 1 33 := by decide
 unfold DS
 rw [I]
 rw [Finset.sum_Ico_eq_sum_range]
 rfl
theorem ledger (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q) :
 (∀k, 0≤funds q k) ∧ (∑k:Key,funds q k)≤13787 := by
 constructor
 · intro k
   cases k with
   | inl i=>exact basicNoLoss i _ (fit i)
   | inr j=>
     have mem:j.val+1∈DS := mem_Icc.mpr ⟨by omega,by omega⟩
     have b:=allBills q pin ord fit _ mem 59
     rw [PacketSix.zeroSixty _ mem,add_zero] at b
     exact sub_nonneg.mpr b
 · rw [Fintype.sum_sum_type]
   change (∑i:Cell,PhysicalPayroll.fee 2 i (q i))+(∑k:Fin 32,invoiceExcess q (k.val+1))≤13787
   rw [numberedDonors]
   simp only [invoiceExcess,sum_sub_distrib]
   have b:=exactPhysicalBudget (onlyFree wage) (onlyFree credit) (PhysicalPayroll.a 2) (PhysicalPayroll.r 2) q
   simp only [←PhysicalPayroll.feeExact] at b
   have h:=slack
   omega
def credit (q:Board)(C:List (Key×ℤ)):Prop := ∀a∈C,a.2≤funds q a.1
def maxPrice (C:List (Key×ℤ))(k:Key):ℤ :=
 C.foldr (fun a z=>if a.1=k then max a.2 z else z) 0
theorem maxPaid (q:Board)(nonneg:∀k,0≤funds q k)(C:List (Key×ℤ))(p:credit q C)(k:Key):
 maxPrice C k≤funds q k := by
 induction C with
 | nil=>exact nonneg _
 | cons a t ih=>
  have h:=ih (fun u hu=>p u (.tail _ hu))
  show (if a.1=k then max a.2 _ else _)≤_
  by_cases e:a.1=k
  · rw [if_pos e]
    exact max_le (e ▸ p a (.head _)) h
  · rw [if_neg e]
    exact h
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.SparseLedger
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
open SparseLedger
abbrev Slip := List Cell × ℤ
def row (d:ℕ)(ss:List Cell):Slip := (ss, printedCost d ss-floor d)
def query (d:ℕ)(U:List Slip)(ss:List Cell):Bool :=
 if (row d ss).2 > 13787 then true else decide (row d ss ∈ U)
def authentic (q:Board)(d:ℕ)(U:List Slip):Prop :=
 ((owners d).map q, PacketSix.invoiceExcess q d) ∈ U
def seats : Array (List Cell) := #[[19,20,26,27],[19,20,26,29,34,37,43,44],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,25,30,33,38,51,52],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,50,53,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[10,13,17,22,41,46,50,53],[3,4,9,14,24,31,32,39,49,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[23,47,58,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,14,24,31,32,39,49,54,59,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[24,32,40,49,58,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,5,16,23,40,47,58,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[23,47,58,61],[2,3,4,5,16,23,24,31,32,39,40,47,58,59,60,61],[3,4,9,24,31,32,39,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[56],[10,13,17,22,41,46,50,53],[3,4,9,14,24,31,32,39,59,60],[2,5,9,14,16,23,40,47,49,54,58,61],[1,6,8,15,48,55,62],[11,12,18,21,25,30,33,38,42,45,51,52],[63],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[1,2,5,6,8,15,16,23],[10,13,17,22,41,46,50,53],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,9,14,24,31,32,39,49,54,59,60],[57],[20,26,27,28],[10,13,17,22,41,46,50,53],[10,13,17,22,41,46,50,53],[15,55,62],[26,27,28,29,34],[1,6,8,15,48,55,62],[27,28,29,34,35],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[1,2,5,6,8,15,16,23,40,47,48,55,58,61,62],[11,12,25,30,33,38,51,52],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,5,16,23,40,47,58,61],[10,13,17,22,41,46,50,53],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,58,59,60,61],[29,34,35,36,37],[1,6,8,48,55,62],[3,4,9,14,24,31,32,39,49,54,59,60],[1,6,8,15,48,55,62],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[35,36,37,43],[0],[36,37,43,44],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[1,6,8,15,48,55,62],[40,47,48,55,58,61,62]]
def menus (i:Cell):List Cell := seats[i.val]!
theorem coverage : ∀i s:Cell,allowed Hall684.smallest i s → pairOK 35 57 i s → s∈menus i := by decide +kernel
theorem actualMenu (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(sel:q 35=57) : ∀i,q i∈menus i := by
 intro i
 have b:=actualPair q pin ord fit high 35 i
 rw [sel] at b
 exact coverage i _ (Hall684.next q pin ord fit high i) b
theorem realBook (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(sel:q 35=57)
 (d:ℕ)(ds:d∈DS)(sh:d∈short)(U:List Slip)
 (tab:RealChairScreen.physicalBookTest menus d (query d U)=true) : authentic q d U := by
 have b:=RealChairScreen.physicalBookSound menus d (query d U) q (actualMenu q pin ord fit high sel) ord tab
 have e:=PacketSix.envelope q pin ord fit high {d} (by simpa using ds)
 simp only [Finset.sum_singleton] at e
 have c: (row d ((owners d).map q)).2=PacketSix.invoiceExcess q d := by
   unfold row PacketSix.invoiceExcess
   simp only [printedCorrect d sh q pin]
 have l : ¬ (row d ((owners d).map q)).2>13787 := by omega
 simp only [query,if_neg l,decide_eq_true_eq] at b
 change ((owners d).map q,_)∈U
 simpa only [row, printedCorrect d sh q pin, PacketSix.invoiceExcess] using b
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
def book14 : List Slip := [([9,1,55,62],0),([9,1,62,55],0),([9,8,55,62],0),([9,8,62,55],0),([9,15,48,62],0),([9,15,62,48],0),([9,48,15,62],0),([9,48,62,15],0),([9,55,1,62],0),([9,55,8,62],0),([9,55,62,1],0),([9,55,62,8],0),([9,62,1,55],0),([9,62,8,55],0),([9,62,15,48],0),([9,62,48,15],0),([9,62,55,1],0),([9,62,55,8],0),([54,1,8,62],0),([54,1,62,8],0),([54,8,1,62],0),([54,8,62,1],0),([54,62,1,8],0),([54,62,8,1],0),([9,6,48,62],656),([9,6,62,48],656),([9,48,6,62],656),([9,48,62,6],656),([9,62,6,48],656),([9,62,48,6],656),([14,1,48,62],656),([14,1,62,48],656),([14,48,1,62],656),([14,48,62,1],656),([14,62,1,48],656),([14,62,48,1],656),([32,8,15,62],2010),([32,8,62,15],2010),([32,15,8,62],2010),([32,15,62,8],2010),([32,62,8,15],2010),([32,62,15,8],2010),([9,15,48,55],2580),([9,15,55,48],2580),([9,48,15,55],2580),([9,48,55,15],2580),([9,55,15,48],2580),([9,55,48,15],2580),([54,1,8,55],2580),([54,1,15,48],2580),([54,1,48,15],2580),([54,1,55,8],2580),([54,8,1,55],2580),([54,8,15,48],2580),([54,8,48,15],2580),([54,8,55,1],2580),([54,15,1,48],2580),([54,15,8,48],2580),([54,15,48,1],2580),([54,15,48,8],2580),([54,48,1,15],2580),([54,48,8,15],2580),([54,48,15,1],2580),([54,48,15,8],2580),([54,55,1,8],2580),([54,55,8,1],2580),([59,6,8,62],2666),([59,6,62,8],2666),([59,8,6,62],2666),([59,8,62,6],2666),([59,62,6,8],2666),([59,62,8,6],2666),([49,1,15,62],2884),([49,1,62,15],2884),([49,8,15,62],2884),([49,8,62,15],2884),([49,15,1,62],2884),([49,15,8,62],2884),([49,15,62,1],2884),([49,15,62,8],2884),([49,62,1,15],2884),([49,62,8,15],2884),([49,62,15,1],2884),([49,62,15,8],2884),([9,6,48,55],3236),([9,6,55,48],3236),([9,48,6,55],3236),([9,48,55,6],3236),([9,55,6,48],3236),([9,55,48,6],3236),([14,1,48,55],3236),([14,1,55,48],3236),([14,8,48,55],3236),([14,8,55,48],3236),([14,48,1,55],3236),([14,48,8,55],3236),([14,48,55,1],3236),([14,48,55,8],3236),([14,55,1,48],3236),([14,55,8,48],3236),([14,55,48,1],3236),([14,55,48,8],3236),([49,1,6,62],3540),([49,1,62,6],3540),([49,6,1,62],3540),([49,6,8,62],3540),([49,6,62,1],3540),([49,6,62,8],3540),([49,8,6,62],3540),([49,8,62,6],3540),([49,62,1,6],3540),([49,62,6,1],3540),([49,62,6,8],3540),([49,62,8,6],3540),([31,1,48,55],4790),([31,1,55,48],4790),([31,48,1,55],4790),([31,48,55,1],4790),([31,55,1,48],4790),([31,55,48,1],4790),([49,8,15,55],5464),([49,8,55,15],5464),([49,15,8,55],5464),([49,15,55,8],5464),([49,55,8,15],5464),([49,55,15,8],5464),([49,6,8,55],6120),([49,6,15,48],6120),([49,6,48,15],6120),([49,6,55,8],6120),([49,8,6,55],6120),([49,8,55,6],6120),([49,15,6,48],6120),([49,15,48,6],6120),([49,48,6,15],6120),([49,48,15,6],6120),([49,55,6,8],6120),([49,55,8,6],6120),([3,6,48,62],6800),([3,6,62,48],6800),([3,48,6,62],6800),([3,48,62,6],6800),([3,62,6,48],6800),([3,62,48,6],6800),([24,6,48,55],9380),([24,6,55,48],9380),([24,48,6,55],9380),([24,48,55,6],9380),([24,55,6,48],9380),([24,55,48,6],9380),([39,1,8,62],10364),([39,1,62,8],10364),([39,8,1,62],10364),([39,8,62,1],10364),([39,62,1,8],10364),([39,62,8,1],10364),([39,8,15,48],12944),([39,8,48,15],12944),([39,15,8,48],12944),([39,15,48,8],12944),([39,48,8,15],12944),([39,48,15,8],12944),([60,1,8,55],12944),([60,1,15,48],12944),([60,1,48,15],12944),([60,1,55,8],12944),([60,8,1,55],12944),([60,8,55,1],12944),([60,15,1,48],12944),([60,15,48,1],12944),([60,48,1,15],12944),([60,48,15,1],12944),([60,55,1,8],12944),([60,55,8,1],12944)]
theorem page14 : RealChairScreen.physicalBookTest menus 14 (query 14 book14)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
def book18 : List Slip := [([23,57,1],0),([47,57,1],0),([2,57,55],13430)]
theorem page18 : RealChairScreen.physicalBookTest menus 18 (query 18 book18)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
def book27 : List Slip := [([9,55],0),([9,62],0),([14,48],0),([47,8],0),([49,6],0),([54,1],0),([54,8],0),([58,6],964),([23,48],998),([61,1],4210),([2,62],4542),([16,55],4542)]
theorem page27 : RealChairScreen.physicalBookTest menus 27 (query 27 book27)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
def book10 : List Slip := [([4,58,62,2],0),([24,47,15,40],0),([32,23,55,16],0),([9,61,15,40],3205),([59,58,15,2],3205),([3,58,55,2],4096),([3,58,62,2],4096),([9,23,55,40],4096),([9,23,62,40],4096),([9,58,55,5],4096),([9,58,62,5],4096),([9,61,55,2],4096),([9,61,62,2],4096),([14,58,15,40],4096),([24,23,55,16],4096),([24,23,62,16],4096),([32,47,15,40],4096),([49,23,15,40],4096),([49,58,15,5],4096),([49,61,15,2],4096),([9,47,55,16],4987),([9,47,62,16],4987),([49,47,15,16],4987),([3,61,15,40],7301),([4,58,15,40],7301),([60,58,15,2],7301),([3,61,55,16],8192),([4,58,55,2],8192),([4,58,55,16],8192),([32,23,62,2],8192),([32,23,62,16],8192),([24,47,62,2],9083)]
theorem page10 : RealChairScreen.physicalBookTest menus 10 (query 10 book10)=true := by decide +kernel
def book12 : List Slip := [([23,57],0),([47,57],0)]
theorem page12 : RealChairScreen.physicalBookTest menus 12 (query 12 book12)=true := by decide +kernel
def book22 : List Slip := [([3,60],0),([3,61],0),([4,58],0),([4,59],0),([24,39],0),([24,47],0),([31,32],0),([31,40],0),([32,23],0),([39,16],0),([59,4],0),([59,5],0),([60,2],0),([60,3],0),([9,47],4537),([9,54],4537),([9,61],4537),([32,31],5270),([39,24],5270),([3,59],10240),([4,60],10240),([32,39],10240),([39,32],10240),([59,3],10240),([60,4],10240)]
theorem page22 : RealChairScreen.physicalBookTest menus 22 (query 22 book22)=true := by decide +kernel
def book26 : List Slip := [([3,60],0),([3,61],0),([4,58],0),([4,59],0),([24,47],0),([31,40],0),([32,23],0),([39,16],0),([59,4],0),([59,5],0),([60,2],0),([60,3],0),([24,39],7318),([31,32],7318),([32,31],7318),([39,24],7318),([3,59],12288),([4,60],12288),([9,47],12288),([9,61],12288),([59,3],12288),([60,4],12288)]
theorem page26 : RealChairScreen.physicalBookTest menus 26 (query 26 book26)=true := by decide +kernel
def book32 : List Slip := [([1,62],0),([2,61],0),([5,58],0),([15,48],0),([16,47],0),([23,40],0),([1,61],534),([23,48],651),([8,55],2091),([8,62],5980),([16,55],9117)]
theorem page32 : RealChairScreen.physicalBookTest menus 32 (query 32 book32)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.SparseLedger
open Del8 (Cell Board)
abbrev Charge := Key×ℤ
structure Parcel where
  seats : List RealChairScreen.Pair
  claims : List Charge
deriving Inhabited
structure Bid where
  value : ℤ
  data : Parcel
deriving Inhabited
structure Book where
  key : Key
  options : List Bid
deriving Inhabited
def Parcel.actual (q:Board)(P:Parcel) : Prop := RealChairScreen.physical P.seats q ∧ credit q P.claims
def Parcel.join (P Q:Parcel) : Parcel := ⟨P.seats++Q.seats,P.claims++Q.claims⟩
theorem actualJoin (q:Board)(P Q:Parcel)(p:P.actual q)(r:Q.actual q) : (P.join Q).actual q := by
 constructor
 · intro e he
   rcases List.mem_append.mp he with h|h
   · exact p.1 e h
   · exact r.1 e h
 · intro e he
   rcases List.mem_append.mp he with h|h
   · exact p.2 e h
   · exact r.2 e h
def Bid.cargo (k:Key)(e:Bid) : Parcel := ⟨e.data.seats,(k,e.value)::e.data.claims⟩
def Book.live (q:Board)(b:Book):Prop := ∃e∈b.options,(e.cargo b.key).actual q
def amount (C:List Charge):ℤ := ∑k∈(C.map Prod.fst).toFinset,maxPrice C k
theorem payable (q:Board)(C:List Charge)(p:credit q C)(nonneg:∀k,0≤funds q k)(total:(∑k:Key,funds q k)≤13787) : amount C ≤ 13787 := by
 have b: amount C ≤ ∑k∈(C.map Prod.fst).toFinset,funds q k := sum_le_sum fun k _=>maxPaid q nonneg C p k
 have c:=sum_le_sum_of_subset_of_nonneg (f:=funds q) (subset_univ (C.map Prod.fst).toFinset) (fun k _ _=>nonneg k)
 exact b.trans (c.trans total)
def permits (P E:Parcel):Bool :=
 RealChairScreen.compat P.seats E.seats && decide (amount (P.join E).claims ≤ 13787)
theorem permitted (q:Board)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (nn:∀k,0≤funds q k)(cap:(∑k:Key,funds q k)≤13787)(P E:Parcel)(hp:P.actual q)(he:E.actual q) :
 permits P E=true := by
 have c:=RealChairScreen.compatibleOfBoard q ord P.seats E.seats hp.1 he.1
 have a:=payable q _ (actualJoin q P E hp he).2 nn cap
 simp [permits,c,a]
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.SparseLedger
end
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712
namespace SparsePhysicalSharedRows
open Del8 (Cell Board)
open SparseLedger
theorem printedLookupIsPaid {A B:Type}[DecidableEq A](test:A→B→Bool)(L:List (A×List B))(s:A)
   (signed:L.all (fun e=>e.2.all (test e.1))=true):((L.lookup s).getD []).all (test s)=true:=by
 induction L with
 | nil => rfl
 | cons e t ih =>
   rcases e with ⟨k,v⟩
   obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp signed
   by_cases eq:k=s
   · subst s;simpa [List.lookup] using head
   · have no:(s == k)=false:=by
       apply Bool.eq_false_iff.mpr
       intro b
       exact eq (eq_of_beq b).symm
     simpa only [List.lookup,no] using ih tail
def observed0:List (Cell×List Charge) := []
def observed1:List (Cell×List Charge) := [(18,[(Sum.inl 2,12288)]),(21,[(Sum.inl 2,12288)]),(42,[(Sum.inl 2,12288)]),(45,[(Sum.inl 2,12288)])]
def observed2:List (Cell×List Charge) := [(11,[(Sum.inl 4,12288)]),(12,[(Sum.inl 4,12288)]),(25,[(Sum.inl 4,12288)]),(30,[(Sum.inl 4,12288)]),(33,[(Sum.inl 4,12288)]),(38,[(Sum.inl 4,12288)]),(51,[(Sum.inl 4,12288)]),(52,[(Sum.inl 4,12288)])]
def observed3:List (Cell×List Charge) := [(14,[(Sum.inl 5,4590)])]
def observed4:List (Cell×List Charge) := [(19,[(Sum.inl 6,12288)]),(20,[(Sum.inl 6,12288)]),(26,[(Sum.inl 6,12288)]),(29,[(Sum.inl 6,12288)]),(34,[(Sum.inl 6,12288)]),(37,[(Sum.inl 6,12288)]),(43,[(Sum.inl 6,12288)]),(44,[(Sum.inl 6,12288)])]
def observed5:List (Cell×List Charge) := [(10,[(Sum.inl 7,8192)]),(13,[(Sum.inl 7,8192)]),(14,[(Sum.inl 7,4590)]),(17,[(Sum.inl 7,8192)]),(22,[(Sum.inl 7,8192)]),(41,[(Sum.inl 7,8192)]),(46,[(Sum.inl 7,8192)]),(49,[(Sum.inl 7,7056)]),(50,[(Sum.inl 7,8192)]),(53,[(Sum.inl 7,8192)]),(54,[(Sum.inl 7,9066)])]
def observed6:List (Cell×List Charge) := [(10,[(Sum.inl 8,456)]),(13,[(Sum.inl 8,114)]),(17,[(Sum.inl 8,570)]),(41,[(Sum.inl 8,570)]),(50,[(Sum.inl 8,456)]),(53,[(Sum.inl 8,114)])]
def observed7:List (Cell×List Charge) := [(14,[(Sum.inl 9,3699)]),(31,[(Sum.inr 9,4096)]),(49,[(Sum.inl 9,6165)]),(54,[(Sum.inl 9,8175),(Sum.inr 9,4987)]),(59,[(Sum.inr 9,3205)]),(60,[(Sum.inr 9,3205)])]
def observed8:List (Cell×List Charge) := [(11,[(Sum.inl 10,8192)]),(12,[(Sum.inl 10,8192)]),(19,[(Sum.inl 10,4096)]),(20,[(Sum.inl 10,4096)]),(25,[(Sum.inl 10,8192)]),(26,[(Sum.inl 10,4096)]),(29,[(Sum.inl 10,4096)]),(30,[(Sum.inl 10,8192)]),(33,[(Sum.inl 10,8192)]),(34,[(Sum.inl 10,4096)]),(37,[(Sum.inl 10,4096)]),(38,[(Sum.inl 10,8192)]),(43,[(Sum.inl 10,4096)]),(44,[(Sum.inl 10,4096)]),(51,[(Sum.inl 10,8192)]),(52,[(Sum.inl 10,8192)])]
def observed9:List (Cell×List Charge) := [(11,[(Sum.inr 12,12288)]),(12,[(Sum.inr 12,12288)]),(25,[(Sum.inr 12,12288)]),(30,[(Sum.inl 12,12288)]),(33,[(Sum.inr 12,12288)]),(38,[(Sum.inl 12,12288)]),(51,[(Sum.inr 12,12288)]),(52,[(Sum.inr 12,12288)])]
def observed10:List (Cell×List Charge) := [(3,[(Sum.inr 13,6800)]),(4,[(Sum.inr 13,4134)]),(24,[(Sum.inr 13,9380)]),(31,[(Sum.inr 13,4790)]),(32,[(Sum.inr 13,2010)]),(49,[(Sum.inl 13,38),(Sum.inr 13,2884)]),(54,[(Sum.inl 13,998)]),(59,[(Sum.inr 13,2666)])]
def observed11:List (Cell×List Charge) := [(2,[(Sum.inl 14,4137),(Sum.inr 14,979)]),(3,[(Sum.inl 14,3263),(Sum.inr 14,979)]),(4,[(Sum.inl 14,2121),(Sum.inr 14,2463)]),(5,[(Sum.inl 14,2995),(Sum.inr 14,2463)]),(16,[(Sum.inl 14,3426),(Sum.inr 14,1462)]),(23,[(Sum.inl 14,2376),(Sum.inr 14,2100)]),(24,[(Sum.inl 14,2552),(Sum.inr 14,1462)]),(31,[(Sum.inl 14,1502),(Sum.inr 14,3310)]),(32,[(Sum.inl 14,2552),(Sum.inr 14,1462)]),(39,[(Sum.inl 14,1502),(Sum.inr 14,3310)]),(40,[(Sum.inl 14,1050),(Sum.inr 14,3838)]),(47,[(Sum.inr 14,2238)]),(58,[(Sum.inl 14,659),(Sum.inr 14,1351)]),(59,[(Sum.inr 14,4242)]),(60,[(Sum.inr 14,3182)])]
def observed12:List (Cell×List Charge) := [(24,[(Sum.inr 15,8357)]),(32,[(Sum.inr 15,165)]),(40,[(Sum.inr 15,1125)]),(60,[(Sum.inr 15,8192)])]
def observed13:List (Cell×List Charge) := [(11,[(Sum.inl 16,12288)]),(12,[(Sum.inl 16,12288)]),(25,[(Sum.inr 16,12288)]),(30,[(Sum.inr 16,12288)]),(33,[(Sum.inr 16,12288)]),(38,[(Sum.inr 16,12288)]),(51,[(Sum.inl 16,12288)]),(52,[(Sum.inl 16,12288)])]
def observed14:List (Cell×List Charge) := [(2,[(Sum.inl 17,340),(Sum.inr 17,2)]),(58,[(Sum.inr 17,342)])]
def observed15:List (Cell×List Charge) := [(19,[(Sum.inl 18,12288)]),(20,[(Sum.inl 18,12288)]),(26,[(Sum.inl 18,12288)]),(29,[(Sum.inl 18,12288)]),(34,[(Sum.inl 18,12288)]),(37,[(Sum.inl 18,12288)]),(43,[(Sum.inl 18,12288)]),(44,[(Sum.inl 18,12288)])]
def observed16:List (Cell×List Charge) := [(23,[(Sum.inr 19,891)])]
def observed17:List (Cell×List Charge) := [(2,[(Sum.inl 20,4538),(Sum.inr 20,8966)]),(3,[(Sum.inr 20,342)]),(4,[(Sum.inr 20,342)]),(5,[(Sum.inl 20,13162),(Sum.inr 20,342)]),(16,[(Sum.inl 20,13162)]),(23,[(Sum.inl 20,13162)]),(40,[(Sum.inl 20,13162)]),(47,[(Sum.inl 20,13162)]),(58,[(Sum.inl 20,4538),(Sum.inr 20,8624)]),(61,[(Sum.inl 20,13162)])]
def observed18:List (Cell×List Charge) := [(9,[(Sum.inl 21,5703),(Sum.inr 21,4537)])]
def observed19:List (Cell×List Charge) := [(11,[(Sum.inl 22,6144)]),(12,[(Sum.inl 22,6144)]),(21,[(Sum.inr 22,10240)]),(25,[(Sum.inr 22,6144)]),(30,[(Sum.inl 22,6144)]),(33,[(Sum.inr 22,6144)]),(38,[(Sum.inl 22,6144)]),(45,[(Sum.inr 22,10240)]),(51,[(Sum.inl 22,6144)]),(52,[(Sum.inl 22,6144)])]
def observed20:List (Cell×List Charge) := [(14,[(Sum.inr 25,3540)])]
def observed21:List (Cell×List Charge) := [(2,[(Sum.inl 26,8506),(Sum.inr 26,4542)]),(5,[(Sum.inl 26,2995),(Sum.inr 26,9235)]),(16,[(Sum.inl 26,8734),(Sum.inr 26,4542)]),(23,[(Sum.inl 26,7460),(Sum.inr 26,998)]),(40,[(Sum.inl 26,5256),(Sum.inr 26,4542)]),(47,[(Sum.inl 26,3982)]),(58,[(Sum.inl 26,5028),(Sum.inr 26,964)]),(61,[(Sum.inr 26,4210)])]
def observed22:List (Cell×List Charge) := [(18,[(Sum.inr 28,4096)]),(21,[(Sum.inl 28,4096)]),(42,[(Sum.inr 28,4096)]),(45,[(Sum.inl 28,4096)])]
def observed23:List (Cell×List Charge) := [(10,[(Sum.inl 30,4096)]),(13,[(Sum.inr 30,4096)]),(17,[(Sum.inl 30,4096)]),(18,[(Sum.inl 30,4096),(Sum.inr 30,8192)]),(21,[(Sum.inr 30,12288)]),(22,[(Sum.inl 30,4096)]),(41,[(Sum.inl 30,4096)]),(42,[(Sum.inl 30,4096),(Sum.inr 30,8192)]),(45,[(Sum.inr 30,12288)]),(46,[(Sum.inl 30,4096)]),(50,[(Sum.inl 30,4096)]),(53,[(Sum.inr 30,4096)])]
def observed24:List (Cell×List Charge) := [(6,[(Sum.inr 31,4888)]),(8,[(Sum.inr 15,9684),(Sum.inr 31,2091)]),(15,[(Sum.inl 31,2933),(Sum.inr 15,4538)])]
def observed25:List (Cell×List Charge) := [(11,[(Sum.inl 33,6144)]),(12,[(Sum.inl 33,6144)]),(25,[(Sum.inr 16,6144)]),(30,[(Sum.inr 16,6144)]),(33,[(Sum.inr 16,6144)]),(38,[(Sum.inr 16,6144)]),(51,[(Sum.inl 33,6144)]),(52,[(Sum.inl 33,6144)])]
def observed26:List (Cell×List Charge) := [(14,[(Sum.inl 34,4590)]),(49,[(Sum.inl 34,7056)]),(54,[(Sum.inl 34,9066)])]
def observed27:List (Cell×List Charge) := [(55,[(Sum.inl 39,456),(Sum.inr 19,891)])]
def observed28:List (Cell×List Charge) := [(1,[(Sum.inr 20,1772)]),(8,[(Sum.inr 20,3136)]),(48,[(Sum.inr 20,3050)]),(55,[(Sum.inr 20,342)])]
def observed29:List (Cell×List Charge) := [(3,[(Sum.inl 43,5270)]),(4,[(Sum.inl 43,5270)]),(14,[(Sum.inr 21,4157)]),(24,[(Sum.inr 21,5270)]),(31,[(Sum.inr 21,5270)]),(32,[(Sum.inl 43,5270)]),(39,[(Sum.inl 43,5270)]),(49,[(Sum.inl 43,2518),(Sum.inr 21,4538)]),(54,[(Sum.inl 43,4096),(Sum.inr 21,4537)]),(59,[(Sum.inl 43,5270)]),(60,[(Sum.inl 43,5270)])]
def observed30:List (Cell×List Charge) := [(2,[(Sum.inl 44,1402),(Sum.inr 14,3182)]),(5,[(Sum.inr 14,4242)]),(8,[(Sum.inr 14,2238)]),(15,[(Sum.inl 44,1582),(Sum.inr 14,3578)]),(16,[(Sum.inr 14,3310)]),(23,[(Sum.inr 14,1462)]),(40,[(Sum.inr 14,3310)]),(47,[(Sum.inr 14,1462)]),(55,[(Sum.inl 44,342)]),(58,[(Sum.inr 14,2463)]),(61,[(Sum.inr 14,979)])]
def observed31:List (Cell×List Charge) := [(19,[(Sum.inl 48,12288)]),(20,[(Sum.inl 48,12288)]),(26,[(Sum.inl 48,12288)]),(29,[(Sum.inl 48,12288)]),(34,[(Sum.inl 48,12288)]),(37,[(Sum.inl 48,12288)]),(43,[(Sum.inl 48,12288)]),(44,[(Sum.inl 48,12288)])]
def observed32:List (Cell×List Charge) := [(23,[(Sum.inr 9,4987)]),(47,[(Sum.inr 9,4096)]),(58,[(Sum.inr 9,8192)]),(61,[(Sum.inr 9,8192)])]
def observed33:List (Cell×List Charge) := [(3,[(Sum.inr 12,7318)]),(4,[(Sum.inl 51,7318)]),(14,[(Sum.inr 25,3540)]),(24,[(Sum.inr 25,7318)]),(31,[(Sum.inr 25,7318)]),(32,[(Sum.inr 25,7318)]),(39,[(Sum.inr 25,7318)]),(59,[(Sum.inr 12,7318)]),(60,[(Sum.inl 51,7318)])]
def observed34:List (Cell×List Charge) := [(14,[(Sum.inl 54,4590)]),(49,[(Sum.inl 54,7056)]),(54,[(Sum.inl 54,9066)])]
def observed35:List (Cell×List Charge) := [(10,[(Sum.inl 56,8192)]),(13,[(Sum.inl 56,8192)]),(14,[(Sum.inl 56,4590)]),(17,[(Sum.inr 18,8192)]),(22,[(Sum.inr 18,8192)]),(41,[(Sum.inl 56,8192)]),(46,[(Sum.inl 56,8192)]),(49,[(Sum.inl 56,7056)]),(50,[(Sum.inl 56,8192)]),(53,[(Sum.inl 56,8192)]),(54,[(Sum.inl 56,9066)])]
def observed36:List (Cell×List Charge) := [(10,[(Sum.inl 57,6144)]),(13,[(Sum.inl 57,6144)]),(17,[(Sum.inr 28,6144)]),(22,[(Sum.inr 28,6144)]),(41,[(Sum.inl 57,6144)]),(46,[(Sum.inl 57,6144)]),(50,[(Sum.inl 57,6144)]),(53,[(Sum.inl 57,6144)])]
def observed37:List (Cell×List Charge) := [(15,[(Sum.inr 20,3136)]),(48,[(Sum.inr 20,342)]),(55,[(Sum.inl 62,428),(Sum.inr 20,3050)]),(62,[(Sum.inl 62,898)])]
def observed38:List (Cell×List Charge) := [(55,[(Sum.inl 63,384),(Sum.inr 15,1125),(Sum.inr 31,2091)]),(62,[(Sum.inl 63,1185),(Sum.inr 15,9519)])]
def observed39:List (Cell×List Charge) := [(6,[(Sum.inr 31,4888)]),(8,[(Sum.inr 15,9684),(Sum.inr 31,2091)])]
def observed40:List (Cell×List Charge) := [(2,[(Sum.inl 44,1402),(Sum.inr 14,3182)]),(5,[(Sum.inr 14,4242)]),(8,[(Sum.inr 14,2238)]),(16,[(Sum.inr 14,3310)]),(23,[(Sum.inr 14,1462)]),(40,[(Sum.inr 14,3310)]),(47,[(Sum.inr 14,1462)]),(55,[(Sum.inl 44,342)]),(57,[(Sum.inl 44,808),(Sum.inr 14,4352)]),(58,[(Sum.inr 14,2463)]),(61,[(Sum.inr 14,979)])]
def observed41:List (Cell×List Charge) := [(48,[(Sum.inr 20,342)]),(55,[(Sum.inl 62,428),(Sum.inr 20,3050)]),(57,[(Sum.inl 62,1706),(Sum.inr 20,1772)]),(62,[(Sum.inl 62,898)])]
def observed42:List (Cell×List Charge) := [(55,[(Sum.inl 63,384),(Sum.inr 15,1125),(Sum.inr 31,2091)]),(57,[(Sum.inl 63,1997),(Sum.inr 15,960),(Sum.inr 31,4888)]),(62,[(Sum.inl 63,1185),(Sum.inr 15,9519)])]
def observed43:List (Cell×List Charge) := [(1,[(Sum.inr 20,1772)]),(8,[(Sum.inr 20,3136)]),(48,[(Sum.inr 20,3050)])]
def observed44:List (Cell×List Charge) := [(2,[(Sum.inl 44,1402),(Sum.inr 14,3182)]),(5,[(Sum.inr 14,4242)]),(8,[(Sum.inr 14,2238)]),(15,[(Sum.inl 44,1582),(Sum.inr 14,3578)]),(16,[(Sum.inr 14,3310)]),(23,[(Sum.inr 14,1462)]),(40,[(Sum.inr 14,3310)]),(47,[(Sum.inr 14,1462)]),(57,[(Sum.inl 44,808),(Sum.inr 14,4352)]),(58,[(Sum.inr 14,2463)]),(61,[(Sum.inr 14,979)])]
def observed45:List (Cell×List Charge) := [(15,[(Sum.inr 20,3136)]),(48,[(Sum.inr 20,342)]),(57,[(Sum.inl 62,1706),(Sum.inr 20,1772)]),(62,[(Sum.inl 62,898)])]
def observed46:List (Cell×List Charge) := [(57,[(Sum.inl 63,1997),(Sum.inr 15,960),(Sum.inr 31,4888)]),(62,[(Sum.inl 63,1185),(Sum.inr 15,9519)])]
def observed47:List (Cell×List Charge) := [(14,[(Sum.inl 9,3699)]),(31,[(Sum.inr 9,4096)]),(49,[(Sum.inl 9,6165)]),(59,[(Sum.inr 9,3205)]),(60,[(Sum.inr 9,3205)])]
def observed48:List (Cell×List Charge) := [(3,[(Sum.inr 20,342)]),(4,[(Sum.inr 20,342)])]
def observed49:List (Cell×List Charge) := [(5,[(Sum.inl 26,2995),(Sum.inr 26,9235)]),(23,[(Sum.inl 26,7460),(Sum.inr 26,998)]),(40,[(Sum.inl 26,5256),(Sum.inr 26,4542)]),(47,[(Sum.inl 26,3982)]),(58,[(Sum.inl 26,5028),(Sum.inr 26,964)]),(61,[(Sum.inr 26,4210)])]
def observed50:List (Cell×List Charge) := [(62,[(Sum.inr 11,798)])]
def observed51:List (Cell×List Charge) := [(2,[(Sum.inl 44,1402),(Sum.inr 14,3182)]),(5,[(Sum.inr 14,4242)]),(8,[(Sum.inr 14,2238)]),(15,[(Sum.inl 44,1582),(Sum.inr 14,3578)]),(16,[(Sum.inr 14,3310)]),(23,[(Sum.inr 14,1462)]),(40,[(Sum.inr 14,3310)]),(47,[(Sum.inr 14,1462)]),(55,[(Sum.inl 44,342)]),(57,[(Sum.inl 44,808),(Sum.inr 14,4352)]),(58,[(Sum.inr 14,2463)]),(61,[(Sum.inr 14,979)])]
def observed52:List (Cell×List Charge) := [(15,[(Sum.inr 20,3136)]),(48,[(Sum.inr 20,342)]),(55,[(Sum.inl 62,428),(Sum.inr 20,3050)]),(57,[(Sum.inl 62,1706),(Sum.inr 20,1772)])]
def observed53:List (Cell×List Charge) := [(55,[(Sum.inl 63,384),(Sum.inr 15,1125),(Sum.inr 31,2091)]),(57,[(Sum.inl 63,1997),(Sum.inr 15,960),(Sum.inr 31,4888)])]
end SparsePhysicalSharedRows
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
def ledgerRows : Array (List (Cell×List Charge)) := #[SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed1,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed2,SparsePhysicalSharedRows.observed3,SparsePhysicalSharedRows.observed4,SparsePhysicalSharedRows.observed5,SparsePhysicalSharedRows.observed6,SparsePhysicalSharedRows.observed7,SparsePhysicalSharedRows.observed8,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed9,SparsePhysicalSharedRows.observed10,SparsePhysicalSharedRows.observed11,SparsePhysicalSharedRows.observed12,SparsePhysicalSharedRows.observed13,SparsePhysicalSharedRows.observed14,SparsePhysicalSharedRows.observed15,SparsePhysicalSharedRows.observed16,SparsePhysicalSharedRows.observed17,SparsePhysicalSharedRows.observed18,SparsePhysicalSharedRows.observed19,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed20,SparsePhysicalSharedRows.observed21,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed22,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed23,SparsePhysicalSharedRows.observed24,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed25,SparsePhysicalSharedRows.observed26,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed27,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed28,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed29,SparsePhysicalSharedRows.observed30,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed31,SparsePhysicalSharedRows.observed32,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed33,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed34,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed35,SparsePhysicalSharedRows.observed36,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed37,SparsePhysicalSharedRows.observed38]
def stamps (i s:Cell):List Charge := ((ledgerRows[i.val]!).lookup s).getD []
def checkOne (i s:Cell)(a:Charge):Bool := match a.1 with
 | Sum.inl k=>decide (k=i ∧ a.2 ≤ PhysicalPayroll.fee 2 i s)
 | Sum.inr k=>decide (a.2 ≤ extra (k.val+1) i s)
def honest (j:Fin 8):Prop := ∀i:Cell,i.val/8=j.val → ∀s:Cell, (stamps i s).all (checkOne i s)=true
instance (j:Fin 8):Decidable (honest j) := by unfold honest;infer_instance
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
theorem actuallyPrinted:∀i:Cell, (ledgerRows[i.val]!).all (fun e=>e.2.all (checkOne i e.1))=true:=by decide +kernel
theorem tariffs (i s:Cell) : (stamps i s).all (checkOne i s)=true :=
 SparsePhysicalSharedRows.printedLookupIsPaid (checkOne i) _ s (actuallyPrinted i)
theorem stampsPaid (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (i:Cell):SparseLedger.credit q (stamps i (q i)) := by
 intro a h
 have paid:=List.all_eq_true.mp (tariffs i (q i)) a h
 rcases a with ⟨k,v⟩
 cases k with
 | inl z=>
   obtain ⟨e,b⟩:=of_decide_eq_true paid
   subst z
   exact b
 | inr z=>
   have a:v ≤ extra (z.val+1) i (q i):=of_decide_eq_true paid
   have mem:z.val+1∈DS:=Finset.mem_Icc.mpr ⟨by omega,by omega⟩
   have b:=allBills q pin ord fit (z.val+1) mem i
   change v ≤ _ - _
   omega
def parcel (P:List RealChairScreen.Pair) : Parcel := ⟨P,P.flatMap fun p=>stamps p.1 p.2⟩
theorem truth (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (P:List RealChairScreen.Pair)(hp:RealChairScreen.physical P q):(parcel P).actual q := by
 refine ⟨hp,?_⟩
 intro e he
 obtain ⟨p,hp',he'⟩:=List.mem_flatMap.mp he
 rw [←hp p hp'] at he'
 exact stampsPaid q pin ord fit p.1 e he'
def donation (d:ℕ)(u:Slip):Bid := ⟨u.2, parcel ((owners d).zip u.1)⟩
def ticket (d:ℕ):Key := Sum.inr ⟨(d-1)%32, Nat.mod_lt _ (by decide)⟩
def printedBook (d:ℕ)(U:List Slip):Book := ⟨ticket d,U.map (donation d)⟩
theorem liveBook (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (d:ℕ)(hd:d∈DS)(U:List Slip)(a:authentic q d U):(printedBook d U).live q := by
 let u:Slip:=((owners d).map q,PacketSix.invoiceExcess q d)
 have h:=truth q pin ord fit _ (RealChairScreen.truePrintedTuple q (owners d))
 refine ⟨donation d u,List.mem_map.mpr ⟨u,a,rfl⟩,h.1,?_⟩
 intro c hc
 change c ∈ (ticket d,u.2)::(parcel ((owners d).zip u.1)).claims at hc
 rcases List.mem_cons.mp hc with eq|hc
 · subst c
   have bounds:=Finset.mem_Icc.mp hd
   have eq:(d-1)%32+1=d:=by omega
   change PacketSix.invoiceExcess q d ≤ PacketSix.invoiceExcess q ((d-1)%32+1)
   rw [eq]
 · exact h.2 c hc
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
def K10 : Book := printedBook 10 book10
def K12 : Book := printedBook 12 book12
def K14 : Book := printedBook 14 book14
def K18 : Book := printedBook 18 book18
def K22 : Book := printedBook 22 book22
def K26 : Book := printedBook 26 book26
def K27 : Book := printedBook 27 book27
def K32 : Book := printedBook 32 book32
def starting : Parcel := ⟨[(35,57)],[]⟩
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
theorem eq10 : printedBook 10 book10=K10:=by rfl
theorem eq12 : printedBook 12 book12=K12:=by rfl
theorem eq14 : printedBook 14 book14=K14:=by rfl
theorem eq18 : printedBook 18 book18=K18:=by rfl
theorem eq22 : printedBook 22 book22=K22:=by rfl
theorem eq26 : printedBook 26 book26=K26:=by rfl
theorem eq27 : printedBook 27 book27=K27:=by rfl
theorem eq32 : printedBook 32 book32=K32:=by rfl
theorem startEq : parcel [(35,57)] = starting := by rfl
theorem collect {α:Type}(p:α→Prop)(a10 a12 a14 a18 a22 a26 a27 a32:α)(h10:p a10)(h12:p a12)(h14:p a14)(h18:p a18)(h22:p a22)(h26:p a26)(h27:p a27)(h32:p a32) : ∀u∈(#[a10,a12,a14,a18,a22,a26,a27,a32] : Array α),p u := by
 intro u h
 have hl:u∈[a10,a12,a14,a18,a22,a26,a27,a32] := by simpa using h
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
 rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
theorem offers (q:Board)(pin:realPins q)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)(high:137618≤OriginalGridArithmetic.original q)(sel:q 35=57) : starting.actual q ∧ ∀b∈(#[K10,K12,K14,K18,K22,K26,K27,K32] : Array Book), b.live q := by
 have hs:RealChairScreen.physical [(35,57)] q:=by intro e he;simp only [List.mem_singleton] at he;subst e;exact sel
 let one: ∀d∈DS, d∈short → ∀U:List Slip,RealChairScreen.physicalBookTest menus d (query d U)=true → (printedBook d U).live q := fun d hd sh U h=>liveBook q pin ord fit d hd U (realBook q pin ord fit high sel d hd sh U h)
 have p10:K10.live q := eq10 ▸ one 10 (by decide) (by decide) book10 page10
 have p12:K12.live q := eq12 ▸ one 12 (by decide) (by decide) book12 page12
 have p14:K14.live q := eq14 ▸ one 14 (by decide) (by decide) book14 page14
 have p18:K18.live q := eq18 ▸ one 18 (by decide) (by decide) book18 page18
 have p22:K22.live q := eq22 ▸ one 22 (by decide) (by decide) book22 page22
 have p26:K26.live q := eq26 ▸ one 26 (by decide) (by decide) book26 page26
 have p27:K27.live q := eq27 ▸ one 27 (by decide) (by decide) book27 page27
 have p32:K32.live q := eq32 ▸ one 32 (by decide) (by decide) book32 page32
 exact ⟨startEq ▸ truth q pin ord fit _ hs,collect (fun b:Book=>b.live q) K10 K12 K14 K18 K22 K26 K27 K32 p10 p12 p14 p18 p22 p26 p27 p32⟩
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
def nineOwners : List Cell := [8,17,26,35,44,53,62]
def nineVal (S:List Cell):ℤ :=
 let X:=(S.map Del8.x).sum
 let Y:=(S.map Del8.y).sum
 1536*(X^2+Y^2)+57*Y-3015
theorem ninthExcess (q:Board):
 PacketSix.invoiceExcess q 9=nineVal (nineOwners.map q) := by
 have set9:Del8.labels 9=({8,17,26,35,44,53,62}:Finset Cell):=by decide +kernel
 have px (v:Cell→ℤ):LongBoundary.center q 9 v=((nineOwners.map q).map v).sum := by
   dsimp [LongBoundary.center]
   rw [set9]
   simp [nineOwners,add_assoc]
 have zero : LongBoundary.anchor 9 Del8.y=0 := by decide +kernel
 have fl:floor 9=3015:= by decide +kernel
 unfold PacketSix.invoiceExcess
 rw [LongBoundary.twoCoordinates q (by decide : 9∈LongParity.long),px,px,fl]
 unfold nineVal TwoNeighbors.energy LongBoundary.rt LongBoundary.slope
 rw [zero];norm_num [show Nat.totient 9=6 by decide] <;> ring
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
def sixStems : List (List Cell) := [[23,54,57,1],[23,61,57,1],[47,54,57,1],[47,61,57,1],[2,9,57,55],[2,16,57,55]]
def nineRows : List Slip := [([10,2,16,57,61,55,15],0),([10,23,54,57,16,1,55],0),([10,23,61,57,2,1,62],0),([10,23,61,57,58,1,6],0),([10,47,54,57,40,1,15],0),([13,2,16,57,58,55,15],0),([17,2,9,57,61,55,15],0),([17,2,16,57,15,55,62],0),([17,2,16,57,62,55,15],0),([17,23,54,57,2,1,62],0),([17,23,54,57,58,1,6],0),([17,23,61,57,2,1,55],0),([22,2,9,57,23,55,48],0),([22,2,16,57,58,55,6],0),([41,2,16,57,47,55,6],0),([41,47,61,57,2,1,15],0),([46,2,9,57,40,55,15],0),([46,2,9,57,47,55,8],0),([46,2,16,57,47,55,1],0),([50,23,54,57,16,1,15],0),([50,47,61,57,2,1,6],0),([53,2,9,57,47,55,1],0),([10,2,16,57,15,55,62],114),([10,2,16,57,23,55,62],114),([10,2,16,57,62,55,15],114),([10,23,61,57,58,1,15],114),([13,23,54,57,61,1,8],114),([13,23,61,57,8,1,62],114),([13,23,61,57,62,1,8],114),([13,47,54,57,5,1,48],114),([13,47,61,57,40,1,6],114),([17,2,9,57,15,55,62],114),([17,2,9,57,23,55,62],114),([17,2,9,57,62,55,15],114),([17,23,54,57,58,1,15],114),([22,2,16,57,58,55,15],114),([22,23,61,57,5,1,48],114),([41,2,9,57,47,55,6],114),([41,47,54,57,2,1,15],114),([46,2,9,57,47,55,1],114),([46,47,61,57,5,1,8],114),([50,47,54,57,2,1,6],114),([53,23,61,57,16,1,6],114),([53,47,54,57,5,1,8],114),([10,23,54,57,8,1,62],12174),([10,23,54,57,16,1,62],12174),([10,23,54,57,62,1,8],12174),([10,23,61,57,8,1,55],12174),([10,23,61,57,15,1,48],12174),([10,23,61,57,16,1,55],12174),([10,23,61,57,48,1,15],12174),([10,23,61,57,55,1,8],12174),([10,47,54,57,6,1,48],12174),([10,47,54,57,40,1,6],12174),([10,47,54,57,48,1,6],12174),([17,2,16,57,6,55,62],12174),([17,2,16,57,61,55,15],12174),([17,2,16,57,62,55,6],12174),([17,23,54,57,8,1,55],12174),([17,23,54,57,15,1,48],12174),([17,23,54,57,16,1,55],12174),([17,23,54,57,48,1,15],12174),([17,23,54,57,55,1,8],12174),([17,23,61,57,2,1,62],12174),([17,23,61,57,58,1,6],12174),([22,2,9,57,8,55,62],12174),([22,2,9,57,16,55,62],12174),([22,2,9,57,62,55,8],12174),([22,2,16,57,1,55,62],12174),([22,2,16,57,15,55,48],12174),([22,2,16,57,23,55,48],12174),([22,2,16,57,48,55,15],12174),([22,2,16,57,62,55,1],12174),([22,23,54,57,58,1,8],12174),([41,47,54,57,8,1,15],12174),([41,47,54,57,15,1,8],12174),([41,47,61,57,2,1,6],12174),([46,2,9,57,6,55,48],12174),([46,2,9,57,40,55,6],12174),([46,2,9,57,48,55,6],12174),([46,47,54,57,2,1,8],12174),([50,23,61,57,8,1,15],12174),([50,23,61,57,15,1,8],12174),([50,23,61,57,16,1,15],12174),([50,47,54,57,6,1,8],12174),([50,47,54,57,8,1,6],12174),([10,2,16,57,6,55,62],12288),([10,2,16,57,62,55,6],12288),([10,23,54,57,8,1,55],12288),([10,23,54,57,15,1,48],12288),([10,23,54,57,48,1,15],12288),([10,23,54,57,55,1,8],12288),([10,47,54,57,8,1,55],12288),([10,47,54,57,15,1,48],12288),([10,47,54,57,48,1,15],12288),([10,47,54,57,55,1,8],12288),([13,23,61,57,5,1,48],12288),([13,47,61,57,5,1,48],12288),([17,2,9,57,6,55,62],12288),([17,2,9,57,62,55,6],12288),([17,2,16,57,23,55,62],12288),([17,23,61,57,58,1,15],12288),([22,2,9,57,1,55,62],12288),([22,2,9,57,15,55,48],12288),([22,2,9,57,48,55,15],12288),([22,2,9,57,62,55,1],12288),([41,2,9,57,6,55,62],12288),([41,2,9,57,62,55,6],12288),([41,47,54,57,2,1,6],12288),([46,2,9,57,1,55,62],12288),([46,2,9,57,15,55,48],12288),([46,2,9,57,48,55,15],12288),([46,2,9,57,62,55,1],12288),([50,23,54,57,8,1,15],12288),([50,23,54,57,15,1,8],12288),([50,47,54,57,8,1,15],12288),([50,47,54,57,15,1,8],12288),([53,23,61,57,5,1,8],12288),([53,47,61,57,5,1,8],12288),([10,2,9,57,61,55,15],12402),([10,23,54,57,2,1,62],12402),([10,23,54,57,58,1,6],12402),([10,23,61,57,2,1,55],12402),([10,47,54,57,2,1,62],12402),([10,47,54,57,58,1,6],12402),([10,47,61,57,2,1,55],12402),([13,2,9,57,58,55,15],12402),([13,23,61,57,6,1,48],12402),([13,23,61,57,16,1,62],12402),([13,23,61,57,48,1,6],12402),([13,47,61,57,6,1,48],12402),([13,47,61,57,48,1,6],12402),([17,2,16,57,47,55,15],12402),([17,23,54,57,2,1,55],12402),([17,47,54,57,2,1,55],12402),([22,2,9,57,58,55,6],12402),([41,2,16,57,23,55,15],12402),([41,2,16,57,47,55,15],12402),([41,23,54,57,2,1,55],12402),([46,2,9,57,58,55,6],12402),([50,2,16,57,23,55,6],12402),([50,2,16,57,47,55,6],12402),([50,23,61,57,2,1,15],12402),([50,47,61,57,2,1,15],12402),([53,23,61,57,6,1,8],12402),([53,23,61,57,8,1,6],12402),([53,47,61,57,6,1,8],12402),([53,47,61,57,8,1,6],12402),([10,2,9,57,23,55,62],12516),([10,23,54,57,58,1,15],12516),([10,47,54,57,2,1,55],12516),([13,23,54,57,8,1,62],12516),([13,23,54,57,16,1,62],12516),([13,23,54,57,62,1,8],12516),([13,23,61,57,8,1,55],12516),([13,23,61,57,15,1,48],12516),([13,23,61,57,16,1,55],12516),([13,23,61,57,48,1,15],12516),([13,23,61,57,55,1,8],12516),([13,47,54,57,6,1,48],12516),([13,47,54,57,40,1,6],12516),([13,47,54,57,48,1,6],12516),([17,23,61,57,5,1,62],12516),([22,2,9,57,58,55,15],12516),([22,23,54,57,61,1,8],12516),([22,23,61,57,6,1,48],12516),([22,23,61,57,48,1,6],12516),([41,2,9,57,47,55,15],12516),([41,47,61,57,5,1,6],12516),([46,47,54,57,5,1,8],12516),([46,47,61,57,6,1,8],12516),([46,47,61,57,8,1,6],12516),([50,2,9,57,47,55,6],12516),([50,2,16,57,23,55,15],12516),([50,47,54,57,2,1,15],12516),([53,23,61,57,8,1,15],12516),([53,23,61,57,15,1,8],12516),([53,23,61,57,16,1,15],12516),([53,47,54,57,6,1,8],12516),([53,47,54,57,8,1,6],12516)]
def stem (A B:List Cell):List Cell := [A[0]!,B[0]!,A[1]!,A[2]!]
def common (A B:List Cell):Prop := A[2]! = B[1]! ∧ (stem A B).Nodup
instance (A B:List Cell):Decidable (common A B) := by unfold common;infer_instance
theorem stemBook : ∀u∈book18,∀v∈book27, common u.1 v.1 → stem u.1 v.1 ∈ sixStems := by decide +kernel
def expandNine (S:List Cell)(a b c:Cell):List Cell := [a,S[0]!,S[1]!,S[2]!,b,S[3]!,c]
def inside9 (T:List Cell):Bool := if T.Nodup ∧ nineVal T≤13787 then decide ((T,nineVal T)∈nineRows) else true
def ninthSheet (S:List Cell):Bool :=
 (menus 8).all fun a=>(menus 44).all fun b=>(menus 62).all fun c=>inside9 (expandNine S a b c)
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.SparseLedger
open Del8 (Cell Board)
structure Frame where
 bank : ℕ
 next : List ℕ
deriving Inhabited
def indices (P:Parcel)(b:Book) : List ℕ :=
 (List.range b.options.length).filter fun j=>permits P (b.options[j]!.cargo b.key)
def takeRow (P:Parcel)(b:Book)(j:ℕ):Parcel := P.join (b.options[j]!.cargo b.key)
theorem genuineIndex (q:Board)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (nn:∀k,0≤funds q k)(cap:(∑k:Key,funds q k)≤13787)(P:Parcel)(b:Book)(hp:P.actual q)(hb:b.live q) :
 ∃j∈indices P b,(takeRow P b j).actual q := by
 obtain ⟨e,he,ae⟩:=hb
 obtain ⟨j,hj,hget⟩:=List.getElem_of_mem he
 have eq:b.options[j]! = e := by simpa [getElem!_pos, hj] using hget
 refine ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,?_⟩,?_⟩
 · rw [eq];exact permitted q ord nn cap P _ hp ae
 · unfold takeRow
   rw [eq];exact actualJoin q _ _ hp ae
def branches (pred:ℕ→ℕ→Bool):List ℕ→List ℕ→Bool
 | [],[]=>true
 | i::u,j::v=>pred i j && branches pred u v
 | _,_=>false
theorem follows (pred:ℕ→ℕ→Bool)(a c:List ℕ)(h:branches pred a c=true)
 (j:ℕ)(hj:j∈a):∃k∈c,pred j k=true := by
 induction a generalizing c with
 | nil=>cases hj
 | cons i t ih=>
   cases c with
   | nil=>cases h
   | cons k ts=>
     obtain ⟨yes,tail⟩:=Bool.and_eq_true_iff.mp h
     rcases List.mem_cons.mp hj with eq|hit
     · subst j;exact ⟨k,.head _,yes⟩
     · obtain ⟨l,hl,p⟩:=ih ts tail hit
       exact ⟨l,.tail _ hl,p⟩
def verify : ℕ→Array Frame→ Array Book→Parcel→ℕ→Bool
 | 0,_,_,_,_=>false
 | n+1,T,B,P,i=>
   match T[i]? with
   | none=>false
   | some f=>
     match B[f.bank]? with
     | none=>false
     | some b=>branches (fun s j=>verify n T B (takeRow P b s) j) (indices P b) f.next
theorem invariant (q:Board)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (nn:∀k,0≤funds q k)(cap:(∑k:Key,funds q k)≤13787)(T:Array Frame)(B:Array Book)
 (hb:∀b∈B,b.live q)(n:ℕ)(P:Parcel)(p:P.actual q)(i:ℕ) : verify n T B P i=false := by
 induction n generalizing P i with
 | zero=>rfl
 | succ n ih=>
   apply Bool.eq_false_iff.mpr
   intro yes
   rw [verify] at yes
   split at yes
   · cases yes
   · rename_i f hf
     split at yes
     · cases yes
     · rename_i b he
       have bmem:b∈B:=by
         obtain ⟨z,h⟩:=Array.getElem?_eq_some_iff.mp he
         exact h ▸ Array.getElem_mem z
       obtain ⟨j,hj,paid⟩:=genuineIndex q ord nn cap P b p (hb b bmem)
       obtain ⟨k,_,v⟩:=follows _ _ _ yes j hj
       have no:=ih (takeRow P b j) paid k
       rw [no] at v
       contradiction
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.SparseLedger
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
def K9 : Book := ⟨Sum.inr 8,nineRows.map fun a=>⟨a.2,parcel (nineOwners.zip a.1)⟩⟩
def printed : Array Frame := #[⟨2,[1,45]⟩,⟨4,[2,44]⟩,⟨7,[3,41]⟩,⟨8,[4,21,36,39,40]⟩,⟨1,[5,7,9,14,15,20]⟩,⟨0,[6]⟩,⟨3,[]⟩,⟨0,[8]⟩,⟨3,[]⟩,⟨0,[10,12]⟩,⟨5,[11]⟩,⟨6,[]⟩,⟨5,[13]⟩,⟨6,[]⟩,⟨0,[]⟩,⟨0,[16,18]⟩,⟨5,[17]⟩,⟨6,[]⟩,⟨5,[19]⟩,⟨6,[]⟩,⟨0,[]⟩,⟨1,[22,27,29,31,32,35]⟩,⟨0,[23]⟩,⟨6,[24]⟩,⟨3,[25,26]⟩,⟨5,[]⟩,⟨5,[]⟩,⟨0,[28]⟩,⟨3,[]⟩,⟨0,[30]⟩,⟨3,[]⟩,⟨0,[]⟩,⟨0,[33]⟩,⟨5,[34]⟩,⟨6,[]⟩,⟨0,[]⟩,⟨0,[37,38]⟩,⟨1,[]⟩,⟨3,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨8,[42,43]⟩,⟨1,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨4,[46,84]⟩,⟨7,[47,80]⟩,⟨8,[48,58,73,77,78]⟩,⟨1,[49,51,54,55,56,57]⟩,⟨0,[50]⟩,⟨3,[]⟩,⟨0,[52,53]⟩,⟨3,[]⟩,⟨3,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨1,[59,64,66,69,70,72]⟩,⟨0,[60,62]⟩,⟨5,[61]⟩,⟨6,[]⟩,⟨5,[63]⟩,⟨6,[]⟩,⟨0,[65]⟩,⟨3,[]⟩,⟨0,[67,68]⟩,⟨3,[]⟩,⟨3,[]⟩,⟨0,[]⟩,⟨0,[71]⟩,⟨3,[]⟩,⟨0,[]⟩,⟨0,[74,75,76]⟩,⟨1,[]⟩,⟨1,[]⟩,⟨3,[]⟩,⟨0,[]⟩,⟨1,[79]⟩,⟨3,[]⟩,⟨8,[81,82]⟩,⟨1,[]⟩,⟨0,[83]⟩,⟨1,[]⟩,⟨0,[]⟩]
def library : Array Book := #[K9,K10,K12,K14,K18,K22,K26,K27,K32]
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
theorem sheet0 : ninthSheet [23,54,57,1]=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
theorem sheet1 : ninthSheet [23,61,57,1]=true := by decide +kernel
theorem sheet2 : ninthSheet [47,54,57,1]=true := by decide +kernel
theorem sheet3 : ninthSheet [47,61,57,1]=true := by decide +kernel
theorem sheet4 : ninthSheet [2,9,57,55]=true := by decide +kernel
theorem sheet5 : ninthSheet [2,16,57,55]=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
theorem allPrintedNine (S:List Cell)(h:S∈sixStems):ninthSheet S=true := by
 simp only [sixStems,List.mem_cons,List.mem_nil_iff,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl
 · exact sheet0
 · exact sheet1
 · exact sheet2
 · exact sheet3
 · exact sheet4
 · exact sheet5
theorem ninthAffordable (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(sel:q 35=57):
 (nineOwners.map q,PacketSix.invoiceExcess q 9)∈nineRows := by
 let a:Slip:=((owners 18).map q,PacketSix.invoiceExcess q 18)
 let b:Slip:=((owners 27).map q,PacketSix.invoiceExcess q 27)
 have aa:a∈book18:=realBook q pin ord fit high sel 18 (by decide) (by decide) book18 page18
 have bb:b∈book27:=realBook q pin ord fit high sel 27 (by decide) (by decide) book27 page27
 have nodup4:([17,26,35,53]:List Cell).Nodup:=by decide
 have ab:common a.1 b.1:=⟨rfl,nodup4.map q.injective⟩
 have stemOkay:=allPrintedNine _ (stemBook a aa b bb ab)
 have menusOkay:=actualMenu q pin ord fit high sel
 have cut:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp stemOkay _ (menusOkay 8)) _ (menusOkay 44)) _ (menusOkay 62)
 change inside9 (nineOwners.map q)=true at cut
 have cap:=PacketSix.envelope q pin ord fit high {9} (by decide)
 simp only [Finset.sum_singleton,ninthExcess] at cap
 have nd:nineOwners.Nodup:=by decide
 have condition: (nineOwners.map q).Nodup ∧ nineVal (nineOwners.map q)≤13787:=⟨nd.map q.injective,cap⟩
 rw [ninthExcess]
 exact of_decide_eq_true (by simpa only [inside9,if_pos condition] using cut)
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
def ninthBid (u:Slip) : Bid := ⟨u.2, parcel (nineOwners.zip u.1)⟩
def exactNinth : Book := ⟨Sum.inr 8,nineRows.map ninthBid⟩
theorem ninthEquals : exactNinth=K9 := by rfl
theorem realNinthBook (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(sel:q 35=57):K9.live q := by
 rw [←ninthEquals]
 let u:Slip:=(nineOwners.map q,PacketSix.invoiceExcess q 9)
 have mem:u∈nineRows:=ninthAffordable q pin ord fit high sel
 have a:=truth q pin ord fit _ (RealChairScreen.truePrintedTuple q nineOwners)
 refine ⟨ninthBid u,List.mem_map.mpr ⟨u,mem,rfl⟩,a.1,?_⟩
 intro c hc
 change c∈(Sum.inr 8,u.2)::(parcel (nineOwners.zip u.1)).claims at hc
 rcases List.mem_cons.mp hc with eq|hc
 · subst c;exact le_rfl
 · exact a.2 c hc
theorem prependNinth {α:Type}(p:α→Prop)(z a b c d e f g h:α)
 (first:p z)(rest:∀x∈(#[a,b,c,d,e,f,g,h]:Array α),p x):
 ∀x∈(#[z,a,b,c,d,e,f,g,h]:Array α),p x := by
 intro x hx
 have mem:x∈z::[a,b,c,d,e,f,g,h] := by simpa using hx
 rcases List.mem_cons.mp mem with rfl|m
 · exact first
 · apply rest;simpa using m
theorem allNinthAndShort (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(sel:q 35=57):starting.actual q ∧ ∀b∈library,b.live q:=by
 obtain ⟨p,h⟩:=offers q pin ord fit high sel
 exact ⟨p,prependNinth (fun b:Book=>b.live q) K9 K10 K12 K14 K18 K22 K26 K27 K32 (realNinthBook q pin ord fit high sel) h⟩
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.SparseLedger.Fast
open Del8 (Cell Board)
def successor (a:Cell) : ℕ := (#[36,64,64,64,64,64,48,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,63,64,64,64,64,40,64,64,64,42,64,46,64,64,64,52,64,64,64,64,64,58,64,64,64,64,64,60,64,64,64,64,64] : Array ℕ)[a.val]!
theorem successorHit : ∀a b:Cell, (successor a = b.val ↔ (a,b)∈TwentyFourCanonicalOriginalRows.edges) := by decide +kernel
def good (a b:RealChairScreen.Pair) : Bool :=
 decide ((a.1=b.1 ↔ a.2=b.2) ∧ (successor a.1=b.1.val → a.2<b.2) ∧ (successor b.1=a.1.val→b.2<a.2))
def agree (A B:List RealChairScreen.Pair) : Bool := A.all fun a=> B.all fun b=>good a b
theorem agreeActual (q:Board)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(A B:List RealChairScreen.Pair)(pa:RealChairScreen.physical A q)(pb:RealChairScreen.physical B q) : agree A B=true := by
 apply List.all_eq_true.mpr
 intro a ha
 apply List.all_eq_true.mpr
 intro b hb
 apply decide_eq_true
 rw [←pa _ ha,←pb _ hb]
 exact ⟨q.injective.eq_iff.symm,fun h=>ord _ ((successorHit _ _).mp h),fun h=>ord _ ((successorHit _ _).mp h)⟩
def canPay (P E:Parcel):Bool :=
 agree P.seats E.seats && decide (amount (P.join E).claims ≤ 13787)
theorem canPayActual (q:Board)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (nn:∀k,0≤funds q k)(cap:(∑k:Key,funds q k)≤13787)(P E:Parcel)(hp:P.actual q)(he:E.actual q) : canPay P E=true := by
 exact Bool.and_eq_true_iff.mpr ⟨agreeActual q ord _ _ hp.1 he.1,decide_eq_true (payable q _ (actualJoin q P E hp he).2 nn cap)⟩
def rows (P:Parcel)(key:Key) : List Bid→ℕ→List ℕ
 | [],_=>[]
 | e::t,i=>if canPay P (e.cargo key) then i :: rows P key t (i+1) else rows P key t (i+1)
theorem rowLocated (P:Parcel)(key:Key)(L:List Bid)(i j:ℕ)(hj:j<L.length)(ok:canPay P (L[j].cargo key)=true) : i+j∈rows P key L i := by
 induction L generalizing i j with
 | nil=>simp at hj
 | cons a t ih=>
  cases j with
  | zero=>
    change canPay P (a.cargo key)=true at ok
    simp [rows,ok]
  | succ j=>
    have h:j<t.length:=by simpa using hj
    have mem:=ih (i+1) j h ok
    have e:i+(j+1)=(i+1)+j:=by omega
    rw [rows,e]
    split
    · exact List.mem_cons_of_mem _ mem
    · exact mem
def indices (P:Parcel)(b:Book):List ℕ := rows P b.key b.options 0
theorem actualRow (q:Board)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (nn:∀k,0≤funds q k)(cap:(∑k:Key,funds q k)≤13787)(P:Parcel)(b:Book)(hp:P.actual q)(hb:b.live q):
 ∃j∈indices P b,(takeRow P b j).actual q := by
 obtain ⟨e,he,ae⟩:=hb
 obtain ⟨j,hj,hget⟩:=List.getElem_of_mem he
 have eq:b.options[j]! = e := by simpa [getElem!_pos, hj] using hget
 have yes:canPay P (b.options[j].cargo b.key)=true := by
   rw [hget]
   exact canPayActual q ord nn cap P _ hp ae
 have m:=rowLocated P b.key b.options 0 j hj yes
 refine ⟨j,by simpa [indices] using m,?_⟩
 unfold takeRow
 rw [eq]
 exact actualJoin q _ _ hp ae
def verify : ℕ→Array Frame→ Array Book→Parcel→ℕ→Bool
 | 0,_,_,_,_=>false
 | n+1,T,B,P,i=>
   match T[i]? with
   | none=>false
   | some f=>
     match B[f.bank]? with
     | none=>false
     | some b=>branches (fun s j=>verify n T B (takeRow P b s) j) (indices P b) f.next
theorem invariant (q:Board)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (nn:∀k,0≤funds q k)(cap:(∑k:Key,funds q k)≤13787)(T:Array Frame)(B:Array Book)
 (hb:∀b∈B,b.live q)(n:ℕ)(P:Parcel)(p:P.actual q)(i:ℕ) : verify n T B P i=false := by
 induction n generalizing P i with
 | zero=>rfl
 | succ n ih=>
   apply Bool.eq_false_iff.mpr
   intro yes
   rw [verify] at yes
   split at yes
   · cases yes
   · rename_i f hf
     split at yes
     · cases yes
     · rename_i b he
       have bmem:b∈B:=by
         obtain ⟨z,h⟩:=Array.getElem?_eq_some_iff.mp he
         exact h ▸ Array.getElem_mem z
       obtain ⟨j,hj,paid⟩:=actualRow q ord nn cap P b p (hb b bmem)
       obtain ⟨k,_,v⟩:=follows _ _ _ yes j hj
       have no:=ih (takeRow P b j) paid k
       rw [no] at v
       contradiction
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.SparseLedger.Fast
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.SparseLedger
open Del8 (Cell Board)
def marginalCash : List (Key×ℤ) → ℤ
 | []=>0
 | a::rest=>marginalCash rest + max 0 (a.2-maxPrice rest a.1)
theorem marginalTelescopes (C:List (Key×ℤ)) : marginalCash C = ∑k:Key,maxPrice C k := by
 induction C with
 | nil=>simp [marginalCash,maxPrice]
 | cons a t ih=>
  have step (k:Key):maxPrice (a::t) k = maxPrice t k + if k=a.1 then max 0 (a.2-maxPrice t a.1) else 0 := by
   change (if a.1=k then max a.2 (maxPrice t k) else maxPrice t k) = _
   by_cases e:k=a.1
   · subst k
     simp only [if_true]
     omega
   · simp [e,Ne.symm e]
  simp_rw [step]
  rw [Finset.sum_add_distrib]
  simp [marginalCash,ih]
theorem marginalCovered (q:Board)(C:List (Key×ℤ))(p:credit q C)(nn:∀k,0≤funds q k)(total:(∑k:Key,funds q k)≤13787):marginalCash C≤13787 := by
 rw [marginalTelescopes]
 exact (sum_le_sum (fun k _=>maxPaid q nn C p k)).trans total
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.SparseLedger
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.SparseLedger.CashFast
open Del8 (Cell Board)
def canPay (P E:Parcel):Bool :=
 Fast.agree P.seats E.seats && decide (marginalCash (P.join E).claims ≤ 13787)
theorem canPayActual (q:Board)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (nn:∀k,0≤funds q k)(cap:(∑k:Key,funds q k)≤13787)(P E:Parcel)(hp:P.actual q)(he:E.actual q) : canPay P E=true := by
 exact Bool.and_eq_true_iff.mpr ⟨Fast.agreeActual q ord _ _ hp.1 he.1,decide_eq_true (marginalCovered q _ (actualJoin q P E hp he).2 nn cap)⟩
def rows (P:Parcel)(key:Key) : List Bid→ℕ→List ℕ
 | [],_=>[]
 | e::t,i=>if canPay P (e.cargo key) then i :: rows P key t (i+1) else rows P key t (i+1)
theorem rowLocated (P:Parcel)(key:Key)(L:List Bid)(i j:ℕ)(hj:j<L.length)(ok:canPay P (L[j].cargo key)=true) : i+j∈rows P key L i := by
 induction L generalizing i j with
 | nil=>simp at hj
 | cons a t ih=>
  cases j with
  | zero=>
    change canPay P (a.cargo key)=true at ok
    simp [rows,ok]
  | succ j=>
    have h:j<t.length:=by simpa using hj
    have mem:=ih (i+1) j h ok
    have e:i+(j+1)=(i+1)+j:=by omega
    rw [rows,e]
    split
    · exact List.mem_cons_of_mem _ mem
    · exact mem
def indices (P:Parcel)(b:Book):List ℕ := rows P b.key b.options 0
theorem actualRow (q:Board)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (nn:∀k,0≤funds q k)(cap:(∑k:Key,funds q k)≤13787)(P:Parcel)(b:Book)(hp:P.actual q)(hb:b.live q):
 ∃j∈indices P b,(takeRow P b j).actual q := by
 obtain ⟨e,he,ae⟩:=hb
 obtain ⟨j,hj,hget⟩:=List.getElem_of_mem he
 have eq:b.options[j]! = e := by simpa [getElem!_pos, hj] using hget
 have yes:canPay P (b.options[j].cargo b.key)=true := by
   rw [hget]
   exact canPayActual q ord nn cap P _ hp ae
 have m:=rowLocated P b.key b.options 0 j hj yes
 refine ⟨j,by simpa [indices] using m,?_⟩
 unfold takeRow
 rw [eq]
 exact actualJoin q _ _ hp ae
def verify : ℕ→Array Frame→ Array Book→Parcel→ℕ→Bool
 | 0,_,_,_,_=>false
 | n+1,T,B,P,i=>
   match T[i]? with
   | none=>false
   | some f=>
     match B[f.bank]? with
     | none=>false
     | some b=>branches (fun s j=>verify n T B (takeRow P b s) j) (indices P b) f.next
theorem invariant (q:Board)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)
 (nn:∀k,0≤funds q k)(cap:(∑k:Key,funds q k)≤13787)(T:Array Frame)(B:Array Book)
 (hb:∀b∈B,b.live q)(n:ℕ)(P:Parcel)(p:P.actual q)(i:ℕ) : verify n T B P i=false := by
 induction n generalizing P i with
 | zero=>rfl
 | succ n ih=>
   apply Bool.eq_false_iff.mpr
   intro yes
   rw [verify] at yes
   split at yes
   · cases yes
   · rename_i f hf
     split at yes
     · cases yes
     · rename_i b he
       have bmem:b∈B:=by
         obtain ⟨z,h⟩:=Array.getElem?_eq_some_iff.mp he
         exact h ▸ Array.getElem_mem z
       obtain ⟨j,hj,paid⟩:=actualRow q ord nn cap P b p (hb b bmem)
       obtain ⟨k,_,v⟩:=follows _ _ _ yes j hj
       have no:=ih (takeRow P b j) paid k
       rw [no] at v
       contradiction
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.SparseLedger.CashFast
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
def point0 : Parcel := starting
def point1 : Parcel := takeRow point0 K12 0
def point2 : Parcel := takeRow point1 K18 1
def point3 : Parcel := takeRow point2 K27 5
def point4 : Parcel := takeRow point3 K32 1
def point21 : Parcel := takeRow point3 K32 2
def point36 : Parcel := takeRow point3 K32 3
def point39 : Parcel := takeRow point3 K32 8
def point40 : Parcel := takeRow point3 K32 10
def point41 : Parcel := takeRow point2 K27 9
def point44 : Parcel := takeRow point1 K18 2
def point45 : Parcel := takeRow point0 K12 1
def point46 : Parcel := takeRow point45 K18 0
def point47 : Parcel := takeRow point46 K27 5
def point48 : Parcel := takeRow point47 K32 1
def point58 : Parcel := takeRow point47 K32 2
def point73 : Parcel := takeRow point47 K32 3
def point77 : Parcel := takeRow point47 K32 8
def point78 : Parcel := takeRow point47 K32 10
def point80 : Parcel := takeRow point46 K27 9
def point84 : Parcel := takeRow point45 K18 2
theorem gate0 : indices point0 K12 = [0,1] := by decide +kernel
theorem gate1 : indices point1 K18 = [1,2] := by decide +kernel
theorem gate2 : indices point2 K27 = [5,9] := by decide +kernel
theorem gate3 : indices point3 K32 = [1,2,3,8,10] := by decide +kernel
theorem gate45 : indices point45 K18 = [0,2] := by decide +kernel
theorem gate46 : indices point46 K27 = [5,9] := by decide +kernel
theorem gate47 : indices point47 K32 = [1,2,3,8,10] := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
theorem rapid4 : CashFast.verify 7 printed library point4 4 = true := by decide +kernel
theorem rapid21 : CashFast.verify 7 printed library point21 21 = true := by decide +kernel
theorem rapid36 : CashFast.verify 7 printed library point36 36 = true := by decide +kernel
theorem rapid39 : CashFast.verify 7 printed library point39 39 = true := by decide +kernel
theorem rapid40 : CashFast.verify 7 printed library point40 40 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
theorem rapid41 : CashFast.verify 8 printed library point41 41 = true := by decide +kernel
theorem rapid44 : CashFast.verify 9 printed library point44 44 = true := by decide +kernel
theorem rapid48 : CashFast.verify 7 printed library point48 48 = true := by decide +kernel
theorem rapid58 : CashFast.verify 7 printed library point58 58 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
theorem rapid73 : CashFast.verify 7 printed library point73 73 = true := by decide +kernel
theorem rapid77 : CashFast.verify 7 printed library point77 77 = true := by decide +kernel
theorem rapid78 : CashFast.verify 7 printed library point78 78 = true := by decide +kernel
theorem rapid80 : CashFast.verify 8 printed library point80 80 = true := by decide +kernel
theorem rapid84 : CashFast.verify 9 printed library point84 84 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
open Del8 (Cell Board)
open SparseLedger
structure Context (q:Board) : Prop where
 ord : ∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2
 nn : ∀k,0≤funds q k
 cap : (∑k:Key,funds q k)≤13787
 books : ∀b∈library,b.live q
theorem impossible84 (q:Board)(ctx:Context q)(h:point84.actual q) : False := by
 have no:=CashFast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 9 point84 h 84
 exact Bool.false_ne_true (no.symm.trans rapid84)
theorem impossible80 (q:Board)(ctx:Context q)(h:point80.actual q) : False := by
 have no:=CashFast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 8 point80 h 80
 exact Bool.false_ne_true (no.symm.trans rapid80)
theorem impossible78 (q:Board)(ctx:Context q)(h:point78.actual q) : False := by
 have no:=CashFast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 point78 h 78
 exact Bool.false_ne_true (no.symm.trans rapid78)
theorem impossible77 (q:Board)(ctx:Context q)(h:point77.actual q) : False := by
 have no:=CashFast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 point77 h 77
 exact Bool.false_ne_true (no.symm.trans rapid77)
theorem impossible73 (q:Board)(ctx:Context q)(h:point73.actual q) : False := by
 have no:=CashFast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 point73 h 73
 exact Bool.false_ne_true (no.symm.trans rapid73)
theorem impossible58 (q:Board)(ctx:Context q)(h:point58.actual q) : False := by
 have no:=CashFast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 point58 h 58
 exact Bool.false_ne_true (no.symm.trans rapid58)
theorem impossible48 (q:Board)(ctx:Context q)(h:point48.actual q) : False := by
 have no:=CashFast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 point48 h 48
 exact Bool.false_ne_true (no.symm.trans rapid48)
theorem impossible47 (q:Board)(ctx:Context q)(h:point47.actual q) : False := by
 have hb:(library[8]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point47 K32 h hb
 rw [gate47] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl|rfl|rfl|rfl
 · exact impossible48 q ctx hp
 · exact impossible58 q ctx hp
 · exact impossible73 q ctx hp
 · exact impossible77 q ctx hp
 · exact impossible78 q ctx hp
theorem impossible46 (q:Board)(ctx:Context q)(h:point46.actual q) : False := by
 have hb:(library[7]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point46 K27 h hb
 rw [gate46] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl
 · exact impossible47 q ctx hp
 · exact impossible80 q ctx hp
theorem impossible45 (q:Board)(ctx:Context q)(h:point45.actual q) : False := by
 have hb:(library[4]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point45 K18 h hb
 rw [gate45] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl
 · exact impossible46 q ctx hp
 · exact impossible84 q ctx hp
theorem impossible44 (q:Board)(ctx:Context q)(h:point44.actual q) : False := by
 have no:=CashFast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 9 point44 h 44
 exact Bool.false_ne_true (no.symm.trans rapid44)
theorem impossible41 (q:Board)(ctx:Context q)(h:point41.actual q) : False := by
 have no:=CashFast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 8 point41 h 41
 exact Bool.false_ne_true (no.symm.trans rapid41)
theorem impossible40 (q:Board)(ctx:Context q)(h:point40.actual q) : False := by
 have no:=CashFast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 point40 h 40
 exact Bool.false_ne_true (no.symm.trans rapid40)
theorem impossible39 (q:Board)(ctx:Context q)(h:point39.actual q) : False := by
 have no:=CashFast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 point39 h 39
 exact Bool.false_ne_true (no.symm.trans rapid39)
theorem impossible36 (q:Board)(ctx:Context q)(h:point36.actual q) : False := by
 have no:=CashFast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 point36 h 36
 exact Bool.false_ne_true (no.symm.trans rapid36)
theorem impossible21 (q:Board)(ctx:Context q)(h:point21.actual q) : False := by
 have no:=CashFast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 point21 h 21
 exact Bool.false_ne_true (no.symm.trans rapid21)
theorem impossible4 (q:Board)(ctx:Context q)(h:point4.actual q) : False := by
 have no:=CashFast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 point4 h 4
 exact Bool.false_ne_true (no.symm.trans rapid4)
theorem impossible3 (q:Board)(ctx:Context q)(h:point3.actual q) : False := by
 have hb:(library[8]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point3 K32 h hb
 rw [gate3] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl|rfl|rfl|rfl
 · exact impossible4 q ctx hp
 · exact impossible21 q ctx hp
 · exact impossible36 q ctx hp
 · exact impossible39 q ctx hp
 · exact impossible40 q ctx hp
theorem impossible2 (q:Board)(ctx:Context q)(h:point2.actual q) : False := by
 have hb:(library[7]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point2 K27 h hb
 rw [gate2] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl
 · exact impossible3 q ctx hp
 · exact impossible41 q ctx hp
theorem impossible1 (q:Board)(ctx:Context q)(h:point1.actual q) : False := by
 have hb:(library[4]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point1 K18 h hb
 rw [gate1] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl
 · exact impossible2 q ctx hp
 · exact impossible44 q ctx hp
theorem impossible0 (q:Board)(ctx:Context q)(h:point0.actual q) : False := by
 have hb:(library[2]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point0 K12 h hb
 rw [gate0] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl
 · exact impossible1 q ctx hp
 · exact impossible45 q ctx hp
theorem originalSeat57Impossible (q:Board)(pin:realPins q)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)(high:137618≤OriginalGridArithmetic.original q)(sel:q 35=57):False := by
 obtain ⟨a,b⟩:=allNinthAndShort q pin ord fit high sel
 obtain ⟨nn,cap⟩:=ledger q pin ord fit high
 exact impossible0 q ⟨ord,nn,cap,b⟩ a
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch57
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.FirstJoint
open Del8 (Cell Board)
def S10 : List Cell := [3,4,9,14,24,31,32,39,49,59,60]
def S20 : List Cell := [23,47,58,61]
def S40 : List Cell := [15,55,57,62]
def S50 : List Cell := [2,5,16,40]
def joint (a b c e:Cell):ℤ:=printedCost 10 [a,b,c,e]+printedCost 20 [b,c]
def distinct4 (a b c e:Cell):Bool:= decide (a≠b ∧ a≠c ∧ a≠e ∧ b≠c ∧ b≠e ∧ c≠e)
def tests (t:Cell)(z:ℤ):Bool:=S10.all fun a=>S40.all fun c=>S50.all fun e=>
 (!distinct4 a t c e) || decide (z ≤ joint a t c e)
theorem charge (q:Board)(pin:realPins q):
 joint (q 9) (q 19) (q 39) (q 49) =
 invoice (onlyFree wage) (onlyFree credit) q 10+invoice (onlyFree wage) (onlyFree credit) q 20 := by
 have hd:=printedCorrect 10 (by decide) q pin
 have he:=printedCorrect 20 (by decide) q pin
 change printedCost 10 [q 9,q 19,q 39,q 49]=_ at hd
 change printedCost 20 [q 19,q 39]=_ at he
 exact congrArg₂ (·+·) hd he
theorem physicalDistinct (q:Board) : distinct4 (q 9) (q 19) (q 39) (q 49)=true := by
 simp only [distinct4,decide_eq_true_eq,q.injective.ne_iff]
 decide
theorem layer (q:Board)(pin:realPins q) (ha:q 9∈S10)(hc:q 39∈S40)(he:q 49∈S50)
 (z:ℤ)(ok:tests (q 19) z=true):
 z ≤ invoice (onlyFree wage) (onlyFree credit) q 10+invoice (onlyFree wage) (onlyFree credit) q 20 := by
 have A:=List.all_eq_true.mp ok (q 9) ha
 have C:=List.all_eq_true.mp A (q 39) hc
 have E:=List.all_eq_true.mp C (q 49) he
 rw [physicalDistinct] at E
 exact (of_decide_eq_true E).trans_eq (charge q pin)
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.FirstJoint
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.FirstJoint
theorem seat23 : tests 23 (-4134160)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.FirstJoint
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.FirstJoint
theorem seat47 : tests 47 (-4134160)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.FirstJoint
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.FirstJoint
theorem seat58 : tests 58 (-4135942)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.FirstJoint
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.FirstJoint
theorem seat61 : tests 61 (-4135942)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.FirstJoint
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.FirstJoint
open Del8 (Cell Board)
theorem insideProjectedBoard (q:Board)(pin:realPins q)
 (a:q 9∈S10)(b:q 19∈S20)(c:q 39∈S40)(e:q 49∈S50):
 -4135942 ≤ invoice (onlyFree wage) (onlyFree credit) q 10+invoice (onlyFree wage) (onlyFree credit) q 20 := by
 simp [S20] at b
 rcases b with h|h|h|h
 · have t:=layer q pin a c e (-4134160) (by rw [h];exact seat23)
   omega
 · have t:=layer q pin a c e (-4134160) (by rw [h];exact seat47)
   omega
 · have t:=layer q pin a c e (-4135942) (by rw [h];exact seat58)
   omega
 · have t:=layer q pin a c e (-4135942) (by rw [h];exact seat61)
   omega
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.FirstJoint
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.No48
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
open FirstJoint (S10 S20 S40 S50)
def branch (t:Cell) : Prop := t=6 ∨ t=48
instance (t:Cell) : Decidable (branch t) := by unfold branch;infer_instance
theorem ten : ∀u:Cell,branch u → ∀s:Cell,allowed remaining 9 s → pairOK 35 u 9 s → s∈S10 := by decide +kernel
theorem twenty : ∀s:Cell,allowed remaining 19 s → s∈S20 := by decide +kernel
theorem forty : ∀s:Cell,allowed remaining 39 s → s∈S40 := by decide +kernel
theorem fifty : ∀u:Cell,branch u → ∀s:Cell,allowed remaining 49 s → pairOK 35 u 49 s → s∈S50 := by decide +kernel
abbrev rest := (DS.erase 10).erase 20
theorem realTenTwenty (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(money:branch (q 35)) :
 -4135942 ≤ invoice (onlyFree wage) (onlyFree credit) q 10+invoice (onlyFree wage) (onlyFree credit) q 20 := by
 have prev:=through q pin ord fit high
 have both:=actualPair q pin ord fit high 35
 exact FirstJoint.insideProjectedBoard q pin (ten _ money _ (prev 9) (both 9)) (twenty _ (prev 19))
   (forty _ (prev 39)) (fifty _ money _ (prev 49) (both 49))
theorem no48 (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q) : q 35≠48 := by
 intro h
 let v:=invoice (onlyFree wage) (onlyFree credit) q
 have joint: -4135942≤v 10+v 20 := realTenTwenty q pin ord fit high (Or.inr h)
 have other : (∑d∈rest,(floor d+extra d 35 48)) ≤ ∑d∈rest,v d := by
  apply sum_le_sum
  intro d hd
  have b:=allBills q pin ord fit d (mem_of_mem_erase (mem_of_mem_erase hd)) 35
  rwa [h] at b
 have sumRest : (∑d∈rest,(floor d+extra d 35 48))=(-38794622:ℤ) := by decide +kernel
 rw [sumRest] at other
 have V : (∑d∈DS,v d)=(∑d∈rest,v d)+v 20+v 10 := by
  rw [←sum_erase_add _ _ (by decide : 10∈DS),←sum_erase_add _ _ (by decide : 20∈DS.erase 10)]
 have paid := exactPhysicalBudget (onlyFree wage) (onlyFree credit) (PhysicalPayroll.a 2) (PhysicalPayroll.r 2) q
 simp only [←PhysicalPayroll.feeExact] at paid
 have total : (∑i:Cell,PhysicalPayroll.a 2 i)+(∑s:Cell,PhysicalPayroll.r 2 s)=97988486 := PhysicalPayroll.totalProof (2:Fin 16)
 change (∑i:Cell,PhysicalPayroll.fee 2 i (q i))+(∑d∈DS,v d)=_ at paid
 rw [total,V] at paid
 have low : 0 ≤ ∑i:Cell,PhysicalPayroll.fee 2 i (q i) := sum_nonneg fun i _=>basicNoLoss i _ (fit i)
 omega
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.No48
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.PacketSix
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
def initial : Array (List Cell) := #[[19,20,26,27],[19,20,26,29,34,37,43,44],[19,20,26,29,34,37,43,44],[11,12,25,30,33,38,51,52],[18,19,20,21,26,29,34,37,42,43,44,45],[3,4,9,10,13,17,22,24,31,32,39,41,46,50,53,59,60],[11,12,18,21,25,30,33,38,42,45,51],[3,4,9,24,31,32,39,59,60],[10,13,17,22,41,46,50,53],[3,4,9,24,32,39,59,60],[18,21,42,45],[23,47,58,61],[18,19,20,21,26,29,34,37,42,43,44,45],[9,14,32,39,49,54,59,60],[9,14,47,49,54,58,60,61],[32,40,49,58,59],[18,19,20,21,26,29,34,37,42,43,44,45],[2,5,16,23,40,47,58,61],[11,12,18,21,25,30,33,38,42,45,51,52],[23,47,58,61],[3,4,24,31,32,39,59,60],[3,4,24,31,32,39,59,60],[18,19,20,26,29,34,37,42,43,44],[56],[10,13,17,22,41,46,50,53],[3,4,9,14,24,31,32,39,59,60],[9,14,49,54],[1,8,15,48,55,57,62],[11,12,25,30,33,38,51,52],[63],[11,12,25,30,33,38,51,52],[1,2,5,16,23],[10,13,17,22,41,46,50,53],[10,13,17,22,41,46,50,53],[3,4,9,24,31,32,39,59,60],[6],[20,26,27,28],[10,13,17,22,41,46,50,53],[10,13,17,22,41,46,50,53],[15,55,57,62],[26,27,28,29,34],[1,8,15,48,55,57,62],[27,28,29,34,35],[2,5,9,16,23,40,47,58,61],[1,8,16,23,40,47,48,55,58,61,62],[11,12,25,30,33,38,51,52],[28,29,34,35,36],[7],[12,18,21,25,30,33,38,42,45,51,52],[2,5,16,40],[10,13,17,22,41,46,50,53],[2,5,9,14,16,23,40,47,58,61],[29,34,35,36,37],[1,8,48,55,62],[3,4,9,24,31,32,39,59,60],[1,8,15,48,55,57,62],[3,4,9,24,31,32,39,59,60],[11,12,25,30,33,38,51,52],[35,36,37,43],[0],[36,37,43,44],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[1,8,15,48,55,57,62],[40,47,48,55,58,61]]
def finalMenu : Array (List Cell) := #[[19,20,26,27],[19,20,26,29,34,37,43,44],[19,20,26,29,34,37,43,44],[11,12,25,30,33,38,51,52],[18,19,20,21,26,29,34,37,42,43,44,45],[3,4,9,10,13,17,22,24,31,32,39,41,46,50,53,60],[11,12,18,21,25,30,33,38,42,45,51],[3,4,9,24,31,32,39,60],[10,13,17,22,41,46,50,53],[59],[18,21,42,45],[61],[18,19,20,21,26,29,34,37,42,43,44,45],[9,14,32,39,49,54,60],[9,14,47,49,54,60],[32,40,49],[18,19,20,21,26,29,34,37,42,43,44,45],[5,16,23,40,47],[11,12,18,21,25,30,33,38,42,45,51,52],[58],[3,4,24,31,32,39,60],[3,4,24,31,32,39,60],[18,19,20,26,29,34,37,42,43,44],[56],[10,13,17,22,41,46,50,53],[3,4,9,14,24,31,32,39,60],[9,14,49,54],[1,8,48,55,57,62],[11,12,25,30,33,38,51,52],[63],[11,12,25,30,33,38,51,52],[1,5,16,23],[10,13,17,22,41,46,50,53],[10,13,17,22,41,46,50,53],[3,4,9,24,31,32,39,60],[6],[20,26,27,28],[10,13,17,22,41,46,50,53],[10,13,17,22,41,46,50,53],[15],[26,27,28,29,34],[1,8,48,55,57,62],[27,28,29,34,35],[5,9,16,23,40,47],[1,8,16,23,40,47,48,55,62],[11,12,25,30,33,38,51,52],[28,29,34,35,36],[7],[12,18,21,25,30,33,38,42,45,51,52],[2],[10,13,17,22,41,46,50,53],[5,9,14,16,23,40,47],[29,34,35,36,37],[1,8,48,55,62],[3,4,9,24,31,32,39,60],[1,8,48,55,57,62],[3,4,9,24,31,32,39,60],[11,12,25,30,33,38,51,52],[35,36,37,43],[0],[36,37,43,44],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[1,8,48,55,57,62],[40,47,48,55]]
def D (i:Cell):List Cell := initial[i.val]!
def D2 (i:Cell):List Cell := finalMenu[i.val]!
def fixed : List (Cell×Cell) := [(9,59),(11,61),(19,58),(35,6),(39,15),(49,2)]
def fixedOkay (i s:Cell) : Bool := fixed.all fun e=>decide (i=e.1 ↔ s=e.2)
theorem firstRows : ∀i s:Cell,allowed remaining i s → pairOK 35 6 i s → s∈D i := by decide +kernel
theorem secondRows : ∀i s:Cell,s∈D i → fixedOkay i s=true → s∈D2 i := by decide +kernel
theorem actualFirst (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(six:q 35=6):∀i,q i∈D i := by
 intro i
 have b:=actualPair q pin ord fit high 35 i
 rw [six] at b
 exact firstRows i _ (through q pin ord fit high i) b
theorem actualSecond (q:Board)(fit:∀i,q i∈D i)(fixedPos:∀e∈fixed,q e.1=e.2) : ∀i,q i∈D2 i := by
 intro i
 apply secondRows i _ (fit i)
 apply List.all_eq_true.mpr
 intro e he
 apply decide_eq_true
 rw [←fixedPos e he]
 exact q.injective.eq_iff.symm
def three : List Cell→ℤ
 | [a,b,c,e,h,n] => (printedCost 10 [a,b,c,e]-floor 10)+(printedCost 12 [h,n]-floor 12)+(printedCost 20 [b,c]-floor 20)
 | _ => 0
def onePacket (L:List Cell):Bool := decide ((L.Nodup ∧ three L≤13787) → L=[59,58,15,2,61,6])
theorem census : RealChairScreen.scan D onePacket [9,19,39,49,11,35] []=true := by decide +kernel
theorem sixPrices : three [59,58,15,2,61,6]=13331 := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.PacketSix
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.PacketSix
open Del8 (Cell Board)
def cheap14 (S:List Cell) := decide ((S.Nodup ∧ printedCost 14 S-floor 14≤456) → (62:Cell)∈S)
def cheap18 (S:List Cell) := decide ((S.Nodup ∧ printedCost 18 S-floor 18≤456) → S[2]?=some (62:Cell))
theorem check14 : RealChairScreen.scan D2 cheap14 (owners 14) []=true := by decide +kernel
theorem check18 : RealChairScreen.scan D2 cheap18 (owners 18) []=true := by decide +kernel
theorem sameSeat (q:Board)(pin:realPins q)(fit:∀i,q i∈D2 i)
 (a:invoiceExcess q 14≤456)(b:invoiceExcess q 18≤456):False := by
 have nd14:((owners 14).map q).Nodup := (originals 14 (by decide)).1.map q.injective
 have nd18:((owners 18).map q).Nodup := (originals 18 (by decide)).1.map q.injective
 have e14 : printedCost 14 ((owners 14).map q)-floor 14≤456 := by rw [printedCorrect 14 (by decide) q pin]; exact a
 have e18 : printedCost 18 ((owners 18).map q)-floor 18≤456 := by rw [printedCorrect 18 (by decide) q pin]; exact b
 have D:=RealChairScreen.scanTrue D2 cheap14 q fit (owners 14) [] check14
 have E:=RealChairScreen.scanTrue D2 cheap18 q fit (owners 18) [] check18
 change cheap14 ((owners 14).map q)=true at D
 change cheap18 ((owners 18).map q)=true at E
 have t : (62:Cell)∈(owners 14).map q := (of_decide_eq_true D) ⟨nd14,e14⟩
 have o : ((owners 18).map q)[2]?=some (62:Cell) := (of_decide_eq_true E) ⟨nd18,e18⟩
 change some (q 53)=some (62:Cell) at o
 obtain ⟨i,hi,e⟩:=List.mem_map.mp t
 have same : i=53 := q.injective (e.trans (Option.some.inj o).symm)
 subst i
 exact (by decide : (53:Cell)∉owners 14) hi
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.PacketSix
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.PacketSix
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
theorem singlePacket (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(six:q 35=6) :
 (∀e∈fixed,q e.1=e.2) ∧ invoiceExcess q 10+invoiceExcess q 12+invoiceExcess q 20=13331 := by
 let ids : List Cell := [9,19,39,49,11,35]
 let list : List Cell := ids.map q
 have a10 := printedCorrect 10 (by decide) q pin
 have a12 := printedCorrect 12 (by decide) q pin
 have a20 := printedCorrect 20 (by decide) q pin
 change printedCost 10 [q 9,q 19,q 39,q 49]=_ at a10
 change printedCost 12 [q 11,q 35]=_ at a12
 change printedCost 20 [q 19,q 39]=_ at a20
 have eq : three list=invoiceExcess q 10+invoiceExcess q 12+invoiceExcess q 20 := by
  change (printedCost 10 _-_)+(printedCost 12 _-_)+(printedCost 20 _-_) = _
  rw [a10,a12,a20]
  rfl
 have P:=envelope q pin ord fit high {10,12,20} (by decide)
 norm_num [Finset.sum_insert] at P
 have top:three list≤13787 := by omega
 have nd0 : ids.Nodup := by decide
 have nd:list.Nodup := nd0.map q.injective
 have test:=RealChairScreen.scanTrue D onePacket q (actualFirst q pin ord fit high six) ids [] census
 change onePacket list=true at test
 have one : list=[59,58,15,2,61,6] := (of_decide_eq_true test) ⟨nd,top⟩
 have spent := congrArg three one
 rw [eq,sixPrices] at spent
 refine ⟨?_,spent⟩
 change [q 9,q 19,q 39,q 49,q 11,q 35]=_ at one
 simp only [List.cons.injEq,and_true] at one
 intro e he
 simp only [fixed,List.mem_cons,List.mem_nil_iff,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> aesop
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.PacketSix
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.PacketSix
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
theorem no6 (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q) : q 35≠6 := by
 intro six
 have pack:=singlePacket q pin ord fit high six
 have mem:=actualSecond q (actualFirst q pin ord fit high six) pack.1
 have F:=envelope q pin ord fit high {10,12,14,20} (by decide)
 have G:=envelope q pin ord fit high {10,12,18,20} (by decide)
 norm_num [Finset.sum_insert] at F G
 have cut:=pack.2
 exact sameSeat q pin mem (by omega) (by omega)
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.PacketSix
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
open SparseLedger
abbrev Slip := List Cell × ℤ
def row (d:ℕ)(ss:List Cell):Slip := (ss, printedCost d ss-floor d)
def query (d:ℕ)(U:List Slip)(ss:List Cell):Bool :=
 if (row d ss).2 > 13787 then true else decide (row d ss ∈ U)
def authentic (q:Board)(d:ℕ)(U:List Slip):Prop :=
 ((owners d).map q, PacketSix.invoiceExcess q d) ∈ U
def seats : Array (List Cell) := #[[19,20,26,27],[19,20,26,29,34,37,43,44],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,25,30,33,38,51,52],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,50,53,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[10,13,17,22,41,46,50,53],[3,4,9,14,24,31,32,39,49,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[23,47,58,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,14,24,31,32,39,49,54,59,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[24,32,40,49,58,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,5,16,23,40,47,58,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[23,47,58,61],[2,3,4,5,16,23,24,31,32,39,40,47,58,59,60,61],[3,4,9,24,31,32,39,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[56],[10,13,17,22,41,46,50,53],[3,4,9,14,24,31,32,39,59,60],[2,5,9,14,16,23,40,47,49,54,58,61],[1,6,8,48,55,57,62],[11,12,18,21,25,30,33,38,42,45,51,52],[63],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[1,2,5,6,8,16,23],[10,13,17,22,41,46,50,53],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,9,14,24,31,32,39,49,54,59,60],[15],[20,26,27,28],[10,13,17,22,41,46,50,53],[10,13,17,22,41,46,50,53],[55,57,62],[26,27,28,29,34],[1,6,8,48,55,57,62],[27,28,29,34,35],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[1,2,5,6,8,16,23,40,47,48,55,57,58,61,62],[11,12,25,30,33,38,51,52],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,5,16,23,40,47,58,61],[10,13,17,22,41,46,50,53],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,58,59,60,61],[29,34,35,36,37],[1,6,8,48,55,62],[3,4,9,14,24,31,32,39,49,54,59,60],[1,6,8,48,55,57,62],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[35,36,37,43],[0],[36,37,43,44],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[1,6,8,48,55,57,62],[40,47,48,55,57,58,61,62]]
def menus (i:Cell):List Cell := seats[i.val]!
theorem coverage : ∀i s:Cell,allowed Hall684.smallest i s → pairOK 35 15 i s → s∈menus i := by decide +kernel
theorem actualMenu (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(sel:q 35=15) : ∀i,q i∈menus i := by
 intro i
 have b:=actualPair q pin ord fit high 35 i
 rw [sel] at b
 exact coverage i _ (Hall684.next q pin ord fit high i) b
theorem realBook (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(sel:q 35=15)
 (d:ℕ)(ds:d∈DS)(sh:d∈short)(U:List Slip)
 (tab:RealChairScreen.physicalBookTest menus d (query d U)=true) : authentic q d U := by
 have b:=RealChairScreen.physicalBookSound menus d (query d U) q (actualMenu q pin ord fit high sel) ord tab
 have e:=PacketSix.envelope q pin ord fit high {d} (by simpa using ds)
 simp only [Finset.sum_singleton] at e
 have c: (row d ((owners d).map q)).2=PacketSix.invoiceExcess q d := by
   unfold row PacketSix.invoiceExcess
   simp only [printedCorrect d sh q pin]
 have l : ¬ (row d ((owners d).map q)).2>13787 := by omega
 simp only [query,if_neg l,decide_eq_true_eq] at b
 change ((owners d).map q,_)∈U
 simpa only [row, printedCorrect d sh q pin, PacketSix.invoiceExcess] using b
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
def book10 : List Slip := [([3,61,57,5],0),([4,58,62,2],0),([32,23,55,16],0),([3,58,55,2],4096),([3,58,62,2],4096),([4,61,57,5],4096),([9,23,55,40],4096),([9,23,62,40],4096),([9,58,55,5],4096),([9,58,62,5],4096),([9,61,55,2],4096),([9,61,62,2],4096),([24,23,55,16],4096),([24,23,62,16],4096),([31,23,57,16],4096),([9,47,55,16],4987),([9,47,57,5],4987),([9,47,62,16],4987),([14,23,57,40],4987),([14,58,57,5],4987),([14,61,57,2],4987),([49,23,57,5],4987),([14,47,57,16],5878),([3,61,55,16],8192),([4,58,55,2],8192),([4,58,55,16],8192),([32,23,57,5],8192),([32,23,62,2],8192),([32,23,62,16],8192),([39,23,57,16],8192),([24,47,57,5],9083),([24,47,62,2],9083)]
theorem page10 : RealChairScreen.physicalBookTest menus 10 (query 10 book10)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
def book12 : List Slip := [([58,15],0),([61,15],0)]
theorem page12 : RealChairScreen.physicalBookTest menus 12 (query 12 book12)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
def book15 : List Slip := [([9,55],0),([9,62],0),([14,48],0),([49,6],0),([54,1],0),([61,1],0),([2,61],979),([3,61],979),([58,6],1351),([16,47],1462),([24,47],1462),([32,23],1462),([23,48],2100),([47,8],2238),([54,8],2238),([4,58],2463),([5,58],2463),([60,2],3182),([23,40],3310),([31,40],3310),([39,16],3310),([40,23],3838),([61,2],4056),([59,5],4242),([14,57],4352),([58,5],4457),([2,62],4929),([16,55],5640),([47,16],5686),([5,57],5833),([9,47],12206),([9,61],12434)]
theorem page15 : RealChairScreen.physicalBookTest menus 15 (query 15 book15)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
def book16 : List Slip := [([49,2,61],0),([49,5,58],0),([49,16,47],0),([49,23,40],0),([58,1,61],0),([58,6,48],0),([59,2,58],0),([58,5,48],667),([58,5,57],960),([40,16,55],1125),([58,6,40],1861),([58,5,40],2528),([40,23,48],4245),([40,23,57],4538),([40,6,58],5439),([40,2,61],6106),([40,5,58],6106),([40,16,47],6106),([58,2,61],6106),([58,16,47],6106),([58,23,40],6106),([60,2,58],8192),([40,2,62],9519),([40,23,58],9684),([58,8,47],9684),([49,1,61],10278),([49,6,57],10571),([49,5,57],11238),([49,16,55],11403),([59,5,48],12081),([49,1,62],13691)]
theorem page16 : RealChairScreen.physicalBookTest menus 16 (query 16 book16)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
def book18 : List Slip := [([61,15,8],0),([58,15,8],342),([58,15,1],10392),([16,15,62],11190)]
theorem page18 : RealChairScreen.physicalBookTest menus 18 (query 18 book18)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
def book21 : List Slip := [([16,6,62],0),([16,62,6],0),([23,57,1],0),([24,6,62],0),([24,62,6],0),([31,57,1],0),([32,6,62],0),([32,62,6],0),([39,57,1],0),([40,6,62],0),([40,62,6],0),([47,57,1],0),([3,55,48],342),([4,55,48],342),([5,55,48],342),([23,1,57],1772),([31,1,57],1772),([39,1,57],1772),([47,1,57],1772),([3,48,55],3050),([4,48,55],3050),([5,48,55],3050),([2,55,48],8966),([2,48,55],11674)]
theorem page21 : RealChairScreen.physicalBookTest menus 21 (query 21 book21)=true := by decide +kernel
def book22 : List Slip := [([3,60],0),([3,61],0),([4,58],0),([4,59],0),([24,39],0),([24,47],0),([31,32],0),([31,40],0),([32,23],0),([39,16],0),([59,4],0),([59,5],0),([60,2],0),([60,3],0),([9,47],4537),([9,54],4537),([9,61],4537),([32,31],5270),([39,24],5270),([3,59],10240),([4,60],10240),([32,39],10240),([39,32],10240),([59,3],10240),([60,4],10240)]
theorem page22 : RealChairScreen.physicalBookTest menus 22 (query 22 book22)=true := by decide +kernel
def book26 : List Slip := [([3,60],0),([3,61],0),([4,58],0),([4,59],0),([24,47],0),([31,40],0),([32,23],0),([39,16],0),([59,4],0),([59,5],0),([60,2],0),([60,3],0),([24,39],7318),([31,32],7318),([32,31],7318),([39,24],7318),([3,59],12288),([4,60],12288),([9,47],12288),([9,61],12288),([59,3],12288),([60,4],12288)]
theorem page26 : RealChairScreen.physicalBookTest menus 26 (query 26 book26)=true := by decide +kernel
def book27 : List Slip := [([9,55],0),([9,62],0),([14,48],0),([47,8],0),([49,6],0),([54,1],0),([54,8],0),([58,6],964),([23,48],998),([61,1],4210),([2,62],4542),([16,55],4542)]
theorem page27 : RealChairScreen.physicalBookTest menus 27 (query 27 book27)=true := by decide +kernel
def book28 : List Slip := [([1,62],0),([6,57],0),([8,55],0),([55,8],0),([57,6],0),([62,1],0)]
theorem page28 : RealChairScreen.physicalBookTest menus 28 (query 28 book28)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
def ledgerRows : Array (List (Cell×List Charge)) := #[SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed1,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed2,SparsePhysicalSharedRows.observed3,SparsePhysicalSharedRows.observed4,SparsePhysicalSharedRows.observed5,SparsePhysicalSharedRows.observed6,SparsePhysicalSharedRows.observed7,SparsePhysicalSharedRows.observed8,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed9,SparsePhysicalSharedRows.observed10,SparsePhysicalSharedRows.observed11,SparsePhysicalSharedRows.observed12,SparsePhysicalSharedRows.observed13,SparsePhysicalSharedRows.observed14,SparsePhysicalSharedRows.observed15,SparsePhysicalSharedRows.observed16,SparsePhysicalSharedRows.observed17,SparsePhysicalSharedRows.observed18,SparsePhysicalSharedRows.observed19,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed20,SparsePhysicalSharedRows.observed21,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed22,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed23,SparsePhysicalSharedRows.observed39,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed25,SparsePhysicalSharedRows.observed26,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed27,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed28,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed29,SparsePhysicalSharedRows.observed40,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed31,SparsePhysicalSharedRows.observed32,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed33,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed34,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed35,SparsePhysicalSharedRows.observed36,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed41,SparsePhysicalSharedRows.observed42]
def stamps (i s:Cell):List Charge := ((ledgerRows[i.val]!).lookup s).getD []
def checkOne (i s:Cell)(a:Charge):Bool := match a.1 with
 | Sum.inl k=>decide (k=i ∧ a.2 ≤ PhysicalPayroll.fee 2 i s)
 | Sum.inr k=>decide (a.2 ≤ extra (k.val+1) i s)
def honest (j:Fin 8):Prop := ∀i:Cell,i.val/8=j.val → ∀s:Cell, (stamps i s).all (checkOne i s)=true
instance (j:Fin 8):Decidable (honest j) := by unfold honest;infer_instance
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem actuallyPrinted:∀i:Cell, (ledgerRows[i.val]!).all (fun e=>e.2.all (checkOne i e.1))=true:=by decide +kernel
theorem tariffs (i s:Cell) : (stamps i s).all (checkOne i s)=true :=
 SparsePhysicalSharedRows.printedLookupIsPaid (checkOne i) _ s (actuallyPrinted i)
theorem stampsPaid (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (i:Cell):SparseLedger.credit q (stamps i (q i)) := by
 intro a h
 have paid:=List.all_eq_true.mp (tariffs i (q i)) a h
 rcases a with ⟨k,v⟩
 cases k with
 | inl z=>
   obtain ⟨e,b⟩:=of_decide_eq_true paid
   subst z
   exact b
 | inr z=>
   have a:v ≤ extra (z.val+1) i (q i):=of_decide_eq_true paid
   have mem:z.val+1∈DS:=Finset.mem_Icc.mpr ⟨by omega,by omega⟩
   have b:=allBills q pin ord fit (z.val+1) mem i
   change v ≤ _ - _
   omega
def parcel (P:List RealChairScreen.Pair) : Parcel := ⟨P,P.flatMap fun p=>stamps p.1 p.2⟩
theorem truth (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (P:List RealChairScreen.Pair)(hp:RealChairScreen.physical P q):(parcel P).actual q := by
 refine ⟨hp,?_⟩
 intro e he
 obtain ⟨p,hp',he'⟩:=List.mem_flatMap.mp he
 rw [←hp p hp'] at he'
 exact stampsPaid q pin ord fit p.1 e he'
def donation (d:ℕ)(u:Slip):Bid := ⟨u.2, parcel ((owners d).zip u.1)⟩
def ticket (d:ℕ):Key := Sum.inr ⟨(d-1)%32, Nat.mod_lt _ (by decide)⟩
def printedBook (d:ℕ)(U:List Slip):Book := ⟨ticket d,U.map (donation d)⟩
theorem liveBook (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (d:ℕ)(hd:d∈DS)(U:List Slip)(a:authentic q d U):(printedBook d U).live q := by
 let u:Slip:=((owners d).map q,PacketSix.invoiceExcess q d)
 have h:=truth q pin ord fit _ (RealChairScreen.truePrintedTuple q (owners d))
 refine ⟨donation d u,List.mem_map.mpr ⟨u,a,rfl⟩,h.1,?_⟩
 intro c hc
 change c ∈ (ticket d,u.2)::(parcel ((owners d).zip u.1)).claims at hc
 rcases List.mem_cons.mp hc with eq|hc
 · subst c
   have bounds:=Finset.mem_Icc.mp hd
   have eq:(d-1)%32+1=d:=by omega
   change PacketSix.invoiceExcess q d ≤ PacketSix.invoiceExcess q ((d-1)%32+1)
   rw [eq]
 · exact h.2 c hc
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
def K10 : Book := printedBook 10 book10
def K12 : Book := printedBook 12 book12
def K15 : Book := printedBook 15 book15
def K16 : Book := printedBook 16 book16
def K18 : Book := printedBook 18 book18
def K21 : Book := printedBook 21 book21
def K22 : Book := printedBook 22 book22
def K26 : Book := printedBook 26 book26
def K27 : Book := printedBook 27 book27
def K28 : Book := printedBook 28 book28
def starting : Parcel := ⟨[(35,15)],[]⟩
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem eq10 : printedBook 10 book10 = K10 := by rfl
theorem eq12 : printedBook 12 book12 = K12 := by rfl
theorem eq15 : printedBook 15 book15 = K15 := by rfl
theorem eq16 : printedBook 16 book16 = K16 := by rfl
theorem eq18 : printedBook 18 book18 = K18 := by rfl
theorem eq21 : printedBook 21 book21 = K21 := by rfl
theorem eq22 : printedBook 22 book22 = K22 := by rfl
theorem eq26 : printedBook 26 book26 = K26 := by rfl
theorem eq27 : printedBook 27 book27 = K27 := by rfl
theorem eq28 : printedBook 28 book28 = K28 := by rfl
theorem startEq : parcel [(35,15)] = starting := by rfl
theorem collect {α:Type}(p:α→Prop)(a10 a12 a15 a16 a18 a21 a22 a26 a27 a28:α)(h10:p a10)(h12:p a12)(h15:p a15)(h16:p a16)(h18:p a18)(h21:p a21)(h22:p a22)(h26:p a26)(h27:p a27)(h28:p a28) : ∀u∈(#[a10,a12,a15,a16,a18,a21,a22,a26,a27,a28] : Array α),p u := by
 intro u h
 have hl:u∈[a10,a12,a15,a16,a18,a21,a22,a26,a27,a28] := by simpa using h
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
 rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
theorem offers (q:Board)(pin:realPins q)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)(high:137618≤OriginalGridArithmetic.original q)(sel:q 35=15) : starting.actual q ∧ ∀b∈(#[K10,K12,K15,K16,K18,K21,K22,K26,K27,K28] : Array Book), b.live q := by
 have hs:RealChairScreen.physical [(35,15)] q:=by intro e he;simp only [List.mem_singleton] at he;subst e;exact sel
 let one: ∀d∈DS, d∈short → ∀U:List Slip,RealChairScreen.physicalBookTest menus d (query d U)=true → (printedBook d U).live q := fun d hd sh U h=>liveBook q pin ord fit d hd U (realBook q pin ord fit high sel d hd sh U h)
 have p10:K10.live q := eq10 ▸ one 10 (by decide) (by decide) book10 page10
 have p12:K12.live q := eq12 ▸ one 12 (by decide) (by decide) book12 page12
 have p15:K15.live q := eq15 ▸ one 15 (by decide) (by decide) book15 page15
 have p16:K16.live q := eq16 ▸ one 16 (by decide) (by decide) book16 page16
 have p18:K18.live q := eq18 ▸ one 18 (by decide) (by decide) book18 page18
 have p21:K21.live q := eq21 ▸ one 21 (by decide) (by decide) book21 page21
 have p22:K22.live q := eq22 ▸ one 22 (by decide) (by decide) book22 page22
 have p26:K26.live q := eq26 ▸ one 26 (by decide) (by decide) book26 page26
 have p27:K27.live q := eq27 ▸ one 27 (by decide) (by decide) book27 page27
 have p28:K28.live q := eq28 ▸ one 28 (by decide) (by decide) book28 page28
 exact ⟨startEq ▸ truth q pin ord fit _ hs,collect (fun b:Book=>b.live q) K10 K12 K15 K16 K18 K21 K22 K26 K27 K28 p10 p12 p15 p16 p18 p21 p22 p26 p27 p28⟩
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
def printed : Array Frame := #[⟨1,[1,280]⟩,⟨4,[2,276]⟩,⟨8,[3,7]⟩,⟨3,[4,5,6]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨9,[8,65,142,219]⟩,⟨5,[9,23,37,38,51,64]⟩,⟨3,[10,13,21,22]⟩,⟨0,[11,12]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[14,19,20]⟩,⟨2,[15,17]⟩,⟨6,[16]⟩,⟨7,[]⟩,⟨6,[18]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[24,27,35,36]⟩,⟨0,[25,26]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[28,33,34]⟩,⟨2,[29,31]⟩,⟨6,[30]⟩,⟨7,[]⟩,⟨6,[32]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[39,42,50]⟩,⟨0,[40,41]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[43,48,49]⟩,⟨2,[44,46]⟩,⟨6,[45]⟩,⟨7,[]⟩,⟨6,[47]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨3,[52,55,63]⟩,⟨0,[53,54]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[56,61,62]⟩,⟨2,[57,59]⟩,⟨6,[58]⟩,⟨7,[]⟩,⟨6,[60]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨5,[66,87,108,109,125,141]⟩,⟨3,[67,76,85,86]⟩,⟨0,[68,73]⟩,⟨2,[69,71]⟩,⟨6,[70]⟩,⟨7,[]⟩,⟨6,[72]⟩,⟨7,[]⟩,⟨2,[74]⟩,⟨6,[75]⟩,⟨7,[]⟩,⟨0,[77,82]⟩,⟨2,[78,80]⟩,⟨6,[79]⟩,⟨7,[]⟩,⟨6,[81]⟩,⟨7,[]⟩,⟨2,[83]⟩,⟨6,[84]⟩,⟨7,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[88,97,106,107]⟩,⟨0,[89,94]⟩,⟨2,[90,92]⟩,⟨6,[91]⟩,⟨7,[]⟩,⟨6,[93]⟩,⟨7,[]⟩,⟨2,[95]⟩,⟨6,[96]⟩,⟨7,[]⟩,⟨0,[98,103]⟩,⟨2,[99,101]⟩,⟨6,[100]⟩,⟨7,[]⟩,⟨6,[102]⟩,⟨7,[]⟩,⟨2,[104]⟩,⟨6,[105]⟩,⟨7,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[110,117,124]⟩,⟨0,[111,116]⟩,⟨2,[112,114]⟩,⟨6,[113]⟩,⟨7,[]⟩,⟨6,[115]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[118,123]⟩,⟨2,[119,121]⟩,⟨6,[120]⟩,⟨7,[]⟩,⟨6,[122]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨3,[126,133,140]⟩,⟨0,[127,132]⟩,⟨2,[128,130]⟩,⟨6,[129]⟩,⟨7,[]⟩,⟨6,[131]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[134,139]⟩,⟨2,[135,137]⟩,⟨6,[136]⟩,⟨7,[]⟩,⟨6,[138]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨5,[143,164,185,186,202,218]⟩,⟨3,[144,153,162,163]⟩,⟨0,[145,150]⟩,⟨2,[146,148]⟩,⟨6,[147]⟩,⟨7,[]⟩,⟨6,[149]⟩,⟨7,[]⟩,⟨2,[151]⟩,⟨6,[152]⟩,⟨7,[]⟩,⟨0,[154,159]⟩,⟨2,[155,157]⟩,⟨6,[156]⟩,⟨7,[]⟩,⟨6,[158]⟩,⟨7,[]⟩,⟨2,[160]⟩,⟨6,[161]⟩,⟨7,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[165,174,183,184]⟩,⟨0,[166,171]⟩,⟨2,[167,169]⟩,⟨6,[168]⟩,⟨7,[]⟩,⟨6,[170]⟩,⟨7,[]⟩,⟨2,[172]⟩,⟨6,[173]⟩,⟨7,[]⟩,⟨0,[175,180]⟩,⟨2,[176,178]⟩,⟨6,[177]⟩,⟨7,[]⟩,⟨6,[179]⟩,⟨7,[]⟩,⟨2,[181]⟩,⟨6,[182]⟩,⟨7,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[187,194,201]⟩,⟨0,[188,193]⟩,⟨2,[189,191]⟩,⟨6,[190]⟩,⟨7,[]⟩,⟨6,[192]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[195,200]⟩,⟨2,[196,198]⟩,⟨6,[197]⟩,⟨7,[]⟩,⟨6,[199]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨3,[203,210,217]⟩,⟨0,[204,209]⟩,⟨2,[205,207]⟩,⟨6,[206]⟩,⟨7,[]⟩,⟨6,[208]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[211,216]⟩,⟨2,[212,214]⟩,⟨6,[213]⟩,⟨7,[]⟩,⟨6,[215]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨5,[220,234,248,249,262,275]⟩,⟨3,[221,224,232,233]⟩,⟨0,[222,223]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[225,230,231]⟩,⟨2,[226,228]⟩,⟨6,[227]⟩,⟨7,[]⟩,⟨6,[229]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[235,238,246,247]⟩,⟨0,[236,237]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[239,244,245]⟩,⟨2,[240,242]⟩,⟨6,[241]⟩,⟨7,[]⟩,⟨6,[243]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[250,253,261]⟩,⟨0,[251,252]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[254,259,260]⟩,⟨2,[255,257]⟩,⟨6,[256]⟩,⟨7,[]⟩,⟨6,[258]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨3,[263,266,274]⟩,⟨0,[264,265]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[267,272,273]⟩,⟨2,[268,270]⟩,⟨6,[269]⟩,⟨7,[]⟩,⟨6,[271]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[277]⟩,⟨3,[278]⟩,⟨5,[279]⟩,⟨9,[]⟩,⟨4,[281,531,533]⟩,⟨8,[282,286]⟩,⟨3,[283,284,285]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨9,[287,342,409,476]⟩,⟨5,[288,302,316,329]⟩,⟨3,[289,292,300,301]⟩,⟨0,[290,291]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[293,298,299]⟩,⟨2,[294,296]⟩,⟨6,[295]⟩,⟨7,[]⟩,⟨6,[297]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[303,306,314,315]⟩,⟨0,[304,305]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[307,312,313]⟩,⟨2,[308,310]⟩,⟨6,[309]⟩,⟨7,[]⟩,⟨6,[311]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[317,320,328]⟩,⟨0,[318,319]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[321,326,327]⟩,⟨2,[322,324]⟩,⟨6,[323]⟩,⟨7,[]⟩,⟨6,[325]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨3,[330,333,341]⟩,⟨0,[331,332]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[334,339,340]⟩,⟨2,[335,337]⟩,⟨6,[336]⟩,⟨7,[]⟩,⟨6,[338]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨5,[343,360,377,393]⟩,⟨3,[344,351,358,359]⟩,⟨0,[345,350]⟩,⟨2,[346,348]⟩,⟨6,[347]⟩,⟨7,[]⟩,⟨6,[349]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[352,357]⟩,⟨2,[353,355]⟩,⟨6,[354]⟩,⟨7,[]⟩,⟨6,[356]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[361,368,375,376]⟩,⟨0,[362,367]⟩,⟨2,[363,365]⟩,⟨6,[364]⟩,⟨7,[]⟩,⟨6,[366]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[369,374]⟩,⟨2,[370,372]⟩,⟨6,[371]⟩,⟨7,[]⟩,⟨6,[373]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[378,385,392]⟩,⟨0,[379,384]⟩,⟨2,[380,382]⟩,⟨6,[381]⟩,⟨7,[]⟩,⟨6,[383]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[386,391]⟩,⟨2,[387,389]⟩,⟨6,[388]⟩,⟨7,[]⟩,⟨6,[390]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨3,[394,401,408]⟩,⟨0,[395,400]⟩,⟨2,[396,398]⟩,⟨6,[397]⟩,⟨7,[]⟩,⟨6,[399]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[402,407]⟩,⟨2,[403,405]⟩,⟨6,[404]⟩,⟨7,[]⟩,⟨6,[406]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨5,[410,427,444,460]⟩,⟨3,[411,418,425,426]⟩,⟨0,[412,417]⟩,⟨2,[413,415]⟩,⟨6,[414]⟩,⟨7,[]⟩,⟨6,[416]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[419,424]⟩,⟨2,[420,422]⟩,⟨6,[421]⟩,⟨7,[]⟩,⟨6,[423]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[428,435,442,443]⟩,⟨0,[429,434]⟩,⟨2,[430,432]⟩,⟨6,[431]⟩,⟨7,[]⟩,⟨6,[433]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[436,441]⟩,⟨2,[437,439]⟩,⟨6,[438]⟩,⟨7,[]⟩,⟨6,[440]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[445,452,459]⟩,⟨0,[446,451]⟩,⟨2,[447,449]⟩,⟨6,[448]⟩,⟨7,[]⟩,⟨6,[450]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[453,458]⟩,⟨2,[454,456]⟩,⟨6,[455]⟩,⟨7,[]⟩,⟨6,[457]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨3,[461,468,475]⟩,⟨0,[462,467]⟩,⟨2,[463,465]⟩,⟨6,[464]⟩,⟨7,[]⟩,⟨6,[466]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[469,474]⟩,⟨2,[470,472]⟩,⟨6,[471]⟩,⟨7,[]⟩,⟨6,[473]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨5,[477,491,505,518]⟩,⟨3,[478,481,489,490]⟩,⟨0,[479,480]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[482,487,488]⟩,⟨2,[483,485]⟩,⟨6,[484]⟩,⟨7,[]⟩,⟨6,[486]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[492,495,503,504]⟩,⟨0,[493,494]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[496,501,502]⟩,⟨2,[497,499]⟩,⟨6,[498]⟩,⟨7,[]⟩,⟨6,[500]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨3,[506,509,517]⟩,⟨0,[507,508]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[510,515,516]⟩,⟨2,[511,513]⟩,⟨6,[512]⟩,⟨7,[]⟩,⟨6,[514]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨3,[519,522,530]⟩,⟨0,[520,521]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[523,528,529]⟩,⟨2,[524,526]⟩,⟨6,[525]⟩,⟨7,[]⟩,⟨6,[527]⟩,⟨7,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[532]⟩,⟨3,[]⟩,⟨0,[]⟩]
def library : Array Book := #[K10,K12,K15,K16,K18,K21,K22,K26,K27,K28]
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
def point0 : Parcel := starting
def point1 : Parcel := takeRow point0 K12 0
def point2 : Parcel := takeRow point1 K18 0
def point3 : Parcel := takeRow point2 K27 3
def point7 : Parcel := takeRow point2 K27 6
def point8 : Parcel := takeRow point7 K28 0
def point65 : Parcel := takeRow point7 K28 1
def point142 : Parcel := takeRow point7 K28 4
def point219 : Parcel := takeRow point7 K28 5
def point276 : Parcel := takeRow point1 K18 3
def point280 : Parcel := takeRow point0 K12 1
def point281 : Parcel := takeRow point280 K18 1
def point282 : Parcel := takeRow point281 K27 3
def point286 : Parcel := takeRow point281 K27 6
def point287 : Parcel := takeRow point286 K28 0
def point342 : Parcel := takeRow point286 K28 1
def point409 : Parcel := takeRow point286 K28 4
def point476 : Parcel := takeRow point286 K28 5
def point531 : Parcel := takeRow point280 K18 2
def point533 : Parcel := takeRow point280 K18 3
theorem gate0 : indices point0 K12 = [0,1] := by decide +kernel
theorem gate1 : indices point1 K18 = [0,3] := by decide +kernel
theorem gate2 : indices point2 K27 = [3,6] := by decide +kernel
theorem gate7 : indices point7 K28 = [0,1,4,5] := by decide +kernel
theorem gate280 : indices point280 K18 = [1,2,3] := by decide +kernel
theorem gate281 : indices point281 K27 = [3,6] := by decide +kernel
theorem gate286 : indices point286 K28 = [0,1,4,5] := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem smallGate142 : indices point142 K21 = [12,13,14,19,20,22] := by decide +kernel
theorem smallEnd143 : verify 7 printed library (takeRow point142 K21 12) 143 = true := by decide +kernel
theorem smallEnd164 : verify 7 printed library (takeRow point142 K21 13) 164 = true := by decide +kernel
theorem smallEnd185 : verify 7 printed library (takeRow point142 K21 14) 185 = true := by decide +kernel
theorem smallEnd186 : verify 7 printed library (takeRow point142 K21 19) 186 = true := by decide +kernel
theorem smallEnd202 : verify 7 printed library (takeRow point142 K21 20) 202 = true := by decide +kernel
theorem smallEnd218 : verify 7 printed library (takeRow point142 K21 22) 218 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem smallGate342 : indices point342 K21 = [12,13,19,20] := by decide +kernel
theorem smallEnd343 : verify 7 printed library (takeRow point342 K21 12) 343 = true := by decide +kernel
theorem smallEnd360 : verify 7 printed library (takeRow point342 K21 13) 360 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem smallEnd377 : verify 7 printed library (takeRow point342 K21 19) 377 = true := by decide +kernel
theorem smallEnd393 : verify 7 printed library (takeRow point342 K21 20) 393 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem terminal219 : verify 8 printed library point219 219 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem terminal276 : verify 10 printed library point276 276 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem terminal282 : verify 9 printed library point282 282 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem terminal287 : verify 8 printed library point287 287 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem terminal3 : verify 9 printed library point3 3 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem terminal409 : verify 8 printed library point409 409 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem terminal476 : verify 8 printed library point476 476 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem terminal531 : verify 10 printed library point531 531 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem noOffer533 : indices point533 K10=[] := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem terminal65 : verify 8 printed library point65 65 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
theorem terminal8 : verify 8 printed library point8 8 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
open Del8 (Cell Board)
open SparseLedger
structure Context (q:Board) : Prop where
 ord : ∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2
 nn : ∀k,0≤funds q k
 cap : (∑k:Key,funds q k)≤13787
 books : ∀b∈library,b.live q
theorem impossible533 (q:Board)(ctx:Context q)(h:point533.actual q) : False := by
 have hb:(library[0]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,_⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point533 K10 h hb
 rw [noOffer533] at hj
 cases hj
theorem impossible531 (q:Board)(ctx:Context q)(h:point531.actual q) : False := by
 have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 10 point531 h 531
 exact Bool.false_ne_true (no.symm.trans terminal531)
theorem impossible476 (q:Board)(ctx:Context q)(h:point476.actual q) : False := by
 have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 8 point476 h 476
 exact Bool.false_ne_true (no.symm.trans terminal476)
theorem impossible409 (q:Board)(ctx:Context q)(h:point409.actual q) : False := by
 have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 8 point409 h 409
 exact Bool.false_ne_true (no.symm.trans terminal409)
theorem impossible342 (q:Board)(ctx:Context q)(h:point342.actual q) : False := by
 have hb:(library[5]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point342 K21 h hb
 rw [smallGate342] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl|rfl|rfl
 · have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 (takeRow point342 K21 12) hp 343
   exact Bool.false_ne_true (no.symm.trans smallEnd343)
 · have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 (takeRow point342 K21 13) hp 360
   exact Bool.false_ne_true (no.symm.trans smallEnd360)
 · have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 (takeRow point342 K21 19) hp 377
   exact Bool.false_ne_true (no.symm.trans smallEnd377)
 · have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 (takeRow point342 K21 20) hp 393
   exact Bool.false_ne_true (no.symm.trans smallEnd393)
theorem impossible287 (q:Board)(ctx:Context q)(h:point287.actual q) : False := by
 have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 8 point287 h 287
 exact Bool.false_ne_true (no.symm.trans terminal287)
theorem impossible286 (q:Board)(ctx:Context q)(h:point286.actual q) : False := by
 have hb:(library[9]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point286 K28 h hb
 rw [gate286] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl|rfl|rfl
 · exact impossible287 q ctx hp
 · exact impossible342 q ctx hp
 · exact impossible409 q ctx hp
 · exact impossible476 q ctx hp
theorem impossible282 (q:Board)(ctx:Context q)(h:point282.actual q) : False := by
 have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 9 point282 h 282
 exact Bool.false_ne_true (no.symm.trans terminal282)
theorem impossible281 (q:Board)(ctx:Context q)(h:point281.actual q) : False := by
 have hb:(library[8]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point281 K27 h hb
 rw [gate281] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl
 · exact impossible282 q ctx hp
 · exact impossible286 q ctx hp
theorem impossible280 (q:Board)(ctx:Context q)(h:point280.actual q) : False := by
 have hb:(library[4]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point280 K18 h hb
 rw [gate280] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl|rfl
 · exact impossible281 q ctx hp
 · exact impossible531 q ctx hp
 · exact impossible533 q ctx hp
theorem impossible276 (q:Board)(ctx:Context q)(h:point276.actual q) : False := by
 have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 10 point276 h 276
 exact Bool.false_ne_true (no.symm.trans terminal276)
theorem impossible219 (q:Board)(ctx:Context q)(h:point219.actual q) : False := by
 have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 8 point219 h 219
 exact Bool.false_ne_true (no.symm.trans terminal219)
theorem impossible142 (q:Board)(ctx:Context q)(h:point142.actual q) : False := by
 have hb:(library[5]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point142 K21 h hb
 rw [smallGate142] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
 · have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 (takeRow point142 K21 12) hp 143
   exact Bool.false_ne_true (no.symm.trans smallEnd143)
 · have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 (takeRow point142 K21 13) hp 164
   exact Bool.false_ne_true (no.symm.trans smallEnd164)
 · have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 (takeRow point142 K21 14) hp 185
   exact Bool.false_ne_true (no.symm.trans smallEnd185)
 · have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 (takeRow point142 K21 19) hp 186
   exact Bool.false_ne_true (no.symm.trans smallEnd186)
 · have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 (takeRow point142 K21 20) hp 202
   exact Bool.false_ne_true (no.symm.trans smallEnd202)
 · have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 7 (takeRow point142 K21 22) hp 218
   exact Bool.false_ne_true (no.symm.trans smallEnd218)
theorem impossible65 (q:Board)(ctx:Context q)(h:point65.actual q) : False := by
 have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 8 point65 h 65
 exact Bool.false_ne_true (no.symm.trans terminal65)
theorem impossible8 (q:Board)(ctx:Context q)(h:point8.actual q) : False := by
 have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 8 point8 h 8
 exact Bool.false_ne_true (no.symm.trans terminal8)
theorem impossible7 (q:Board)(ctx:Context q)(h:point7.actual q) : False := by
 have hb:(library[9]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point7 K28 h hb
 rw [gate7] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl|rfl|rfl
 · exact impossible8 q ctx hp
 · exact impossible65 q ctx hp
 · exact impossible142 q ctx hp
 · exact impossible219 q ctx hp
theorem impossible3 (q:Board)(ctx:Context q)(h:point3.actual q) : False := by
 have no:=invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 9 point3 h 3
 exact Bool.false_ne_true (no.symm.trans terminal3)
theorem impossible2 (q:Board)(ctx:Context q)(h:point2.actual q) : False := by
 have hb:(library[8]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point2 K27 h hb
 rw [gate2] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl
 · exact impossible3 q ctx hp
 · exact impossible7 q ctx hp
theorem impossible1 (q:Board)(ctx:Context q)(h:point1.actual q) : False := by
 have hb:(library[4]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point1 K18 h hb
 rw [gate1] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl
 · exact impossible2 q ctx hp
 · exact impossible276 q ctx hp
theorem impossible0 (q:Board)(ctx:Context q)(h:point0.actual q) : False := by
 have hb:(library[1]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point0 K12 h hb
 rw [gate0] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl
 · exact impossible1 q ctx hp
 · exact impossible280 q ctx hp
theorem originalSeat15Impossible (q:Board)(pin:realPins q)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)(high:137618≤OriginalGridArithmetic.original q)(sel:q 35=15):False := by
 obtain ⟨a,b⟩:=offers q pin ord fit high sel
 obtain ⟨nn,cap⟩:=ledger q pin ord fit high
 exact impossible0 q ⟨ord,nn,cap,b⟩ a
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch15
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
open SparseLedger
abbrev Slip := List Cell × ℤ
def row (d:ℕ)(ss:List Cell):Slip := (ss, printedCost d ss-floor d)
def query (d:ℕ)(U:List Slip)(ss:List Cell):Bool :=
 if (row d ss).2 > 13787 then true else decide (row d ss ∈ U)
def authentic (q:Board)(d:ℕ)(U:List Slip):Prop :=
 ((owners d).map q, PacketSix.invoiceExcess q d) ∈ U
def seats : Array (List Cell) := #[[19,20,26,27],[19,20,26,29,34,37,43,44],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,25,30,33,38,51,52],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,50,53,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[10,13,17,22,41,46,50,53],[3,4,9,14,24,31,32,39,49,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[23,47,58,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,14,24,31,32,39,49,54,59,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[24,32,40,49,58,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,5,16,23,40,47,58,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[23,47,58,61],[2,3,4,5,16,23,24,31,32,39,40,47,58,59,60,61],[3,4,9,24,31,32,39,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[56],[10,13,17,22,41,46,50,53],[3,4,9,14,24,31,32,39,59,60],[2,5,9,14,16,23,40,47,49,54,58,61],[1,6,8,15,48,57,62],[11,12,18,21,25,30,33,38,42,45,51,52],[63],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[1,2,5,6,8,15,16,23],[10,13,17,22,41,46,50,53],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,9,14,24,31,32,39,49,54,59,60],[55],[20,26,27,28],[10,13,17,22,41,46,50,53],[10,13,17,22,41,46,50,53],[15,57,62],[26,27,28,29,34],[1,6,8,15,48,57,62],[27,28,29,34,35],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[1,2,5,6,8,15,16,23,40,47,48,57,58,61,62],[11,12,25,30,33,38,51,52],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,5,16,23,40,47,58,61],[10,13,17,22,41,46,50,53],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,58,59,60,61],[29,34,35,36,37],[1,6,8,48,62],[3,4,9,14,24,31,32,39,49,54,59,60],[1,6,8,15,48,57,62],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[35,36,37,43],[0],[36,37,43,44],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[1,6,8,15,48,57,62],[40,47,48,57,58,61,62]]
def menus (i:Cell):List Cell := seats[i.val]!
theorem coverage : ∀i s:Cell,allowed Hall684.smallest i s → pairOK 35 55 i s → s∈menus i := by decide +kernel
theorem actualMenu (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(sel:q 35=55) : ∀i,q i∈menus i := by
 intro i
 have b:=actualPair q pin ord fit high 35 i
 rw [sel] at b
 exact coverage i _ (Hall684.next q pin ord fit high i) b
theorem realBook (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(sel:q 35=55)
 (d:ℕ)(ds:d∈DS)(sh:d∈short)(U:List Slip)
 (tab:RealChairScreen.physicalBookTest menus d (query d U)=true) : authentic q d U := by
 have b:=RealChairScreen.physicalBookSound menus d (query d U) q (actualMenu q pin ord fit high sel) ord tab
 have e:=PacketSix.envelope q pin ord fit high {d} (by simpa using ds)
 simp only [Finset.sum_singleton] at e
 have c: (row d ((owners d).map q)).2=PacketSix.invoiceExcess q d := by
   unfold row PacketSix.invoiceExcess
   simp only [printedCorrect d sh q pin]
 have l : ¬ (row d ((owners d).map q)).2>13787 := by omega
 simp only [query,if_neg l,decide_eq_true_eq] at b
 change ((owners d).map q,_)∈U
 simpa only [row, printedCorrect d sh q pin, PacketSix.invoiceExcess] using b
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
def book10 : List Slip := [([3,61,57,5],0),([4,58,62,2],0),([24,47,15,40],0),([9,61,15,40],3205),([59,58,15,2],3205),([3,58,62,2],4096),([4,61,57,5],4096),([9,23,62,40],4096),([9,58,62,5],4096),([9,61,62,2],4096),([14,58,15,40],4096),([24,23,62,16],4096),([31,23,57,16],4096),([32,47,15,40],4096),([49,23,15,40],4096),([49,58,15,5],4096),([49,61,15,2],4096),([9,47,57,5],4987),([9,47,62,16],4987),([14,23,57,40],4987),([14,58,57,5],4987),([14,61,57,2],4987),([49,23,57,5],4987),([49,47,15,16],4987),([14,47,57,16],5878),([3,61,15,40],7301),([4,58,15,40],7301),([60,58,15,2],7301),([32,23,57,5],8192),([32,23,62,2],8192),([32,23,62,16],8192),([39,23,57,16],8192),([24,47,57,5],9083),([24,47,62,2],9083)]
theorem page10 : RealChairScreen.physicalBookTest menus 10 (query 10 book10)=true := by decide +kernel
def book12 : List Slip := [([58,55],0),([61,55],0)]
theorem page12 : RealChairScreen.physicalBookTest menus 12 (query 12 book12)=true := by decide +kernel
def book16 : List Slip := [([49,2,61],0),([49,5,58],0),([49,16,47],0),([49,23,40],0),([58,1,61],0),([58,6,48],0),([59,2,58],0),([58,5,48],667),([58,5,57],960),([58,6,40],1861),([58,5,40],2528),([40,23,48],4245),([40,15,57],4538),([40,23,57],4538),([40,6,58],5439),([40,2,61],6106),([40,5,58],6106),([40,16,47],6106),([58,2,61],6106),([58,15,40],6106),([58,16,47],6106),([58,23,40],6106),([60,2,58],8192),([40,2,62],9519),([40,15,58],9684),([40,23,58],9684),([58,8,47],9684),([49,1,61],10278),([49,6,57],10571),([49,5,57],11238),([59,5,48],12081),([49,1,62],13691)]
theorem page16 : RealChairScreen.physicalBookTest menus 16 (query 16 book16)=true := by decide +kernel
def book18 : List Slip := [([5,55,48],0),([2,55,48],2),([58,55,1],12630),([40,55,1],12858),([40,55,6],13428)]
theorem page18 : RealChairScreen.physicalBookTest menus 18 (query 18 book18)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
def book14 : List Slip := [([9,6,57,62],0),([9,6,62,57],0),([9,15,48,62],0),([9,15,62,48],0),([9,48,15,62],0),([9,48,62,15],0),([9,57,6,62],0),([9,57,62,6],0),([9,62,6,57],0),([9,62,15,48],0),([9,62,48,15],0),([9,62,57,6],0),([14,1,57,62],0),([14,1,62,57],0),([14,57,1,62],0),([14,57,62,1],0),([14,62,1,57],0),([14,62,57,1],0),([39,8,15,57],0),([39,8,57,15],0),([39,15,8,57],0),([39,15,57,8],0),([39,57,8,15],0),([39,57,15,8],0),([54,1,8,62],0),([54,1,62,8],0),([54,8,1,62],0),([54,8,62,1],0),([54,62,1,8],0),([54,62,8,1],0),([60,1,15,57],0),([60,1,57,15],0),([60,15,1,57],0),([60,15,57,1],0),([60,57,1,15],0),([60,57,15,1],0),([9,6,48,62],656),([9,6,62,48],656),([9,48,6,62],656),([9,48,62,6],656),([9,62,6,48],656),([9,62,48,6],656),([14,1,48,62],656),([14,1,62,48],656),([14,48,1,62],656),([14,48,62,1],656),([14,62,1,48],656),([14,62,48,1],656),([54,1,15,57],1924),([54,1,57,15],1924),([54,8,15,57],1924),([54,8,57,15],1924),([54,15,1,57],1924),([54,15,8,57],1924),([54,15,57,1],1924),([54,15,57,8],1924),([54,57,1,15],1924),([54,57,8,15],1924),([54,57,15,1],1924),([54,57,15,8],1924),([32,8,15,62],2010),([32,8,62,15],2010),([32,15,8,62],2010),([32,15,62,8],2010),([32,62,8,15],2010),([32,62,15,8],2010),([14,15,48,57],2580),([14,15,57,48],2580),([14,48,15,57],2580),([14,48,57,15],2580),([14,57,15,48],2580),([14,57,48,15],2580),([54,1,6,57],2580),([54,1,15,48],2580),([54,1,48,15],2580),([54,1,57,6],2580),([54,6,1,57],2580),([54,6,8,57],2580),([54,6,57,1],2580),([54,6,57,8],2580),([54,8,6,57],2580),([54,8,15,48],2580),([54,8,48,15],2580),([54,8,57,6],2580),([54,15,1,48],2580),([54,15,8,48],2580),([54,15,48,1],2580),([54,15,48,8],2580),([54,48,1,15],2580),([54,48,8,15],2580),([54,48,15,1],2580),([54,48,15,8],2580),([54,57,1,6],2580),([54,57,6,1],2580),([54,57,6,8],2580),([54,57,8,6],2580),([59,6,8,62],2666),([59,6,62,8],2666),([59,8,6,62],2666),([59,8,62,6],2666),([59,62,6,8],2666),([59,62,8,6],2666),([49,1,15,62],2884),([49,1,62,15],2884),([49,8,15,62],2884),([49,8,62,15],2884),([49,15,1,62],2884),([49,15,8,62],2884),([49,15,62,1],2884),([49,15,62,8],2884),([49,62,1,15],2884),([49,62,8,15],2884),([49,62,15,1],2884),([49,62,15,8],2884),([14,6,48,57],3236),([14,6,57,48],3236),([14,48,6,57],3236),([14,48,57,6],3236),([14,57,6,48],3236),([14,57,48,6],3236),([49,1,6,62],3540),([49,1,62,6],3540),([49,6,1,62],3540),([49,6,8,62],3540),([49,6,62,1],3540),([49,6,62,8],3540),([49,8,6,62],3540),([49,8,62,6],3540),([49,62,1,6],3540),([49,62,6,1],3540),([49,62,6,8],3540),([49,62,8,6],3540),([49,6,15,57],5464),([49,6,57,15],5464),([49,15,6,57],5464),([49,15,57,6],5464),([49,57,6,15],5464),([49,57,15,6],5464),([49,6,15,48],6120),([49,6,48,15],6120),([49,15,6,48],6120),([49,15,48,6],6120),([49,48,6,15],6120),([49,48,15,6],6120),([3,6,48,62],6800),([3,6,62,48],6800),([3,48,6,62],6800),([3,48,62,6],6800),([3,62,6,48],6800),([3,62,48,6],6800),([39,1,8,62],10364),([39,1,62,8],10364),([39,8,1,62],10364),([39,8,62,1],10364),([39,62,1,8],10364),([39,62,8,1],10364),([39,6,8,57],12944),([39,6,57,8],12944),([39,8,6,57],12944),([39,8,15,48],12944),([39,8,48,15],12944),([39,8,57,6],12944),([39,15,8,48],12944),([39,15,48,8],12944),([39,48,8,15],12944),([39,48,15,8],12944),([39,57,6,8],12944),([39,57,8,6],12944),([60,1,6,57],12944),([60,1,15,48],12944),([60,1,48,15],12944),([60,1,57,6],12944),([60,6,1,57],12944),([60,6,57,1],12944),([60,15,1,48],12944),([60,15,48,1],12944),([60,48,1,15],12944),([60,48,15,1],12944),([60,57,1,6],12944),([60,57,6,1],12944)]
theorem page14 : RealChairScreen.physicalBookTest menus 14 (query 14 book14)=true := by decide +kernel
def book15 : List Slip := [([9,62],0),([14,48],0),([49,6],0),([54,1],0),([61,1],0),([2,61],979),([3,61],979),([58,6],1351),([16,47],1462),([24,47],1462),([32,23],1462),([23,48],2100),([47,8],2238),([54,8],2238),([4,58],2463),([5,58],2463),([60,2],3182),([23,40],3310),([31,40],3310),([39,16],3310),([49,15],3578),([40,23],3838),([61,2],4056),([59,5],4242),([14,57],4352),([58,5],4457),([40,15],4538),([2,62],4929),([47,16],5686),([5,57],5833),([9,47],12206),([9,61],12434)]
theorem page15 : RealChairScreen.physicalBookTest menus 15 (query 15 book15)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
def book20 : List Slip := [([47,57],0),([47,62],0),([58,15],0),([61,15],0),([23,57],891),([23,62],891)]
theorem page20 : RealChairScreen.physicalBookTest menus 20 (query 20 book20)=true := by decide +kernel
def book21 : List Slip := [([16,6,62],0),([16,62,6],0),([23,57,1],0),([24,6,62],0),([24,62,6],0),([31,57,1],0),([32,6,62],0),([32,62,6],0),([39,57,1],0),([40,6,62],0),([40,62,6],0),([47,57,1],0),([59,15,8],0),([60,15,8],0),([61,15,8],0),([23,1,57],1772),([31,1,57],1772),([39,1,57],1772),([47,1,57],1772),([59,8,15],3136),([60,8,15],3136),([61,8,15],3136),([58,15,8],8624),([58,8,15],11760)]
theorem page21 : RealChairScreen.physicalBookTest menus 21 (query 21 book21)=true := by decide +kernel
def book22 : List Slip := [([3,60],0),([3,61],0),([4,58],0),([4,59],0),([24,39],0),([24,47],0),([31,32],0),([31,40],0),([32,23],0),([39,16],0),([59,4],0),([59,5],0),([60,2],0),([60,3],0),([9,47],4537),([9,54],4537),([9,61],4537),([32,31],5270),([39,24],5270),([3,59],10240),([4,60],10240),([32,39],10240),([39,32],10240),([59,3],10240),([60,4],10240)]
theorem page22 : RealChairScreen.physicalBookTest menus 22 (query 22 book22)=true := by decide +kernel
def book26 : List Slip := [([3,60],0),([3,61],0),([4,58],0),([4,59],0),([24,47],0),([31,40],0),([32,23],0),([39,16],0),([59,4],0),([59,5],0),([60,2],0),([60,3],0),([24,39],7318),([31,32],7318),([32,31],7318),([39,24],7318),([3,59],12288),([4,60],12288),([9,47],12288),([9,61],12288),([59,3],12288),([60,4],12288)]
theorem page26 : RealChairScreen.physicalBookTest menus 26 (query 26 book26)=true := by decide +kernel
def book28 : List Slip := [([1,62],0),([6,57],0),([15,48],0),([48,15],0),([57,6],0),([62,1],0)]
theorem page28 : RealChairScreen.physicalBookTest menus 28 (query 28 book28)=true := by decide +kernel
def book32 : List Slip := [([1,62],0),([2,61],0),([5,58],0),([15,48],0),([16,47],0),([23,40],0),([1,61],534),([23,48],651),([6,57],4888),([8,62],5980),([5,57],7213)]
theorem page32 : RealChairScreen.physicalBookTest menus 32 (query 32 book32)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
def ledgerRows : Array (List (Cell×List Charge)) := #[SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed1,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed2,SparsePhysicalSharedRows.observed3,SparsePhysicalSharedRows.observed4,SparsePhysicalSharedRows.observed5,SparsePhysicalSharedRows.observed6,SparsePhysicalSharedRows.observed7,SparsePhysicalSharedRows.observed8,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed9,SparsePhysicalSharedRows.observed10,SparsePhysicalSharedRows.observed11,SparsePhysicalSharedRows.observed12,SparsePhysicalSharedRows.observed13,SparsePhysicalSharedRows.observed14,SparsePhysicalSharedRows.observed15,SparsePhysicalSharedRows.observed16,SparsePhysicalSharedRows.observed17,SparsePhysicalSharedRows.observed18,SparsePhysicalSharedRows.observed19,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed20,SparsePhysicalSharedRows.observed21,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed22,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed23,SparsePhysicalSharedRows.observed24,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed25,SparsePhysicalSharedRows.observed26,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed43,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed29,SparsePhysicalSharedRows.observed44,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed31,SparsePhysicalSharedRows.observed32,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed33,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed34,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed35,SparsePhysicalSharedRows.observed36,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed45,SparsePhysicalSharedRows.observed46]
def stamps (i s:Cell):List Charge := ((ledgerRows[i.val]!).lookup s).getD []
def checkOne (i s:Cell)(a:Charge):Bool := match a.1 with
 | Sum.inl k=>decide (k=i ∧ a.2 ≤ PhysicalPayroll.fee 2 i s)
 | Sum.inr k=>decide (a.2 ≤ extra (k.val+1) i s)
def honest (j:Fin 8):Prop := ∀i:Cell,i.val/8=j.val → ∀s:Cell, (stamps i s).all (checkOne i s)=true
instance (j:Fin 8):Decidable (honest j) := by unfold honest;infer_instance
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
theorem actuallyPrinted:∀i:Cell, (ledgerRows[i.val]!).all (fun e=>e.2.all (checkOne i e.1))=true:=by decide +kernel
theorem tariffs (i s:Cell) : (stamps i s).all (checkOne i s)=true :=
 SparsePhysicalSharedRows.printedLookupIsPaid (checkOne i) _ s (actuallyPrinted i)
theorem stampsPaid (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (i:Cell):SparseLedger.credit q (stamps i (q i)) := by
 intro a h
 have paid:=List.all_eq_true.mp (tariffs i (q i)) a h
 rcases a with ⟨k,v⟩
 cases k with
 | inl z=>
   obtain ⟨e,b⟩:=of_decide_eq_true paid
   subst z
   exact b
 | inr z=>
   have a:v ≤ extra (z.val+1) i (q i):=of_decide_eq_true paid
   have mem:z.val+1∈DS:=Finset.mem_Icc.mpr ⟨by omega,by omega⟩
   have b:=allBills q pin ord fit (z.val+1) mem i
   change v ≤ _ - _
   omega
def parcel (P:List RealChairScreen.Pair) : Parcel := ⟨P,P.flatMap fun p=>stamps p.1 p.2⟩
theorem truth (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (P:List RealChairScreen.Pair)(hp:RealChairScreen.physical P q):(parcel P).actual q := by
 refine ⟨hp,?_⟩
 intro e he
 obtain ⟨p,hp',he'⟩:=List.mem_flatMap.mp he
 rw [←hp p hp'] at he'
 exact stampsPaid q pin ord fit p.1 e he'
def donation (d:ℕ)(u:Slip):Bid := ⟨u.2, parcel ((owners d).zip u.1)⟩
def ticket (d:ℕ):Key := Sum.inr ⟨(d-1)%32, Nat.mod_lt _ (by decide)⟩
def printedBook (d:ℕ)(U:List Slip):Book := ⟨ticket d,U.map (donation d)⟩
theorem liveBook (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (d:ℕ)(hd:d∈DS)(U:List Slip)(a:authentic q d U):(printedBook d U).live q := by
 let u:Slip:=((owners d).map q,PacketSix.invoiceExcess q d)
 have h:=truth q pin ord fit _ (RealChairScreen.truePrintedTuple q (owners d))
 refine ⟨donation d u,List.mem_map.mpr ⟨u,a,rfl⟩,h.1,?_⟩
 intro c hc
 change c ∈ (ticket d,u.2)::(parcel ((owners d).zip u.1)).claims at hc
 rcases List.mem_cons.mp hc with eq|hc
 · subst c
   have bounds:=Finset.mem_Icc.mp hd
   have eq:(d-1)%32+1=d:=by omega
   change PacketSix.invoiceExcess q d ≤ PacketSix.invoiceExcess q ((d-1)%32+1)
   rw [eq]
 · exact h.2 c hc
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
def K10 : Book := printedBook 10 book10
def K12 : Book := printedBook 12 book12
def K14 : Book := printedBook 14 book14
def K15 : Book := printedBook 15 book15
def K16 : Book := printedBook 16 book16
def K18 : Book := printedBook 18 book18
def K20 : Book := printedBook 20 book20
def K21 : Book := printedBook 21 book21
def K22 : Book := printedBook 22 book22
def K26 : Book := printedBook 26 book26
def K28 : Book := printedBook 28 book28
def K32 : Book := printedBook 32 book32
def starting : Parcel := ⟨[(35,55)],[]⟩
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
theorem eq10 : printedBook 10 book10 = K10 := by rfl
theorem eq12 : printedBook 12 book12 = K12 := by rfl
theorem eq14 : printedBook 14 book14 = K14 := by rfl
theorem eq15 : printedBook 15 book15 = K15 := by rfl
theorem eq16 : printedBook 16 book16 = K16 := by rfl
theorem eq18 : printedBook 18 book18 = K18 := by rfl
theorem eq20 : printedBook 20 book20 = K20 := by rfl
theorem eq21 : printedBook 21 book21 = K21 := by rfl
theorem eq22 : printedBook 22 book22 = K22 := by rfl
theorem eq26 : printedBook 26 book26 = K26 := by rfl
theorem eq28 : printedBook 28 book28 = K28 := by rfl
theorem eq32 : printedBook 32 book32 = K32 := by rfl
theorem startEq : parcel [(35,55)] = starting := by rfl
theorem collect {α:Type}(p:α→Prop)(a10 a12 a14 a15 a16 a18 a20 a21 a22 a26 a28 a32:α)(h10:p a10)(h12:p a12)(h14:p a14)(h15:p a15)(h16:p a16)(h18:p a18)(h20:p a20)(h21:p a21)(h22:p a22)(h26:p a26)(h28:p a28)(h32:p a32) : ∀u∈(#[a10,a12,a14,a15,a16,a18,a20,a21,a22,a26,a28,a32] : Array α),p u := by
 intro u h
 have hl:u∈[a10,a12,a14,a15,a16,a18,a20,a21,a22,a26,a28,a32] := by simpa using h
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
 rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
theorem offers (q:Board)(pin:realPins q)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)(high:137618≤OriginalGridArithmetic.original q)(sel:q 35=55) : starting.actual q ∧ ∀b∈(#[K10,K12,K14,K15,K16,K18,K20,K21,K22,K26,K28,K32] : Array Book), b.live q := by
 have hs:RealChairScreen.physical [(35,55)] q:=by intro e he;simp only [List.mem_singleton] at he;subst e;exact sel
 let one: ∀d∈DS, d∈short → ∀U:List Slip,RealChairScreen.physicalBookTest menus d (query d U)=true → (printedBook d U).live q := fun d hd sh U h=>liveBook q pin ord fit d hd U (realBook q pin ord fit high sel d hd sh U h)
 have p10:K10.live q := eq10 ▸ one 10 (by decide) (by decide) book10 page10
 have p12:K12.live q := eq12 ▸ one 12 (by decide) (by decide) book12 page12
 have p14:K14.live q := eq14 ▸ one 14 (by decide) (by decide) book14 page14
 have p15:K15.live q := eq15 ▸ one 15 (by decide) (by decide) book15 page15
 have p16:K16.live q := eq16 ▸ one 16 (by decide) (by decide) book16 page16
 have p18:K18.live q := eq18 ▸ one 18 (by decide) (by decide) book18 page18
 have p20:K20.live q := eq20 ▸ one 20 (by decide) (by decide) book20 page20
 have p21:K21.live q := eq21 ▸ one 21 (by decide) (by decide) book21 page21
 have p22:K22.live q := eq22 ▸ one 22 (by decide) (by decide) book22 page22
 have p26:K26.live q := eq26 ▸ one 26 (by decide) (by decide) book26 page26
 have p28:K28.live q := eq28 ▸ one 28 (by decide) (by decide) book28 page28
 have p32:K32.live q := eq32 ▸ one 32 (by decide) (by decide) book32 page32
 exact ⟨startEq ▸ truth q pin ord fit _ hs,collect (fun b:Book=>b.live q) K10 K12 K14 K15 K16 K18 K20 K21 K22 K26 K28 K32 p10 p12 p14 p15 p16 p18 p20 p21 p22 p26 p28 p32⟩
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
def printed : Array Frame := #[⟨1,[1,182]⟩,⟨5,[2,105,178,180]⟩,⟨10,[3,31,54,77]⟩,⟨6,[4,10,11]⟩,⟨0,[5]⟩,⟨4,[6,8]⟩,⟨2,[7]⟩,⟨3,[]⟩,⟨2,[9]⟩,⟨3,[]⟩,⟨7,[]⟩,⟨11,[12,27]⟩,⟨4,[13,25]⟩,⟨2,[14]⟩,⟨7,[15,20]⟩,⟨0,[16,18,19]⟩,⟨3,[17]⟩,⟨8,[]⟩,⟨3,[]⟩,⟨3,[]⟩,⟨0,[21,23,24]⟩,⟨3,[22]⟩,⟨8,[]⟩,⟨3,[]⟩,⟨3,[]⟩,⟨0,[26]⟩,⟨2,[]⟩,⟨0,[28]⟩,⟨4,[29]⟩,⟨2,[30]⟩,⟨3,[]⟩,⟨6,[32,41,42]⟩,⟨0,[33,40]⟩,⟨2,[34,35,39]⟩,⟨7,[]⟩,⟨3,[36]⟩,⟨4,[37]⟩,⟨8,[38]⟩,⟨9,[]⟩,⟨4,[]⟩,⟨2,[]⟩,⟨7,[]⟩,⟨2,[43,44,51]⟩,⟨7,[]⟩,⟨0,[45,49]⟩,⟨3,[46]⟩,⟨4,[47]⟩,⟨8,[48]⟩,⟨9,[]⟩,⟨4,[50]⟩,⟨3,[]⟩,⟨0,[52,53]⟩,⟨4,[]⟩,⟨4,[]⟩,⟨6,[55,64,65]⟩,⟨0,[56,63]⟩,⟨2,[57,58,62]⟩,⟨7,[]⟩,⟨3,[59]⟩,⟨4,[60]⟩,⟨8,[61]⟩,⟨9,[]⟩,⟨4,[]⟩,⟨2,[]⟩,⟨7,[]⟩,⟨2,[66,67,74]⟩,⟨7,[]⟩,⟨0,[68,72]⟩,⟨3,[69]⟩,⟨4,[70]⟩,⟨8,[71]⟩,⟨9,[]⟩,⟨4,[73]⟩,⟨3,[]⟩,⟨0,[75,76]⟩,⟨4,[]⟩,⟨4,[]⟩,⟨6,[78,84,85]⟩,⟨0,[79]⟩,⟨4,[80,82]⟩,⟨2,[81]⟩,⟨3,[]⟩,⟨2,[83]⟩,⟨3,[]⟩,⟨7,[]⟩,⟨11,[86,101]⟩,⟨4,[87,99]⟩,⟨2,[88]⟩,⟨7,[89,94]⟩,⟨0,[90,92,93]⟩,⟨3,[91]⟩,⟨8,[]⟩,⟨3,[]⟩,⟨3,[]⟩,⟨0,[95,97,98]⟩,⟨3,[96]⟩,⟨8,[]⟩,⟨3,[]⟩,⟨3,[]⟩,⟨0,[100]⟩,⟨2,[]⟩,⟨0,[102]⟩,⟨4,[103]⟩,⟨2,[104]⟩,⟨3,[]⟩,⟨10,[106,122,142,162]⟩,⟨6,[107,115,116]⟩,⟨4,[108]⟩,⟨2,[109]⟩,⟨11,[110]⟩,⟨0,[111,114]⟩,⟨3,[112]⟩,⟨8,[113]⟩,⟨9,[]⟩,⟨3,[]⟩,⟨7,[]⟩,⟨11,[117]⟩,⟨4,[118,121]⟩,⟨2,[119]⟩,⟨0,[120]⟩,⟨3,[]⟩,⟨0,[]⟩,⟨6,[123,131,132]⟩,⟨0,[124]⟩,⟨4,[125]⟩,⟨11,[126]⟩,⟨2,[127,128]⟩,⟨7,[]⟩,⟨3,[129]⟩,⟨8,[130]⟩,⟨9,[]⟩,⟨7,[]⟩,⟨11,[133,140]⟩,⟨0,[134]⟩,⟨4,[135]⟩,⟨2,[136,137]⟩,⟨7,[]⟩,⟨3,[138]⟩,⟨8,[139]⟩,⟨9,[]⟩,⟨4,[141]⟩,⟨0,[]⟩,⟨6,[143,151,152]⟩,⟨0,[144]⟩,⟨4,[145]⟩,⟨11,[146]⟩,⟨2,[147,148]⟩,⟨7,[]⟩,⟨3,[149]⟩,⟨8,[150]⟩,⟨9,[]⟩,⟨7,[]⟩,⟨11,[153,160]⟩,⟨0,[154]⟩,⟨4,[155]⟩,⟨2,[156,157]⟩,⟨7,[]⟩,⟨3,[158]⟩,⟨8,[159]⟩,⟨9,[]⟩,⟨4,[161]⟩,⟨0,[]⟩,⟨6,[163,171,172]⟩,⟨4,[164]⟩,⟨2,[165]⟩,⟨11,[166]⟩,⟨0,[167,170]⟩,⟨3,[168]⟩,⟨8,[169]⟩,⟨9,[]⟩,⟨3,[]⟩,⟨7,[]⟩,⟨11,[173]⟩,⟨4,[174,177]⟩,⟨2,[175]⟩,⟨0,[176]⟩,⟨3,[]⟩,⟨0,[]⟩,⟨0,[179]⟩,⟨6,[]⟩,⟨0,[181]⟩,⟨6,[]⟩,⟨5,[183,244,365,367,369]⟩,⟨10,[184,196,214,232]⟩,⟨6,[185,190,191]⟩,⟨0,[186]⟩,⟨11,[187]⟩,⟨4,[188]⟩,⟨2,[189]⟩,⟨3,[]⟩,⟨7,[]⟩,⟨11,[192]⟩,⟨0,[193]⟩,⟨4,[194]⟩,⟨2,[195]⟩,⟨3,[]⟩,⟨6,[197,205,206]⟩,⟨11,[198]⟩,⟨0,[199,204]⟩,⟨4,[200,203]⟩,⟨2,[201,202]⟩,⟨7,[]⟩,⟨3,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨7,[]⟩,⟨11,[207]⟩,⟨0,[208,213]⟩,⟨4,[209,212]⟩,⟨2,[210,211]⟩,⟨7,[]⟩,⟨3,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨6,[215,223,224]⟩,⟨11,[216]⟩,⟨0,[217,222]⟩,⟨4,[218,221]⟩,⟨2,[219,220]⟩,⟨7,[]⟩,⟨3,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨7,[]⟩,⟨11,[225]⟩,⟨0,[226,231]⟩,⟨4,[227,230]⟩,⟨2,[228,229]⟩,⟨7,[]⟩,⟨3,[]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨6,[233,238,239]⟩,⟨0,[234]⟩,⟨11,[235]⟩,⟨4,[236]⟩,⟨2,[237]⟩,⟨3,[]⟩,⟨7,[]⟩,⟨11,[240]⟩,⟨0,[241]⟩,⟨4,[242]⟩,⟨2,[243]⟩,⟨3,[]⟩,⟨10,[245,276,305,334]⟩,⟨6,[246,259,260]⟩,⟨11,[247,250]⟩,⟨0,[248]⟩,⟨4,[249]⟩,⟨2,[]⟩,⟨4,[251,257]⟩,⟨2,[252]⟩,⟨0,[253,256]⟩,⟨3,[254]⟩,⟨8,[255]⟩,⟨9,[]⟩,⟨3,[]⟩,⟨0,[258]⟩,⟨2,[]⟩,⟨7,[]⟩,⟨11,[261,269]⟩,⟨4,[262,267]⟩,⟨2,[263]⟩,⟨0,[264,266]⟩,⟨3,[265]⟩,⟨8,[]⟩,⟨3,[]⟩,⟨0,[268]⟩,⟨2,[]⟩,⟨0,[270,272,273]⟩,⟨4,[271]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨4,[274]⟩,⟨2,[275]⟩,⟨3,[]⟩,⟨6,[277,289,290]⟩,⟨0,[278]⟩,⟨11,[279,284]⟩,⟨4,[280,283]⟩,⟨2,[281,282]⟩,⟨7,[]⟩,⟨3,[]⟩,⟨2,[]⟩,⟨4,[285,288]⟩,⟨2,[286,287]⟩,⟨7,[]⟩,⟨3,[]⟩,⟨2,[]⟩,⟨7,[]⟩,⟨11,[291,299]⟩,⟨4,[292,297]⟩,⟨2,[293,294]⟩,⟨7,[]⟩,⟨0,[295,296]⟩,⟨3,[]⟩,⟨3,[]⟩,⟨0,[298]⟩,⟨2,[]⟩,⟨0,[300]⟩,⟨4,[301,304]⟩,⟨2,[302,303]⟩,⟨7,[]⟩,⟨3,[]⟩,⟨2,[]⟩,⟨6,[306,318,319]⟩,⟨0,[307]⟩,⟨11,[308,313]⟩,⟨4,[309,312]⟩,⟨2,[310,311]⟩,⟨7,[]⟩,⟨3,[]⟩,⟨2,[]⟩,⟨4,[314,317]⟩,⟨2,[315,316]⟩,⟨7,[]⟩,⟨3,[]⟩,⟨2,[]⟩,⟨7,[]⟩,⟨11,[320,328]⟩,⟨4,[321,326]⟩,⟨2,[322,323]⟩,⟨7,[]⟩,⟨0,[324,325]⟩,⟨3,[]⟩,⟨3,[]⟩,⟨0,[327]⟩,⟨2,[]⟩,⟨0,[329]⟩,⟨4,[330,333]⟩,⟨2,[331,332]⟩,⟨7,[]⟩,⟨3,[]⟩,⟨2,[]⟩,⟨6,[335,348,349]⟩,⟨11,[336,339]⟩,⟨0,[337]⟩,⟨4,[338]⟩,⟨2,[]⟩,⟨4,[340,346]⟩,⟨2,[341]⟩,⟨0,[342,345]⟩,⟨3,[343]⟩,⟨8,[344]⟩,⟨9,[]⟩,⟨3,[]⟩,⟨0,[347]⟩,⟨2,[]⟩,⟨7,[]⟩,⟨11,[350,358]⟩,⟨4,[351,356]⟩,⟨2,[352]⟩,⟨0,[353,355]⟩,⟨3,[354]⟩,⟨8,[]⟩,⟨3,[]⟩,⟨0,[357]⟩,⟨2,[]⟩,⟨0,[359,361,362]⟩,⟨4,[360]⟩,⟨2,[]⟩,⟨2,[]⟩,⟨4,[363]⟩,⟨2,[364]⟩,⟨3,[]⟩,⟨0,[366]⟩,⟨4,[]⟩,⟨0,[368]⟩,⟨6,[]⟩,⟨0,[370]⟩,⟨6,[]⟩]
def library : Array Book := #[K10,K12,K14,K15,K16,K18,K20,K21,K22,K26,K28,K32]
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
def point0 : Parcel := starting
def point1 : Parcel := takeRow point0 K12 0
def point2 : Parcel := takeRow point1 K18 0
def point3 : Parcel := takeRow point2 K28 0
def point31 : Parcel := takeRow point2 K28 1
def point54 : Parcel := takeRow point2 K28 4
def point77 : Parcel := takeRow point2 K28 5
def point105 : Parcel := takeRow point1 K18 1
def point106 : Parcel := takeRow point105 K28 0
def point122 : Parcel := takeRow point105 K28 1
def point142 : Parcel := takeRow point105 K28 4
def point162 : Parcel := takeRow point105 K28 5
def point178 : Parcel := takeRow point1 K18 3
def point180 : Parcel := takeRow point1 K18 4
def point182 : Parcel := takeRow point0 K12 1
def point183 : Parcel := takeRow point182 K18 0
def point184 : Parcel := takeRow point183 K28 0
def point196 : Parcel := takeRow point183 K28 1
def point214 : Parcel := takeRow point183 K28 4
def point232 : Parcel := takeRow point183 K28 5
def point244 : Parcel := takeRow point182 K18 1
def point245 : Parcel := takeRow point244 K28 0
def point276 : Parcel := takeRow point244 K28 1
def point305 : Parcel := takeRow point244 K28 4
def point334 : Parcel := takeRow point244 K28 5
def point365 : Parcel := takeRow point182 K18 2
def point367 : Parcel := takeRow point182 K18 3
def point369 : Parcel := takeRow point182 K18 4
theorem gate0 : indices point0 K12 = [0,1] := by decide +kernel
theorem gate1 : indices point1 K18 = [0,1,3,4] := by decide +kernel
theorem gate2 : indices point2 K28 = [0,1,4,5] := by decide +kernel
theorem gate105 : indices point105 K28 = [0,1,4,5] := by decide +kernel
theorem gate182 : indices point182 K18 = [0,1,2,3,4] := by decide +kernel
theorem gate183 : indices point183 K28 = [0,1,4,5] := by decide +kernel
theorem gate244 : indices point244 K28 = [0,1,4,5] := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
theorem rapid245 : Fast.verify 11 printed library point245 245 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
theorem rapid3 : Fast.verify 11 printed library point3 3 = true := by decide +kernel
theorem rapid31 : Fast.verify 11 printed library point31 31 = true := by decide +kernel
theorem rapid54 : Fast.verify 11 printed library point54 54 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
theorem rapid77 : Fast.verify 11 printed library point77 77 = true := by decide +kernel
theorem rapid106 : Fast.verify 11 printed library point106 106 = true := by decide +kernel
theorem rapid122 : Fast.verify 11 printed library point122 122 = true := by decide +kernel
theorem rapid142 : Fast.verify 11 printed library point142 142 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
theorem rapid162 : Fast.verify 11 printed library point162 162 = true := by decide +kernel
theorem rapid178 : Fast.verify 12 printed library point178 178 = true := by decide +kernel
theorem rapid180 : Fast.verify 12 printed library point180 180 = true := by decide +kernel
theorem rapid184 : Fast.verify 11 printed library point184 184 = true := by decide +kernel
theorem rapid196 : Fast.verify 11 printed library point196 196 = true := by decide +kernel
theorem rapid214 : Fast.verify 11 printed library point214 214 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
theorem rapid232 : Fast.verify 11 printed library point232 232 = true := by decide +kernel
theorem rapid276 : Fast.verify 11 printed library point276 276 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
theorem rapid305 : Fast.verify 11 printed library point305 305 = true := by decide +kernel
theorem rapid334 : Fast.verify 11 printed library point334 334 = true := by decide +kernel
theorem rapid365 : Fast.verify 12 printed library point365 365 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
theorem rapid367 : Fast.verify 12 printed library point367 367 = true := by decide +kernel
theorem rapid369 : Fast.verify 12 printed library point369 369 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
open Del8 (Cell Board)
open SparseLedger
structure Context (q:Board) : Prop where
 ord : ∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2
 nn : ∀k,0≤funds q k
 cap : (∑k:Key,funds q k)≤13787
 books : ∀b∈library,b.live q
theorem impossible369 (q:Board)(ctx:Context q)(h:point369.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 12 point369 h 369
 exact Bool.false_ne_true (no.symm.trans rapid369)
theorem impossible367 (q:Board)(ctx:Context q)(h:point367.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 12 point367 h 367
 exact Bool.false_ne_true (no.symm.trans rapid367)
theorem impossible365 (q:Board)(ctx:Context q)(h:point365.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 12 point365 h 365
 exact Bool.false_ne_true (no.symm.trans rapid365)
theorem impossible334 (q:Board)(ctx:Context q)(h:point334.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point334 h 334
 exact Bool.false_ne_true (no.symm.trans rapid334)
theorem impossible305 (q:Board)(ctx:Context q)(h:point305.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point305 h 305
 exact Bool.false_ne_true (no.symm.trans rapid305)
theorem impossible276 (q:Board)(ctx:Context q)(h:point276.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point276 h 276
 exact Bool.false_ne_true (no.symm.trans rapid276)
theorem impossible245 (q:Board)(ctx:Context q)(h:point245.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point245 h 245
 exact Bool.false_ne_true (no.symm.trans rapid245)
theorem impossible244 (q:Board)(ctx:Context q)(h:point244.actual q) : False := by
 have hb:(library[10]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point244 K28 h hb
 rw [gate244] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl|rfl|rfl
 · exact impossible245 q ctx hp
 · exact impossible276 q ctx hp
 · exact impossible305 q ctx hp
 · exact impossible334 q ctx hp
theorem impossible232 (q:Board)(ctx:Context q)(h:point232.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point232 h 232
 exact Bool.false_ne_true (no.symm.trans rapid232)
theorem impossible214 (q:Board)(ctx:Context q)(h:point214.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point214 h 214
 exact Bool.false_ne_true (no.symm.trans rapid214)
theorem impossible196 (q:Board)(ctx:Context q)(h:point196.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point196 h 196
 exact Bool.false_ne_true (no.symm.trans rapid196)
theorem impossible184 (q:Board)(ctx:Context q)(h:point184.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point184 h 184
 exact Bool.false_ne_true (no.symm.trans rapid184)
theorem impossible183 (q:Board)(ctx:Context q)(h:point183.actual q) : False := by
 have hb:(library[10]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point183 K28 h hb
 rw [gate183] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl|rfl|rfl
 · exact impossible184 q ctx hp
 · exact impossible196 q ctx hp
 · exact impossible214 q ctx hp
 · exact impossible232 q ctx hp
theorem impossible182 (q:Board)(ctx:Context q)(h:point182.actual q) : False := by
 have hb:(library[5]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point182 K18 h hb
 rw [gate182] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl|rfl|rfl|rfl
 · exact impossible183 q ctx hp
 · exact impossible244 q ctx hp
 · exact impossible365 q ctx hp
 · exact impossible367 q ctx hp
 · exact impossible369 q ctx hp
theorem impossible180 (q:Board)(ctx:Context q)(h:point180.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 12 point180 h 180
 exact Bool.false_ne_true (no.symm.trans rapid180)
theorem impossible178 (q:Board)(ctx:Context q)(h:point178.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 12 point178 h 178
 exact Bool.false_ne_true (no.symm.trans rapid178)
theorem impossible162 (q:Board)(ctx:Context q)(h:point162.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point162 h 162
 exact Bool.false_ne_true (no.symm.trans rapid162)
theorem impossible142 (q:Board)(ctx:Context q)(h:point142.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point142 h 142
 exact Bool.false_ne_true (no.symm.trans rapid142)
theorem impossible122 (q:Board)(ctx:Context q)(h:point122.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point122 h 122
 exact Bool.false_ne_true (no.symm.trans rapid122)
theorem impossible106 (q:Board)(ctx:Context q)(h:point106.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point106 h 106
 exact Bool.false_ne_true (no.symm.trans rapid106)
theorem impossible105 (q:Board)(ctx:Context q)(h:point105.actual q) : False := by
 have hb:(library[10]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point105 K28 h hb
 rw [gate105] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl|rfl|rfl
 · exact impossible106 q ctx hp
 · exact impossible122 q ctx hp
 · exact impossible142 q ctx hp
 · exact impossible162 q ctx hp
theorem impossible77 (q:Board)(ctx:Context q)(h:point77.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point77 h 77
 exact Bool.false_ne_true (no.symm.trans rapid77)
theorem impossible54 (q:Board)(ctx:Context q)(h:point54.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point54 h 54
 exact Bool.false_ne_true (no.symm.trans rapid54)
theorem impossible31 (q:Board)(ctx:Context q)(h:point31.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point31 h 31
 exact Bool.false_ne_true (no.symm.trans rapid31)
theorem impossible3 (q:Board)(ctx:Context q)(h:point3.actual q) : False := by
 have no:=Fast.invariant q ctx.ord ctx.nn ctx.cap printed library ctx.books 11 point3 h 3
 exact Bool.false_ne_true (no.symm.trans rapid3)
theorem impossible2 (q:Board)(ctx:Context q)(h:point2.actual q) : False := by
 have hb:(library[10]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point2 K28 h hb
 rw [gate2] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl|rfl|rfl
 · exact impossible3 q ctx hp
 · exact impossible31 q ctx hp
 · exact impossible54 q ctx hp
 · exact impossible77 q ctx hp
theorem impossible1 (q:Board)(ctx:Context q)(h:point1.actual q) : False := by
 have hb:(library[5]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point1 K18 h hb
 rw [gate1] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl|rfl|rfl
 · exact impossible2 q ctx hp
 · exact impossible105 q ctx hp
 · exact impossible178 q ctx hp
 · exact impossible180 q ctx hp
theorem impossible0 (q:Board)(ctx:Context q)(h:point0.actual q) : False := by
 have hb:(library[1]).live q := ctx.books _ (Array.getElem_mem (by decide))
 obtain ⟨j,hj,hp⟩:=genuineIndex q ctx.ord ctx.nn ctx.cap point0 K12 h hb
 rw [gate0] at hj
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl
 · exact impossible1 q ctx hp
 · exact impossible182 q ctx hp
theorem originalSeat55Impossible (q:Board)(pin:realPins q)(ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)(high:137618≤OriginalGridArithmetic.original q)(sel:q 35=55):False := by
 obtain ⟨a,b⟩:=offers q pin ord fit high sel
 obtain ⟨nn,cap⟩:=ledger q pin ord fit high
 exact impossible0 q ⟨ord,nn,cap,b⟩ a
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch55
end
section
open Finset
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
open SparseLedger
abbrev Slip := List Cell × ℤ
def row (d:ℕ)(ss:List Cell):Slip := (ss, printedCost d ss-floor d)
def query (d:ℕ)(U:List Slip)(ss:List Cell):Bool :=
 if (row d ss).2 > 13787 then true else decide (row d ss ∈ U)
def authentic (q:Board)(d:ℕ)(U:List Slip):Prop :=
 ((owners d).map q, PacketSix.invoiceExcess q d) ∈ U
def seats : Array (List Cell) := #[[19,20,26,27],[19,20,26,29,34,37,43,44],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,25,30,33,38,51,52],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,50,53,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[10,13,17,22,41,46,50,53],[3,4,9,14,24,31,32,39,49,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[23,47,58,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,14,24,31,32,39,49,54,59,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[24,32,40,49,58,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,5,16,23,40,47,58,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[23,47,58,61],[3,4,24,31,32,39,59,60],[3,4,9,24,31,32,39,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[56],[10,13,17,22,41,46,50,53],[3,4,9,14,24,31,32,39,59,60],[5,9,14,23,40,47,49,54,58,61],[1,6,8,15,48,55,57],[11,12,18,21,25,30,33,38,42,45,51,52],[63],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[1,2,5,6,8,15,16,23],[10,13,17,22,41,46,50,53],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,9,14,24,31,32,39,49,54,59,60],[62],[20,26,27,28],[10,13,17,22,41,46,50,53],[10,13,17,22,41,46,50,53],[15,55,57],[26,27,28,29,34],[1,6,8,15,48,55,57],[27,28,29,34,35],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[1,2,5,6,8,15,16,23,40,47,48,55,57,58,61],[11,12,25,30,33,38,51,52],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,5,16,23,40,47,58,61],[10,13,17,22,41,46,50,53],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,58,59,60,61],[29,34,35,36,37],[1,6,8,48,55],[3,4,9,14,24,31,32,39,49,54,59,60],[1,6,8,15,48,55,57],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[35,36,37,43],[0],[36,37,43,44],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[1,6,8,15,48,55,57],[40,47,48,55,57,58,61]]
def menus (i:Cell):List Cell := seats[i.val]!
theorem coverage : ∀i s:Cell,allowed Hall684.smallest i s → pairOK 35 62 i s → s∈menus i := by decide +kernel
theorem actualMenu (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(sel:q 35=62) : ∀i,q i∈menus i := by
 intro i
 have b:=actualPair q pin ord fit high 35 i
 rw [sel] at b
 exact coverage i _ (Hall684.next q pin ord fit high i) b
theorem realBook (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(sel:q 35=62)
 (d:ℕ)(ds:d∈DS)(sh:d∈short)(U:List Slip)
 (tab:RealChairScreen.physicalBookTest menus d (query d U)=true) : authentic q d U := by
 have b:=RealChairScreen.physicalBookSound menus d (query d U) q (actualMenu q pin ord fit high sel) ord tab
 have e:=PacketSix.envelope q pin ord fit high {d} (by simpa using ds)
 simp only [Finset.sum_singleton] at e
 have c: (row d ((owners d).map q)).2=PacketSix.invoiceExcess q d := by
   unfold row PacketSix.invoiceExcess
   simp only [printedCorrect d sh q pin]
 have l : ¬ (row d ((owners d).map q)).2>13787 := by omega
 simp only [query,if_neg l,decide_eq_true_eq] at b
 change ((owners d).map q,_)∈U
 simpa only [row, printedCorrect d sh q pin, PacketSix.invoiceExcess] using b
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
def book10 : List Slip := [([3,61,57,5],0),([24,47,15,40],0),([32,23,55,16],0),([9,61,15,40],3205),([59,58,15,2],3205),([3,58,55,2],4096),([4,61,57,5],4096),([9,23,55,40],4096),([9,58,55,5],4096),([9,61,55,2],4096),([14,58,15,40],4096),([24,23,55,16],4096),([31,23,57,16],4096),([32,47,15,40],4096),([49,23,15,40],4096),([49,58,15,5],4096),([49,61,15,2],4096),([9,47,55,16],4987),([9,47,57,5],4987),([14,23,57,40],4987),([14,58,57,5],4987),([14,61,57,2],4987),([49,23,57,5],4987),([49,47,15,16],4987),([14,47,57,16],5878),([3,61,15,40],7301),([4,58,15,40],7301),([60,58,15,2],7301),([3,61,55,16],8192),([4,58,55,2],8192),([4,58,55,16],8192),([32,23,57,5],8192),([39,23,57,16],8192),([24,47,57,5],9083)]
theorem page10 : RealChairScreen.physicalBookTest menus 10 (query 10 book10)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
def book14 : List Slip := [([39,8,15,57],0),([39,8,57,15],0),([39,15,8,57],0),([39,15,57,8],0),([39,57,8,15],0),([39,57,15,8],0),([60,1,15,57],0),([60,1,57,15],0),([60,15,1,57],0),([60,15,57,1],0),([60,57,1,15],0),([60,57,15,1],0),([54,1,15,57],1924),([54,1,57,15],1924),([54,8,15,57],1924),([54,8,57,15],1924),([54,15,1,57],1924),([54,15,8,57],1924),([54,15,57,1],1924),([54,15,57,8],1924),([54,57,1,15],1924),([54,57,8,15],1924),([54,57,15,1],1924),([54,57,15,8],1924),([9,6,55,57],2580),([9,6,57,55],2580),([9,15,48,55],2580),([9,15,55,48],2580),([9,48,15,55],2580),([9,48,55,15],2580),([9,55,6,57],2580),([9,55,15,48],2580),([9,55,48,15],2580),([9,55,57,6],2580),([9,57,6,55],2580),([9,57,55,6],2580),([14,1,55,57],2580),([14,1,57,55],2580),([14,8,55,57],2580),([14,8,57,55],2580),([14,15,48,57],2580),([14,15,57,48],2580),([14,48,15,57],2580),([14,48,57,15],2580),([14,55,1,57],2580),([14,55,8,57],2580),([14,55,57,1],2580),([14,55,57,8],2580),([14,57,1,55],2580),([14,57,8,55],2580),([14,57,15,48],2580),([14,57,48,15],2580),([14,57,55,1],2580),([14,57,55,8],2580),([54,1,6,57],2580),([54,1,8,55],2580),([54,1,15,48],2580),([54,1,48,15],2580),([54,1,55,8],2580),([54,1,57,6],2580),([54,6,1,57],2580),([54,6,8,57],2580),([54,6,57,1],2580),([54,6,57,8],2580),([54,8,1,55],2580),([54,8,6,57],2580),([54,8,15,48],2580),([54,8,48,15],2580),([54,8,55,1],2580),([54,8,57,6],2580),([54,15,1,48],2580),([54,15,8,48],2580),([54,15,48,1],2580),([54,15,48,8],2580),([54,48,1,15],2580),([54,48,8,15],2580),([54,48,15,1],2580),([54,48,15,8],2580),([54,55,1,8],2580),([54,55,8,1],2580),([54,57,1,6],2580),([54,57,6,1],2580),([54,57,6,8],2580),([54,57,8,6],2580),([9,6,48,55],3236),([9,6,55,48],3236),([9,48,6,55],3236),([9,48,55,6],3236),([9,55,6,48],3236),([9,55,48,6],3236),([14,1,48,55],3236),([14,1,55,48],3236),([14,6,48,57],3236),([14,6,57,48],3236),([14,8,48,55],3236),([14,8,55,48],3236),([14,48,1,55],3236),([14,48,6,57],3236),([14,48,8,55],3236),([14,48,55,1],3236),([14,48,55,8],3236),([14,48,57,6],3236),([14,55,1,48],3236),([14,55,8,48],3236),([14,55,48,1],3236),([14,55,48,8],3236),([14,57,6,48],3236),([14,57,48,6],3236),([4,1,55,57],4134),([4,1,57,55],4134),([4,55,1,57],4134),([4,55,57,1],4134),([4,57,1,55],4134),([4,57,55,1],4134),([31,1,48,55],4790),([31,1,55,48],4790),([31,48,1,55],4790),([31,48,55,1],4790),([31,55,1,48],4790),([31,55,48,1],4790),([49,6,15,57],5464),([49,6,57,15],5464),([49,8,15,55],5464),([49,8,55,15],5464),([49,15,6,57],5464),([49,15,8,55],5464),([49,15,55,8],5464),([49,15,57,6],5464),([49,55,8,15],5464),([49,55,15,8],5464),([49,57,6,15],5464),([49,57,15,6],5464),([49,6,8,55],6120),([49,6,15,48],6120),([49,6,48,15],6120),([49,6,55,8],6120),([49,8,6,55],6120),([49,8,55,6],6120),([49,15,6,48],6120),([49,15,48,6],6120),([49,48,6,15],6120),([49,48,15,6],6120),([49,55,6,8],6120),([49,55,8,6],6120),([24,6,48,55],9380),([24,6,55,48],9380),([24,48,6,55],9380),([24,48,55,6],9380),([24,55,6,48],9380),([24,55,48,6],9380),([39,6,8,57],12944),([39,6,57,8],12944),([39,8,6,57],12944),([39,8,15,48],12944),([39,8,48,15],12944),([39,8,57,6],12944),([39,15,8,48],12944),([39,15,48,8],12944),([39,48,8,15],12944),([39,48,15,8],12944),([39,57,6,8],12944),([39,57,8,6],12944),([60,1,6,57],12944),([60,1,8,55],12944),([60,1,15,48],12944),([60,1,48,15],12944),([60,1,55,8],12944),([60,1,57,6],12944),([60,6,1,57],12944),([60,6,57,1],12944),([60,8,1,55],12944),([60,8,55,1],12944),([60,15,1,48],12944),([60,15,48,1],12944),([60,48,1,15],12944),([60,48,15,1],12944),([60,55,1,8],12944),([60,55,8,1],12944),([60,57,1,6],12944),([60,57,6,1],12944)]
theorem page14 : RealChairScreen.physicalBookTest menus 14 (query 14 book14)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
def book15 : List Slip := [([9,55],0),([14,48],0),([49,6],0),([54,1],0),([61,1],0),([2,61],979),([3,61],979),([58,6],1351),([16,47],1462),([24,47],1462),([32,23],1462),([23,48],2100),([47,8],2238),([54,8],2238),([4,58],2463),([5,58],2463),([60,2],3182),([23,40],3310),([31,40],3310),([39,16],3310),([49,15],3578),([40,23],3838),([61,2],4056),([59,5],4242),([14,57],4352),([58,5],4457),([40,15],4538),([16,55],5640),([47,16],5686),([5,57],5833),([9,47],12206),([9,61],12434)]
theorem page15 : RealChairScreen.physicalBookTest menus 15 (query 15 book15)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
def book16 : List Slip := [([49,2,61],0),([49,5,58],0),([49,16,47],0),([49,23,40],0),([58,1,61],0),([58,6,48],0),([59,2,58],0),([58,5,48],667),([58,5,57],960),([40,16,55],1125),([58,6,40],1861),([58,5,40],2528),([40,23,48],4245),([40,15,57],4538),([40,23,57],4538),([40,6,58],5439),([40,2,61],6106),([40,5,58],6106),([40,16,47],6106),([58,2,61],6106),([58,15,40],6106),([58,16,47],6106),([58,23,40],6106),([60,2,58],8192),([40,15,58],9684),([40,23,58],9684),([58,8,47],9684),([49,1,61],10278),([49,6,57],10571),([49,5,57],11238),([49,16,55],11403),([59,5,48],12081)]
theorem page16 : RealChairScreen.physicalBookTest menus 16 (query 16 book16)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
def book18 : List Slip := [([16,62,6],0),([40,62,6],0),([5,62,48],11148),([23,62,8],13158),([5,62,8],13386)]
theorem page18 : RealChairScreen.physicalBookTest menus 18 (query 18 book18)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
def book20 : List Slip := [([47,57],0),([58,15],0),([61,15],0),([23,57],891),([58,55],891),([61,55],891)]
theorem page20 : RealChairScreen.physicalBookTest menus 20 (query 20 book20)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
def book21 : List Slip := [([31,57,1],0),([39,57,1],0),([59,15,8],0),([60,15,8],0),([3,55,48],342),([4,55,48],342),([31,1,57],1772),([39,1,57],1772),([3,48,55],3050),([4,48,55],3050),([59,8,15],3136),([60,8,15],3136)]
theorem page21 : RealChairScreen.physicalBookTest menus 21 (query 21 book21)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
def book27 : List Slip := [([9,55],0),([14,48],0),([47,8],0),([49,6],0),([54,1],0),([54,8],0),([58,6],964),([23,48],998),([61,1],4210)]
theorem page27 : RealChairScreen.physicalBookTest menus 27 (query 27 book27)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
def book28 : List Slip := [([6,57],0),([8,55],0),([15,48],0),([48,15],0),([55,8],0),([57,6],0)]
theorem page28 : RealChairScreen.physicalBookTest menus 28 (query 28 book28)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
def book32 : List Slip := [([2,61],0),([5,58],0),([15,48],0),([16,47],0),([23,40],0),([1,61],534),([23,48],651),([8,55],2091),([6,57],4888),([5,57],7213),([16,55],9117)]
theorem page32 : RealChairScreen.physicalBookTest menus 32 (query 32 book32)=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open SparseLedger
def ledgerRows : Array (List (Cell×List Charge)) := #[SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed1,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed2,SparsePhysicalSharedRows.observed3,SparsePhysicalSharedRows.observed4,SparsePhysicalSharedRows.observed5,SparsePhysicalSharedRows.observed6,SparsePhysicalSharedRows.observed47,SparsePhysicalSharedRows.observed8,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed9,SparsePhysicalSharedRows.observed10,SparsePhysicalSharedRows.observed11,SparsePhysicalSharedRows.observed12,SparsePhysicalSharedRows.observed13,SparsePhysicalSharedRows.observed14,SparsePhysicalSharedRows.observed15,SparsePhysicalSharedRows.observed16,SparsePhysicalSharedRows.observed48,SparsePhysicalSharedRows.observed18,SparsePhysicalSharedRows.observed19,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed20,SparsePhysicalSharedRows.observed49,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed22,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed23,SparsePhysicalSharedRows.observed24,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed25,SparsePhysicalSharedRows.observed26,SparsePhysicalSharedRows.observed50,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed27,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed28,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed29,SparsePhysicalSharedRows.observed51,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed31,SparsePhysicalSharedRows.observed32,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed33,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed34,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed35,SparsePhysicalSharedRows.observed36,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed0,SparsePhysicalSharedRows.observed52,SparsePhysicalSharedRows.observed53]
def stamps (i s:Cell):List Charge := ((ledgerRows[i.val]!).lookup s).getD []
def checkOne (i s:Cell)(a:Charge):Bool := match a.1 with
 | Sum.inl k=>decide (k=i ∧ a.2 ≤ PhysicalPayroll.fee 2 i s)
 | Sum.inr k=>decide (a.2 ≤ extra (k.val+1) i s)
def honest (j:Fin 8):Prop := ∀i:Cell,i.val/8=j.val → ∀s:Cell, (stamps i s).all (checkOne i s)=true
instance (j:Fin 8):Decidable (honest j) := by unfold honest;infer_instance
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open SparseLedger
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open SparseLedger
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open SparseLedger
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open SparseLedger
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open SparseLedger
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open SparseLedger
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open SparseLedger
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open SparseLedger
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open SparseLedger
theorem actuallyPrinted:∀i:Cell, (ledgerRows[i.val]!).all (fun e=>e.2.all (checkOne i e.1))=true:=by decide +kernel
theorem tariffs (i s:Cell) : (stamps i s).all (checkOne i s)=true :=
 SparsePhysicalSharedRows.printedLookupIsPaid (checkOne i) _ s (actuallyPrinted i)
theorem stampsPaid (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (i:Cell):SparseLedger.credit q (stamps i (q i)) := by
 intro a h
 have paid:=List.all_eq_true.mp (tariffs i (q i)) a h
 rcases a with ⟨k,v⟩
 cases k with
 | inl z=>
   obtain ⟨e,b⟩:=of_decide_eq_true paid
   subst z
   exact b
 | inr z=>
   have a:v ≤ extra (z.val+1) i (q i):=of_decide_eq_true paid
   have mem:z.val+1∈DS:=Finset.mem_Icc.mpr ⟨by omega,by omega⟩
   have b:=allBills q pin ord fit (z.val+1) mem i
   change v ≤ _ - _
   omega
def parcel (P:List RealChairScreen.Pair) : Parcel := ⟨P,P.flatMap fun p=>stamps p.1 p.2⟩
theorem truth (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (P:List RealChairScreen.Pair)(hp:RealChairScreen.physical P q):(parcel P).actual q := by
 refine ⟨hp,?_⟩
 intro e he
 obtain ⟨p,hp',he'⟩:=List.mem_flatMap.mp he
 rw [←hp p hp'] at he'
 exact stampsPaid q pin ord fit p.1 e he'
def donation (d:ℕ)(u:Slip):Bid := ⟨u.2, parcel ((owners d).zip u.1)⟩
def ticket (d:ℕ):Key := Sum.inr ⟨(d-1)%32, Nat.mod_lt _ (by decide)⟩
def printedBook (d:ℕ)(U:List Slip):Book := ⟨ticket d,U.map (donation d)⟩
theorem liveBook (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (d:ℕ)(hd:d∈DS)(U:List Slip)(a:authentic q d U):(printedBook d U).live q := by
 let u:Slip:=((owners d).map q,PacketSix.invoiceExcess q d)
 have h:=truth q pin ord fit _ (RealChairScreen.truePrintedTuple q (owners d))
 refine ⟨donation d u,List.mem_map.mpr ⟨u,a,rfl⟩,h.1,?_⟩
 intro c hc
 change c ∈ (ticket d,u.2)::(parcel ((owners d).zip u.1)).claims at hc
 rcases List.mem_cons.mp hc with eq|hc
 · subst c
   have bounds:=Finset.mem_Icc.mp hd
   have eq:(d-1)%32+1=d:=by omega
   change PacketSix.invoiceExcess q d ≤ PacketSix.invoiceExcess q ((d-1)%32+1)
   rw [eq]
 · exact h.2 c hc
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open SparseLedger
def K10 : Book := printedBook 10 book10
def K14 : Book := printedBook 14 book14
def K15 : Book := printedBook 15 book15
def K16 : Book := printedBook 16 book16
def K18 : Book := printedBook 18 book18
def K20 : Book := printedBook 20 book20
def K21 : Book := printedBook 21 book21
def K27 : Book := printedBook 27 book27
def K28 : Book := printedBook 28 book28
def K32 : Book := printedBook 32 book32
def starting : Parcel := ⟨[(35,62)],[(Sum.inr 11,798)]⟩
def other : List Book := [K10,K14,K15,K16,K20,K21,K27,K28,K32]
def chosen (i:ℕ) : Parcel := starting.join ((K18.options[i]!).cargo K18.key)
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open SparseLedger
theorem eq10 : printedBook 10 book10 = K10 := by rfl
theorem eq14 : printedBook 14 book14 = K14 := by rfl
theorem eq15 : printedBook 15 book15 = K15 := by rfl
theorem eq16 : printedBook 16 book16 = K16 := by rfl
theorem eq18 : printedBook 18 book18 = K18 := by rfl
theorem eq20 : printedBook 20 book20 = K20 := by rfl
theorem eq21 : printedBook 21 book21 = K21 := by rfl
theorem eq27 : printedBook 27 book27 = K27 := by rfl
theorem eq28 : printedBook 28 book28 = K28 := by rfl
theorem eq32 : printedBook 32 book32 = K32 := by rfl
theorem startEq : parcel [(35,62)] = starting := by rfl
theorem authenticOffers (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(sel:q 35=62) :
 starting.actual q ∧ K18.live q ∧ ∀b∈other,b.live q := by
 have hs:RealChairScreen.physical [(35,62)] q := by
   intro e he
   simp only [List.mem_singleton] at he
   subst e;exact sel
 let one: ∀d∈DS, d∈short → ∀U:List Slip,RealChairScreen.physicalBookTest menus d (query d U)=true → (printedBook d U).live q :=
   fun d hd sh U h=>liveBook q pin ord fit d hd U (realBook q pin ord fit high sel d hd sh U h)
 have p10:K10.live q := eq10 ▸ one 10 (by decide) (by decide) book10 page10
 have p14:K14.live q := eq14 ▸ one 14 (by decide) (by decide) book14 page14
 have p15:K15.live q := eq15 ▸ one 15 (by decide) (by decide) book15 page15
 have p16:K16.live q := eq16 ▸ one 16 (by decide) (by decide) book16 page16
 have p18:K18.live q := eq18 ▸ one 18 (by decide) (by decide) book18 page18
 have p20:K20.live q := eq20 ▸ one 20 (by decide) (by decide) book20 page20
 have p21:K21.live q := eq21 ▸ one 21 (by decide) (by decide) book21 page21
 have p27:K27.live q := eq27 ▸ one 27 (by decide) (by decide) book27 page27
 have p28:K28.live q := eq28 ▸ one 28 (by decide) (by decide) book28 page28
 have p32:K32.live q := eq32 ▸ one 32 (by decide) (by decide) book32 page32
 refine ⟨startEq ▸ truth q pin ord fit _ hs,p18,?_⟩
 intro b hb
 simp only [other,List.mem_cons,List.mem_nil_iff,or_false] at hb
 rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open SparseLedger
def printed : Array Frame := #[⟨4,[1,145,222]⟩,⟨7,[2,125]⟩,⟨8,[3,41,64,87]⟩,⟨1,[4,25,40]⟩,⟨6,[5,15]⟩,⟨5,[6,10]⟩,⟨3,[7,9]⟩,⟨0,[8]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[11,14]⟩,⟨3,[12,13]⟩,⟨9,[]⟩,⟨9,[]⟩,⟨2,[]⟩,⟨5,[16,20]⟩,⟨3,[17,19]⟩,⟨0,[18]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[21,24]⟩,⟨3,[22,23]⟩,⟨9,[]⟩,⟨9,[]⟩,⟨2,[]⟩,⟨6,[26,33]⟩,⟨5,[27,29]⟩,⟨0,[28]⟩,⟨3,[]⟩,⟨0,[30]⟩,⟨2,[31]⟩,⟨3,[32]⟩,⟨9,[]⟩,⟨5,[34,36]⟩,⟨0,[35]⟩,⟨3,[]⟩,⟨0,[37]⟩,⟨2,[38]⟩,⟨3,[39]⟩,⟨9,[]⟩,⟨6,[]⟩,⟨1,[42,43,56,63]⟩,⟨6,[]⟩,⟨6,[44,50]⟩,⟨5,[45,47]⟩,⟨3,[46]⟩,⟨0,[]⟩,⟨0,[48]⟩,⟨3,[49]⟩,⟨9,[]⟩,⟨5,[51,53]⟩,⟨3,[52]⟩,⟨0,[]⟩,⟨0,[54]⟩,⟨3,[55]⟩,⟨9,[]⟩,⟨6,[57,60]⟩,⟨3,[58,59]⟩,⟨9,[]⟩,⟨0,[]⟩,⟨3,[61,62]⟩,⟨9,[]⟩,⟨0,[]⟩,⟨6,[]⟩,⟨1,[65,66,79,86]⟩,⟨6,[]⟩,⟨6,[67,73]⟩,⟨5,[68,70]⟩,⟨3,[69]⟩,⟨0,[]⟩,⟨0,[71]⟩,⟨3,[72]⟩,⟨9,[]⟩,⟨5,[74,76]⟩,⟨3,[75]⟩,⟨0,[]⟩,⟨0,[77]⟩,⟨3,[78]⟩,⟨9,[]⟩,⟨6,[80,83]⟩,⟨3,[81,82]⟩,⟨9,[]⟩,⟨0,[]⟩,⟨3,[84,85]⟩,⟨9,[]⟩,⟨0,[]⟩,⟨6,[]⟩,⟨1,[88,109,124]⟩,⟨6,[89,99]⟩,⟨5,[90,94]⟩,⟨3,[91,93]⟩,⟨0,[92]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[95,98]⟩,⟨3,[96,97]⟩,⟨9,[]⟩,⟨9,[]⟩,⟨2,[]⟩,⟨5,[100,104]⟩,⟨3,[101,103]⟩,⟨0,[102]⟩,⟨2,[]⟩,⟨0,[]⟩,⟨0,[105,108]⟩,⟨3,[106,107]⟩,⟨9,[]⟩,⟨9,[]⟩,⟨2,[]⟩,⟨6,[110,117]⟩,⟨5,[111,113]⟩,⟨0,[112]⟩,⟨3,[]⟩,⟨0,[114]⟩,⟨2,[115]⟩,⟨3,[116]⟩,⟨9,[]⟩,⟨5,[118,120]⟩,⟨0,[119]⟩,⟨3,[]⟩,⟨0,[121]⟩,⟨2,[122]⟩,⟨3,[123]⟩,⟨9,[]⟩,⟨6,[]⟩,⟨3,[126,131,142,144]⟩,⟨9,[127]⟩,⟨5,[128,130]⟩,⟨0,[129]⟩,⟨1,[]⟩,⟨0,[]⟩,⟨9,[132]⟩,⟨5,[133,135,136]⟩,⟨0,[134]⟩,⟨1,[]⟩,⟨0,[]⟩,⟨0,[137]⟩,⟨2,[138,139]⟩,⟨8,[]⟩,⟨6,[140,141]⟩,⟨1,[]⟩,⟨1,[]⟩,⟨0,[143]⟩,⟨1,[]⟩,⟨0,[]⟩,⟨7,[146,205]⟩,⟨8,[147,157,176,195]⟩,⟨1,[148,151,156]⟩,⟨0,[149,150]⟩,⟨3,[]⟩,⟨3,[]⟩,⟨6,[152,154]⟩,⟨0,[153]⟩,⟨3,[]⟩,⟨0,[155]⟩,⟨3,[]⟩,⟨6,[]⟩,⟨1,[158,159,170,175]⟩,⟨6,[]⟩,⟨6,[160,165]⟩,⟨5,[161,162]⟩,⟨3,[]⟩,⟨0,[163,164]⟩,⟨3,[]⟩,⟨2,[]⟩,⟨5,[166,167]⟩,⟨3,[]⟩,⟨0,[168,169]⟩,⟨3,[]⟩,⟨2,[]⟩,⟨6,[171,173]⟩,⟨3,[172]⟩,⟨9,[]⟩,⟨3,[174]⟩,⟨9,[]⟩,⟨6,[]⟩,⟨1,[177,178,189,194]⟩,⟨6,[]⟩,⟨6,[179,184]⟩,⟨5,[180,181]⟩,⟨3,[]⟩,⟨0,[182,183]⟩,⟨3,[]⟩,⟨2,[]⟩,⟨5,[185,186]⟩,⟨3,[]⟩,⟨0,[187,188]⟩,⟨3,[]⟩,⟨2,[]⟩,⟨6,[190,192]⟩,⟨3,[191]⟩,⟨9,[]⟩,⟨3,[193]⟩,⟨9,[]⟩,⟨6,[]⟩,⟨1,[196,199,204]⟩,⟨0,[197,198]⟩,⟨3,[]⟩,⟨3,[]⟩,⟨6,[200,202]⟩,⟨0,[201]⟩,⟨3,[]⟩,⟨0,[203]⟩,⟨3,[]⟩,⟨6,[]⟩,⟨3,[206,212]⟩,⟨9,[207]⟩,⟨5,[208,210]⟩,⟨0,[209]⟩,⟨1,[]⟩,⟨0,[211]⟩,⟨1,[]⟩,⟨9,[213]⟩,⟨0,[214,215,216]⟩,⟨5,[]⟩,⟨5,[]⟩,⟨5,[217]⟩,⟨2,[218,219]⟩,⟨8,[]⟩,⟨6,[220,221]⟩,⟨1,[]⟩,⟨1,[]⟩,⟨7,[223]⟩,⟨0,[224,225]⟩,⟨1,[]⟩,⟨5,[]⟩]
def library : Array Book := #[K10,K14,K15,K16,K18,K20,K21,K27,K28,K32]
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open SparseLedger
theorem survivorEliminated0 : verify 11 printed library (chosen 0) 1=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open SparseLedger
theorem survivorEliminated1 : verify 11 printed library (chosen 1) 145=true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open SparseLedger
theorem rootOptions : indices starting K18 = [0,1,2] := by decide +kernel
theorem realThirdSubtree : verify 11 printed library (chosen 2) 222 = true := by decide +kernel
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
namespace OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
open Del8 (Cell Board)
open SparseLedger
theorem insertMiddle {α:Type}(p:α→Prop)(a b c d e f g h i j:α)
 (one:p e)(many:∀x∈[a,b,c,d,f,g,h,i,j],p x) : ∀x∈#[a,b,c,d,e,f,g,h,i,j],p x := by
 intro x hx
 have reorder:x=e ∨ x∈[a,b,c,d,f,g,h,i,j] := by
   have hx' : x∈[a,b,c,d,e,f,g,h,i,j] := by simpa using hx
   simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx' ⊢
   tauto
 rcases reorder with rfl|m
 · exact one
 · exact many x m
theorem originalSeatSixtyTwoImpossible (q:Board)(pin:realPins q)
 (ord:∀e∈TwentyFourCanonicalOriginalRows.edges,q e.1<q e.2)(fit:OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight q)
 (high:137618≤OriginalGridArithmetic.original q)(sel:q 35=62) : False := by
 obtain ⟨env,first,more⟩:=authenticOffers q pin ord fit high sel
 obtain ⟨nn,cap⟩:=ledger q pin ord fit high
 have allBooks:∀b∈library,b.live q:=
   insertMiddle (fun b:Book=>b.live q) K10 K14 K15 K16 K18 K20 K21 K27 K28 K32 first more
 obtain ⟨j,hj,hp⟩:=genuineIndex q ord nn cap starting K18 env first
 rw [rootOptions] at hj
 have nope (x k:ℕ)(hm:(chosen x).actual q)(yes:verify 11 printed library (chosen x) k=true):False := by
   have no:=invariant q ord nn cap printed library allBooks 11 (chosen x) hm k
   exact Bool.false_ne_true (no.symm.trans yes)
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
 rcases hj with rfl|rfl|rfl
 · exact nope 0 1 hp survivorEliminated0
 · exact nope 1 145 hp survivorEliminated1
 · exact nope 2 222 hp realThirdSubtree
end OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712.Branch62
end
section
open Finset
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
open OriginalGridLinkedDivisorTuples.RawTwentyFour.Literal.OriginalChairRows.Cut712
open Del8 (Cell Board)
open OriginalGridDisjointPhysicalMenus (allowed fits)
private theorem originalMaskOfMember169 (i : Fin 64) : ((#[202899456,26543503441920,66125924401152,6795266437158912,6821809940600832,1758165828521584152,2318210313230336,16961350949551104,1747960161588232728,2594215222373777440,4342175383962075708,4324019696052535296,2594215222373842980,2594214122862149632,4323598035499155516,72057594037927936,28783572718593024,2612792570836763172,4792111478498951490,17000933370510336,9223372036854775808,2774640682445406566,4792111478498951232,470810624,4792111478498951168,18186502144,52479131648,7386326700872794470,121064390656,128,6821809940598784,4323597479284113468,258234908672,9036611190784,1,26594437496832,1746344164074863640,7386326700872794468] : Array Nat)[((#[0,1,2,3,4,5,6,5,7,8,4,9,4,8,10,11,4,12,4,13,14,8,4,15,16,8,17,18,19,20,19,21,5,7,8,22,23,7,5,24,25,18,26,10,27,7,28,29,30,31,5,10,32,18,5,18,5,7,33,34,35,36,27,37] : Array Nat)[i.val]!)]!) = OriginalGridTwentyFourEightTwentyTwo.tight[i.val]! := by
  exact (by decide +kernel : ∀j:Fin 64, ((#[202899456,26543503441920,66125924401152,6795266437158912,6821809940600832,1758165828521584152,2318210313230336,16961350949551104,1747960161588232728,2594215222373777440,4342175383962075708,4324019696052535296,2594215222373842980,2594214122862149632,4323598035499155516,72057594037927936,28783572718593024,2612792570836763172,4792111478498951490,17000933370510336,9223372036854775808,2774640682445406566,4792111478498951232,470810624,4792111478498951168,18186502144,52479131648,7386326700872794470,121064390656,128,6821809940598784,4323597479284113468,258234908672,9036611190784,1,26594437496832,1746344164074863640,7386326700872794468] : Array Nat)[((#[0,1,2,3,4,5,6,5,7,8,4,9,4,8,10,11,4,12,4,13,14,8,4,15,16,8,17,18,19,20,19,21,5,7,8,22,23,7,5,24,25,18,26,10,27,7,28,29,30,31,5,10,32,18,5,18,5,7,33,34,35,36,27,37] : Array Nat)[j.val]!)]!) = OriginalGridTwentyFourEightTwentyTwo.tight[j.val]!) i
theorem secondCutUsesOnlyItsAllowedArrangements : H2 := by
  intro p ap bp cp dp ord fit0
  change OriginalGridArithmetic.registered p≤550468
  by_contra! tooHigh
  have scale:=OriginalGridArithmetic.genuineCenteredValueIsFourTimesAnInteger p
  have high:137617<OriginalGridArithmetic.original p:=by omega
  have F : OriginalGridDisjointPhysicalMenus.fits OriginalGridTwentyFourEightTwentyTwo.tight p := by
    intro i
    have e:=fit0 i
    rw [originalMaskOfMember169] at e
    exact e
  have P:=OriginalGridLinkedDivisorTuples.RawTwentyFour.pins_of_raw p ap bp cp dp
  have hi:137618≤OriginalGridArithmetic.original p := by omega
  have M:=through p P ord F hi
  have a6:=PacketSix.no6 p P ord F hi
  have n15:=Branch15.originalSeat15Impossible p P ord F hi
  have n55:=Branch55.originalSeat55Impossible p P ord F hi
  have n57:=Branch57.originalSeat57Impossible p P ord F hi
  have n62:=Branch62.originalSeatSixtyTwoImpossible p P ord F hi
  have a48:=No48.no48 p P ord F hi
  have allowed36:∀s:Cell,allowed remaining 35 s → s=6 ∨ s=15 ∨ s=48 ∨ s=55 ∨ s=57 ∨ s=62 := by decide +kernel
  obtain h6|h15|h48|h55|h57|h62:=allowed36 _ (M _)
  · exact (a6 h6).elim
  · exact (n15 h15).elim
  · exact (a48 h48).elim
  · exact n55 h55
  · exact n57 h57
  · exact (n62 h62).elim
end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
end
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.secondCutUsesOnlyItsAllowedArrangements
