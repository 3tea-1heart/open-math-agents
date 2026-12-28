import OMAReductions.R_Erdos128_erdos_128_R8_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Card

-- Step Erdos128.erdos_128.R8.H2.R1.H1: six-site common-neighbour palette into Clebsch, A4, or H9
-- Credit: @prodypanda
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R8.H2.R1.lean

namespace Erdos128R8H2R1H1

private def hostA : Array (Array â„•) :=
  #[#[33046,16937,9289,6278,6241,9362,17044,33128,5761,10562,18724,34328,24856,37412,37954,26753],
    #[240,480,960,1920,1793,1539,1031,15,30,60,120,0,0,0,0,0],
    #[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63,0,0,0]]

private def edgeBool (t : Fin 3) (i j : Fin 16) : Bool :=
  ((hostA[t.val]?.getD #[])[i.val]?.getD 0).testBit j.val

private def hostRow (t : Fin 3) (i : Fin 16) : â„• :=
  match t.val, i.val with
  | 0, 0 => 33046 | 0, 1 => 16937 | 0, 2 => 9289 | 0, 3 => 6278 | 0, 4 => 6241 | 0, 5 => 9362 | 0, 6 => 17044 | 0, 7 => 33128 | 0, 8 => 5761 | 0, 9 => 10562 | 0, 10 => 18724 | 0, 11 => 34328 | 0, 12 => 24856 | 0, 13 => 37412 | 0, 14 => 37954 | 0, 15 => 26753
  | 1, 0 => 240 | 1, 1 => 480 | 1, 2 => 960 | 1, 3 => 1920 | 1, 4 => 1793 | 1, 5 => 1539 | 1, 6 => 1031 | 1, 7 => 15 | 1, 8 => 30 | 1, 9 => 60 | 1, 10 => 120 | 1, 11 => 0 | 1, 12 => 0 | 1, 13 => 0 | 1, 14 => 0 | 1, 15 => 0
  | 2, 0 => 7680 | 2, 1 => 7424 | 2, 2 => 6784 | 2, 3 => 5696 | 2, 4 => 6528 | 2, 5 => 5440 | 2, 6 => 2216 | 2, 7 => 1108 | 2, 8 => 562 | 2, 9 => 269 | 2, 10 => 171 | 2, 11 => 87 | 2, 12 => 63 | 2, 13 => 0 | 2, 14 => 0 | 2, 15 => 0
  | _, _ => 0

private lemma edgeBool_eq_hostRow :
    âˆ€ (t : Fin 3) (i j : Fin 16), edgeBool t i j = (hostRow t i).testBit j.val := by
  decide +kernel

private def tplMask (r : Fin 10) (i : Fin 6) : â„• :=
  match r.val, i.val with
  | 0, 0 => 2 | 0, 1 => 5 | 0, 2 => 10 | 0, 3 => 20 | 0, 4 => 8 | 0, 5 => 0
  | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 8 | 1, 3 => 4 | 1, 4 => 32 | 1, 5 => 16
  | 2, 0 => 2 | 2, 1 => 5 | 2, 2 => 10 | 2, 3 => 4 | 2, 4 => 32 | 2, 5 => 16
  | 3, 0 => 14 | 3, 1 => 1 | 3, 2 => 17 | 3, 3 => 33 | 3, 4 => 4 | 3, 5 => 8
  | 4, 0 => 18 | 4, 1 => 5 | 4, 2 => 10 | 4, 3 => 20 | 4, 4 => 9 | 4, 5 => 0
  | 5, 0 => 2 | 5, 1 => 5 | 5, 2 => 10 | 5, 3 => 20 | 5, 4 => 40 | 5, 5 => 16
  | 6, 0 => 26 | 6, 1 => 37 | 6, 2 => 10 | 6, 3 => 5 | 6, 4 => 1 | 6, 5 => 2
  | 7, 0 => 50 | 7, 1 => 5 | 7, 2 => 10 | 7, 3 => 20 | 7, 4 => 9 | 7, 5 => 1
  | 8, 0 => 34 | 8, 1 => 5 | 8, 2 => 10 | 8, 3 => 20 | 8, 4 => 40 | 8, 5 => 17
  | 9, 0 => 14 | 9, 1 => 49 | 9, 2 => 17 | 9, 3 => 33 | 9, 4 => 6 | 9, 5 => 10
  | _, _ => 0

private def tplAdj (r : Fin 10) (i j : Fin 6) : Bool :=
  (tplMask r i).testBit j.val

private lemma tplAdj_symm : âˆ€ (r : Fin 10) (i j : Fin 6), tplAdj r i j = tplAdj r j i := by
  decide +kernel

private lemma tplAdj_diag : âˆ€ (r : Fin 10) (i : Fin 6), tplAdj r i i = false := by
  decide +kernel

private def tplHost (r : Fin 10) : Fin 3 :=
  match r.val with
  | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 0 | 5 => 2 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | _ => 0

private def tplMap (r : Fin 10) (i : Fin 6) : Fin 16 :=
  match r.val, i.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 7 | 0, 4 => 6 | 0, 5 => 10
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 6 | 1, 3 => 7 | 1, 4 => 10 | 1, 5 => 11
  | 2, 0 => 10 | 2, 1 => 7 | 2, 2 => 6 | 2, 3 => 11 | 2, 4 => 8 | 2, 5 => 9
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 4 | 3, 4 => 10 | 3, 5 => 12
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 3 | 4, 3 => 7 | 4, 4 => 8 | 4, 5 => 13
  | 5, 0 => 2 | 5, 1 => 9 | 5, 2 => 0 | 5, 3 => 10 | 5, 4 => 5 | 5, 5 => 6
  | 6, 0 => 0 | 6, 1 => 1 | 6, 2 => 3 | 6, 3 => 2 | 6, 4 => 4 | 6, 5 => 9
  | 7, 0 => 0 | 7, 1 => 1 | 7, 2 => 3 | 7, 3 => 7 | 7, 4 => 8 | 7, 5 => 4
  | 8, 0 => 0 | 8, 1 => 1 | 8, 2 => 3 | 8, 3 => 7 | 8, 4 => 6 | 8, 5 => 4
  | 9, 0 => 0 | 9, 1 => 1 | 9, 2 => 2 | 9, 3 => 4 | 9, 4 => 3 | 9, 5 => 5
  | _, _ => 0

private def pick6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 6 â†’ Bool
  | âŸ¨0, _âŸ© => b0 | âŸ¨1, _âŸ© => b1 | âŸ¨2, _âŸ© => b2
  | âŸ¨3, _âŸ© => b3 | âŸ¨4, _âŸ© => b4 | âŸ¨5, _âŸ© => b5

private def TplGoodProp (r : Fin 10) : Prop :=
  (âˆ€ i j : Fin 6, tplAdj r i j = true â†’
    (hostRow (tplHost r) (tplMap r i)).testBit (tplMap r j).val = true) âˆ§
  (âˆ€ b0 b1 b2 b3 b4 b5 : Bool,
    (âˆ€ i j : Fin 6, pick6 b0 b1 b2 b3 b4 b5 i = true â†’
      pick6 b0 b1 b2 b3 b4 b5 j = true â†’ tplAdj r i j = false) â†’
    âˆƒ a : Fin 16, âˆ€ i : Fin 6, pick6 b0 b1 b2 b3 b4 b5 i = true â†’
      (hostRow (tplHost r) a).testBit (tplMap r i).val = true)

private lemma tpl_good_0 : TplGoodProp 0 := by decide +kernel
private lemma tpl_good_1 : TplGoodProp 1 := by decide +kernel
private lemma tpl_good_2 : TplGoodProp 2 := by decide +kernel
private lemma tpl_good_3 : TplGoodProp 3 := by decide +kernel
private lemma tpl_good_4 : TplGoodProp 4 := by decide +kernel
private lemma tpl_good_5 : TplGoodProp 5 := by decide +kernel
private lemma tpl_good_6 : TplGoodProp 6 := by decide +kernel
private lemma tpl_good_7 : TplGoodProp 7 := by decide +kernel
private lemma tpl_good_8 : TplGoodProp 8 := by decide +kernel
private lemma tpl_good_9 : TplGoodProp 9 := by decide +kernel

private lemma tpl_good (r : Fin 10) : TplGoodProp r := by
  rcases r with âŸ¨k, hkâŸ©
  match k, hk with
  | 0, _ => exact tpl_good_0 | 1, _ => exact tpl_good_1 | 2, _ => exact tpl_good_2 | 3, _ => exact tpl_good_3 | 4, _ => exact tpl_good_4 | 5, _ => exact tpl_good_5 | 6, _ => exact tpl_good_6 | 7, _ => exact tpl_good_7 | 8, _ => exact tpl_good_8 | 9, _ => exact tpl_good_9

private lemma of_template {X : Type}
    (H : SimpleGraph X) [DecidableRel H.Adj]
    (r : Fin 10) (Ï† : X â†’ Fin 6)
    (hÏ† : âˆ€ x y : X, H.Adj x y â†” tplAdj r (Ï† x) (Ï† y) = true) :
    âˆƒ t : Fin 3, âˆƒ f : X â†’ Fin 16,
      (âˆ€ x y : X, H.Adj x y â†’ edgeBool t (f x) (f y) = true) âˆ§
      (âˆ€ S : Finset X, (âˆ€ x âˆˆ S, âˆ€ y âˆˆ S, Â¬ H.Adj x y) â†’
        âˆƒ a : Fin 16, âˆ€ x âˆˆ S, edgeBool t a (f x) = true) := by
  refine âŸ¨tplHost r, fun x => tplMap r (Ï† x), ?_, ?_âŸ©
  Â· intro x y hxy
    rw [edgeBool_eq_hostRow]
    exact (tpl_good r).1 (Ï† x) (Ï† y) ((hÏ† x y).mp hxy)
  Â· intro S hS
    let b : Fin 6 â†’ Bool := fun i => decide (âˆƒ x âˆˆ S, Ï† x = i)
    have hP : pick6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) = b := by
      funext âŸ¨k, hkâŸ©
      match k, hk with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
    have hind : âˆ€ i j : Fin 6,
        pick6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) i = true â†’
        pick6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) j = true â†’
        tplAdj r i j = false := by
      intro i j hi hj
      rw [hP] at hi hj
      obtain âŸ¨x, hxS, hxiâŸ© := of_decide_eq_true hi
      obtain âŸ¨y, hyS, hyjâŸ© := of_decide_eq_true hj
      cases hval : tplAdj r i j
      Â· rfl
      Â· exfalso
        rw [â† hxi, â† hyj] at hval
        exact hS x hxS y hyS ((hÏ† x y).mpr hval)
    obtain âŸ¨a, haâŸ© := (tpl_good r).2 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) hind
    refine âŸ¨a, fun x hxS => ?_âŸ©
    rw [edgeBool_eq_hostRow]
    apply ha (Ï† x)
    rw [hP]
    exact decide_eq_true âŸ¨x, hxS, rflâŸ©

private def decTpl (c : â„•) : Fin 10 := âŸ¨(c % 16) % 10, Nat.mod_lt _ (by decide)âŸ©

private def decPhi (c : â„•) : Fin 6 â†’ Fin 6
  | âŸ¨0, _âŸ© => âŸ¨((c / 16) % 8) % 6, Nat.mod_lt _ (by decide)âŸ©
  | âŸ¨1, _âŸ© => âŸ¨((c / 128) % 8) % 6, Nat.mod_lt _ (by decide)âŸ©
  | âŸ¨2, _âŸ© => âŸ¨((c / 1024) % 8) % 6, Nat.mod_lt _ (by decide)âŸ©
  | âŸ¨3, _âŸ© => âŸ¨((c / 8192) % 8) % 6, Nat.mod_lt _ (by decide)âŸ©
  | âŸ¨4, _âŸ© => âŸ¨((c / 65536) % 8) % 6, Nat.mod_lt _ (by decide)âŸ©
  | âŸ¨5, _âŸ© => âŸ¨((c / 524288) % 8) % 6, Nat.mod_lt _ (by decide)âŸ©

private def eqUpper (f g : Fin 6 â†’ Fin 6 â†’ Bool) : Bool :=
  (f 0 1 == g 0 1) && (f 0 2 == g 0 2) && (f 0 3 == g 0 3) && (f 0 4 == g 0 4) && (f 0 5 == g 0 5) &&
  (f 1 2 == g 1 2) && (f 1 3 == g 1 3) && (f 1 4 == g 1 4) && (f 1 5 == g 1 5) &&
  (f 2 3 == g 2 3) && (f 2 4 == g 2 4) && (f 2 5 == g 2 5) &&
  (f 3 4 == g 3 4) && (f 3 5 == g 3 5) && (f 4 5 == g 4 5)

private lemma fin6_lt_cases (P : Fin 6 â†’ Fin 6 â†’ Prop)
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h04 : P 0 4) (h05 : P 0 5)
    (h12 : P 1 2) (h13 : P 1 3) (h14 : P 1 4) (h15 : P 1 5)
    (h23 : P 2 3) (h24 : P 2 4) (h25 : P 2 5)
    (h34 : P 3 4) (h35 : P 3 5) (h45 : P 4 5) :
    âˆ€ i j : Fin 6, i < j â†’ P i j := by
  intro âŸ¨a, haâŸ© âŸ¨b, hbâŸ© hlt
  change a < b at hlt
  match a, b with
  | 0, 1 => exact h01 | 0, 2 => exact h02 | 0, 3 => exact h03 | 0, 4 => exact h04 | 0, 5 => exact h05
  | 1, 2 => exact h12 | 1, 3 => exact h13 | 1, 4 => exact h14 | 1, 5 => exact h15
  | 2, 3 => exact h23 | 2, 4 => exact h24 | 2, 5 => exact h25
  | 3, 4 => exact h34 | 3, 5 => exact h35 | 4, 5 => exact h45
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => omega
  | _ + 6, _ | _, _ + 6 => omega

private lemma eq_of_eqUpper (f g : Fin 6 â†’ Fin 6 â†’ Bool)
    (fsym : âˆ€ i j, f i j = f j i) (gsym : âˆ€ i j, g i j = g j i)
    (fdiag : âˆ€ i, f i i = false) (gdiag : âˆ€ i, g i i = false)
    (h : eqUpper f g = true) : âˆ€ i j : Fin 6, f i j = g i j := by
  simp only [eqUpper, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with âŸ¨âŸ¨âŸ¨âŸ¨âŸ¨âŸ¨âŸ¨âŸ¨âŸ¨âŸ¨âŸ¨âŸ¨âŸ¨âŸ¨h01, h02âŸ©, h03âŸ©, h04âŸ©, h05âŸ©, h12âŸ©, h13âŸ©, h14âŸ©, h15âŸ©, h23âŸ©, h24âŸ©, h25âŸ©, h34âŸ©, h35âŸ©, h45âŸ©
  have hlt : âˆ€ i j : Fin 6, i < j â†’ f i j = g i j :=
    fin6_lt_cases (fun i j => f i j = g i j) h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  Â· exact hlt i j hij
  Â· rw [fdiag i, gdiag i]
  Â· rw [fsym i j, gsym i j]; exact hlt j i hij

private lemma adj_iff_of_lt (H' : SimpleGraph (Fin 6)) (g : Fin 6 â†’ Fin 6 â†’ Bool)
    (gsym : âˆ€ i j, g i j = g j i) (gdiag : âˆ€ i, g i i = false)
    (hlt : âˆ€ i j : Fin 6, i < j â†’ (H'.Adj i j â†” g i j = true)) :
    âˆ€ i j : Fin 6, H'.Adj i j â†” g i j = true := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  Â· exact hlt i j hij
  Â· simp [H'.loopless.irrefl i, gdiag i]
  Â· rw [gsym i j]
    exact âŸ¨fun h => (hlt j i hij).mp h.symm, fun h => ((hlt j i hij).mpr h).symmâŸ©

private lemma testBit_pack (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    let mv := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0)
    mv < 512 âˆ§
    mv.testBit 0 = b0 âˆ§ mv.testBit 1 = b1 âˆ§ mv.testBit 2 = b2 âˆ§
    mv.testBit 3 = b3 âˆ§ mv.testBit 4 = b4 âˆ§ mv.testBit 5 = b5 âˆ§
    mv.testBit 6 = b6 âˆ§ mv.testBit 7 = b7 âˆ§ mv.testBit 8 = b8 := by
  revert b0 b1 b2 b3 b4 b5 b6 b7 b8; decide +kernel

private def adj1 (m : â„•) (i j : Fin 6) : Bool :=
  let a := if i.val â‰¤ j.val then i.val else j.val
  let b := if i.val â‰¤ j.val then j.val else i.val
  match a, b with
  | 0, 1 => true
  | 2, 3 => m.testBit 0 | 2, 4 => m.testBit 1 | 2, 5 => m.testBit 2
  | 3, 4 => m.testBit 3 | 3, 5 => m.testBit 4 | 4, 5 => m.testBit 5
  | _, _ => false

private lemma adj1_symm (m : â„•) (i j : Fin 6) : adj1 m i j = adj1 m j i := by
  dsimp only [adj1]
  by_cases h1 : i.val â‰¤ j.val
  Â· by_cases h2 : j.val â‰¤ i.val
    Â· have heq : i.val = j.val := Nat.le_antisymm h1 h2
      simp only [h1, h2, â†“reduceIte, heq]
    Â· simp only [h1, h2, â†“reduceIte]
  Â· have h2 : j.val â‰¤ i.val := Nat.le_of_not_ge h1
    simp only [h1, h2, â†“reduceIte]

private lemma adj1_diag (m : â„•) (i : Fin 6) : adj1 m i i = false := by
  rcases i with âŸ¨k, hkâŸ©
  match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl

private def tf1 (m : â„•) : Bool :=
  !(m.testBit 0 && m.testBit 1 && m.testBit 3) &&
  !(m.testBit 0 && m.testBit 2 && m.testBit 4) &&
  !(m.testBit 1 && m.testBit 2 && m.testBit 5) &&
  !(m.testBit 3 && m.testBit 4 && m.testBit 5)

private def tab1 : List â„• :=[
  1797248, 2985088, 2927744, 2919552, 2468992, 2460800, 2403456, 2395264, 2913408, 2854016, 2911360, 0, 1935489, 214722, 157378, 0,
  2454656, 1936512, 2852993, 1590978, 2452608, 0, 1074882, 0, 2389120, 1805440, 1655490, 0, 737986, 0, 2387072, 0,
  2339968, 2910337, 1879168, 1705666, 2337920, 1246914, 0, 0, 1864832, 1712834, 1862784, 0, 680642, 2329728, 0, 0,
  2323584, 1254082, 1139394, 1870976, 2321536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

private lemma check_d1 : âˆ€ m : Fin 64, tf1 m.val = true â†’
    let c := tab1.getD m.val 0
    eqUpper (adj1 m.val) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j)) = true := by
  decide +kernel

private def adj2 (m : â„•) (i j : Fin 6) : Bool :=
  let a := if i.val â‰¤ j.val then i.val else j.val
  let b := if i.val â‰¤ j.val then j.val else i.val
  match a, b with
  | 0, 1 => true | 0, 2 => true
  | 1, 3 => m.testBit 0 | 1, 4 => m.testBit 1 | 1, 5 => m.testBit 2
  | 2, 3 => m.testBit 3 | 2, 4 => m.testBit 4 | 2, 5 => m.testBit 5
  | 3, 4 => m.testBit 6 | 3, 5 => m.testBit 7 | 4, 5 => m.testBit 8
  | _, _ => false

private lemma adj2_symm (m : â„•) (i j : Fin 6) : adj2 m i j = adj2 m j i := by
  dsimp only [adj2]
  by_cases h1 : i.val â‰¤ j.val
  Â· by_cases h2 : j.val â‰¤ i.val
    Â· have heq : i.val = j.val := Nat.le_antisymm h1 h2
      simp only [h1, h2, â†“reduceIte, heq]
    Â· simp only [h1, h2, â†“reduceIte]
  Â· have h2 : j.val â‰¤ i.val := Nat.le_of_not_ge h1
    simp only [h1, h2, â†“reduceIte]

private lemma adj2_diag (m : â„•) (i : Fin 6) : adj2 m i i = false := by
  rcases i with âŸ¨k, hkâŸ©
  match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl

private def tf2 (m : â„•) : Bool :=
  !(m.testBit 0 && m.testBit 1 && m.testBit 6) &&
  !(m.testBit 0 && m.testBit 2 && m.testBit 7) &&
  !(m.testBit 1 && m.testBit 2 && m.testBit 8) &&
  !(m.testBit 3 && m.testBit 4 && m.testBit 6) &&
  !(m.testBit 3 && m.testBit 5 && m.testBit 7) &&
  !(m.testBit 4 && m.testBit 5 && m.testBit 8) &&
  !(m.testBit 6 && m.testBit 7 && m.testBit 8)

private def tab2_0 : List â„• :=[
  1795200, 2973968, 2859280, 2842896, 1941776, 1925392, 1810704, 1794320, 2975760, 1770624, 2657440, 2826512, 363680, 1909008, 36000, 1777936,
  2861072, 2886816, 1598592, 2711824, 306336, 265376, 1679632, 1663248, 2844688, 2828304, 2713616, 1574016, 298144, 281760, 167072, 1646864,
  1943568, 2428064, 2141344, 2100384, 222336, 876816, 762128, 745744, 1927184, 1910800, 2133152, 2116768, 878608, 197760, 1084576, 729360,
  1812496, 2362528, 1681424, 2231456, 763920, 1313952, 25728, 614672, 1796112, 1779728, 1665040, 1648656, 747536, 731152, 616464, 1152
]
private lemma check_d2_0 : âˆ€ m : Fin 64, tf2 (0 + m.val) = true â†’
    let c := tab2_0.getD m.val 0
    eqUpper (adj2 (0 + m.val)) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j)) = true := by
  decide +kernel
private def tab2_1 : List â„• :=[
  2909312, 2908432, 2851088, 0, 1933586, 880675, 765987, 0, 2910224, 2835584, 2781316, 0, 363685, 2886822, 2910231, 0,
  2852880, 2838660, 2778240, 0, 306341, 2852887, 2657446, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1935378, 361893, 304549, 0, 287872, 811280, 753936, 0, 877091, 2885030, 2851095, 0, 813072, 214144, 159876, 0,
  762403, 2908439, 2655654, 0, 755728, 217220, 156800, 0, 0, 0, 0, 0, 0, 0, 0, 0
]
private lemma check_d2_1 : âˆ€ m : Fin 64, tf2 (64 + m.val) = true â†’
    let c := tab2_1.getD m.val 0
    eqUpper (adj2 (64 + m.val)) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j)) = true := by
  decide +kernel
private def tab2_2 : List â„• :=[
  2450560, 2449680, 2851090, 2715683, 1933584, 0, 1683491, 0, 2451472, 1918080, 2657445, 2428070, 1405060, 0, 2451479, 0,
  2852882, 2655653, 2122880, 2187536, 2139557, 0, 1671440, 0, 2712099, 2426278, 2189328, 1590400, 1933591, 0, 1077380, 0,
  1935376, 1921156, 2141349, 1935383, 1401984, 0, 363686, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1679907, 2449687, 1673232, 1593476, 361894, 0, 1074304, 0, 0, 0, 0, 0, 0, 0, 0, 0
]
private lemma check_d2_2 : âˆ€ m : Fin 64, tf2 (128 + m.val) = true â†’
    let c := tab2_2.getD m.val 0
    eqUpper (adj2 (128 + m.val)) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j)) = true := by
  decide +kernel
private def tab2_3 : List â„• :=[
  2385024, 2384144, 2851093, 0, 1933589, 0, 1802512, 0, 2385936, 1787008, 2885031, 0, 2426279, 0, 1208452, 0,
  2852885, 2886823, 2253952, 0, 1340552, 0, 1683497, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1935381, 2428071, 2258056, 0, 1336448, 0, 765993, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1804304, 1790084, 1679913, 0, 762409, 0, 1205376, 0, 0, 0, 0, 0, 0, 0, 0, 0
]
private lemma check_d2_3 : âˆ€ m : Fin 64, tf2 (192 + m.val) = true â†’
    let c := tab2_3.getD m.val 0
    eqUpper (adj2 (192 + m.val)) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j)) = true := by
  decide +kernel
private def tab2_4 : List â„• :=[
  2335872, 2908434, 2334992, 2830371, 1876240, 1912867, 0, 0, 2910226, 2294912, 2885029, 2302224, 2426277, 1843472, 0, 0,
  2336784, 2886821, 1746048, 2141350, 1290372, 2336791, 0, 0, 2826787, 2304016, 2139558, 1705088, 1876247, 1249412, 0, 0,
  1878032, 2428069, 1749124, 1878039, 1287296, 306342, 0, 0, 1909283, 1845264, 2334999, 1708164, 304550, 1246336, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]
private lemma check_d2_4 : âˆ€ m : Fin 64, tf2 (256 + m.val) = true â†’
    let c := tab2_4.getD m.val 0
    eqUpper (adj2 (256 + m.val)) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j)) = true := by
  decide +kernel
private def tab2_5 : List â„• :=[
  1860736, 2908437, 2326800, 0, 1876245, 1859856, 0, 0, 2910229, 2311296, 2657447, 0, 1283208, 1912873, 0, 0,
  2328592, 2655655, 1729664, 0, 2139559, 1265796, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1878037, 2315400, 2141351, 0, 1279104, 880681, 0, 0, 1861648, 1909289, 1732740, 0, 877097, 1262720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]
private lemma check_d2_5 : âˆ€ m : Fin 64, tf2 (320 + m.val) = true â†’
    let c := tab2_5.getD m.val 0
    eqUpper (adj2 (320 + m.val)) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j)) = true := by
  decide +kernel
private def tab2_6 : List â„• :=[
  2319488, 2449685, 2334997, 2318608, 1868048, 0, 0, 0, 2451477, 1852544, 1741960, 2830377, 363687, 0, 0, 0,
  2336789, 1856648, 1737856, 2715689, 306343, 0, 0, 0, 2320400, 2826793, 2712105, 1721472, 1273988, 0, 0, 0,
  1869840, 361895, 304551, 1724548, 1270912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]
private lemma check_d2_6 : âˆ€ m : Fin 64, tf2 (384 + m.val) = true â†’
    let c := tab2_6.getD m.val 0
    eqUpper (adj2 (384 + m.val)) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j)) = true := by
  decide +kernel
private def tab2_7 : List â„• :=[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]
private lemma check_d2_7 : âˆ€ m : Fin 64, tf2 (448 + m.val) = true â†’
    let c := tab2_7.getD m.val 0
    eqUpper (adj2 (448 + m.val)) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j)) = true := by
  decide +kernel

private lemma check_d2 (m : â„•) (hm : m < 512) (htf : tf2 m = true) :
    âˆƒ c : â„•, eqUpper (adj2 m) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j)) = true := by
  have hdiv : m / 64 < 8 := by omega
  have hmod : m % 64 < 64 := Nat.mod_lt m (by decide)
  have hdecomp : 64 * (m / 64) + m % 64 = m := Nat.div_add_mod m 64
  match hq : m / 64 with
  | 0 =>
    have heq : 0 + m % 64 = m := by omega
    rw [â† heq] at htf âŠ¢
    exact âŸ¨tab2_0.getD (m % 64) 0, check_d2_0 âŸ¨m % 64, hmodâŸ© htfâŸ©
  | 1 =>
    have heq : 64 + m % 64 = m := by omega
    rw [â† heq] at htf âŠ¢
    exact âŸ¨tab2_1.getD (m % 64) 0, check_d2_1 âŸ¨m % 64, hmodâŸ© htfâŸ©
  | 2 =>
    have heq : 128 + m % 64 = m := by omega
    rw [â† heq] at htf âŠ¢
    exact âŸ¨tab2_2.getD (m % 64) 0, check_d2_2 âŸ¨m % 64, hmodâŸ© htfâŸ©
  | 3 =>
    have heq : 192 + m % 64 = m := by omega
    rw [â† heq] at htf âŠ¢
    exact âŸ¨tab2_3.getD (m % 64) 0, check_d2_3 âŸ¨m % 64, hmodâŸ© htfâŸ©
  | 4 =>
    have heq : 256 + m % 64 = m := by omega
    rw [â† heq] at htf âŠ¢
    exact âŸ¨tab2_4.getD (m % 64) 0, check_d2_4 âŸ¨m % 64, hmodâŸ© htfâŸ©
  | 5 =>
    have heq : 320 + m % 64 = m := by omega
    rw [â† heq] at htf âŠ¢
    exact âŸ¨tab2_5.getD (m % 64) 0, check_d2_5 âŸ¨m % 64, hmodâŸ© htfâŸ©
  | 6 =>
    have heq : 384 + m % 64 = m := by omega
    rw [â† heq] at htf âŠ¢
    exact âŸ¨tab2_6.getD (m % 64) 0, check_d2_6 âŸ¨m % 64, hmodâŸ© htfâŸ©
  | 7 =>
    have heq : 448 + m % 64 = m := by omega
    rw [â† heq] at htf âŠ¢
    exact âŸ¨tab2_7.getD (m % 64) 0, check_d2_7 âŸ¨m % 64, hmodâŸ© htfâŸ©
  | _ + 8 => omega

private def adj3 (m : â„•) (i j : Fin 6) : Bool :=
  let a := if i.val â‰¤ j.val then i.val else j.val
  let b := if i.val â‰¤ j.val then j.val else i.val
  match a, b with
  | 0, 1 => true | 0, 2 => true | 0, 3 => true
  | 1, 4 => m.testBit 0 | 2, 4 => m.testBit 1 | 3, 4 => m.testBit 2
  | 1, 5 => m.testBit 3 | 2, 5 => m.testBit 4 | 3, 5 => m.testBit 5
  | 4, 5 => m.testBit 6
  | _, _ => false

private lemma adj3_symm (m : â„•) (i j : Fin 6) : adj3 m i j = adj3 m j i := by
  dsimp only [adj3]
  by_cases h1 : i.val â‰¤ j.val
  Â· by_cases h2 : j.val â‰¤ i.val
    Â· have heq : i.val = j.val := Nat.le_antisymm h1 h2
      simp only [h1, h2, â†“reduceIte, heq]
    Â· simp only [h1, h2, â†“reduceIte]
  Â· have h2 : j.val â‰¤ i.val := Nat.le_of_not_ge h1
    simp only [h1, h2, â†“reduceIte]

private lemma adj3_diag (m : â„•) (i : Fin 6) : adj3 m i i = false := by
  rcases i with âŸ¨k, hkâŸ©
  match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl

private def tf3 (m : â„•) : Bool :=
  !(m.testBit 0 && m.testBit 3 && m.testBit 6) &&
  !(m.testBit 1 && m.testBit 4 && m.testBit 6) &&
  !(m.testBit 2 && m.testBit 5 && m.testBit 6)

private def tab3_0 : List â„• :=[
  1778816, 2818320, 2820112, 2820368, 2834448, 2834704, 2836496, 1582208, 1900816, 1769744, 2436355, 2788486, 2450691, 2781318, 289952, 1638672,
  1902608, 2895107, 1771536, 2786694, 2451587, 2108576, 2778630, 1640464, 1902864, 1412230, 1410438, 1771792, 287904, 2451593, 2450697, 1640720,
  1916944, 2909443, 2910339, 2122912, 1785872, 2765190, 2764294, 1654800, 1917200, 1405062, 273568, 2910345, 1388934, 1786128, 2436361, 1655056,
  1918992, 2124960, 1402374, 2909449, 1388038, 2895113, 1787920, 1656848, 205952, 721168, 722960, 723216, 737296, 737552, 739344, 9344
]
private lemma check_d3_0 : âˆ€ m : Fin 64, tf3 (0 + m.val) = true â†’
    let c := tab3_0.getD m.val 0
    eqUpper (adj3 (0 + m.val)) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j)) = true := by
  decide +kernel
private def tab3_1 : List â„• :=[
  2303104, 2294032, 2295824, 2296080, 2310160, 2310416, 2312208, 1713280, 1835280, 0, 1290375, 0, 1283207, 0, 1282180, 0,
  1837072, 1749127, 0, 0, 1279623, 1716356, 0, 0, 1837328, 0, 0, 0, 1279108, 0, 0, 0,
  1851408, 1741959, 1738375, 1737860, 0, 0, 0, 0, 1851664, 0, 1257604, 0, 0, 0, 0, 0,
  1853456, 1740932, 0, 0, 0, 0, 0, 0, 1254528, 0, 0, 0, 0, 0, 0, 0
]
private lemma check_d3_1 : âˆ€ m : Fin 64, tf3 (64 + m.val) = true â†’
    let c := tab3_1.getD m.val 0
    eqUpper (adj3 (64 + m.val)) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j)) = true := by
  decide +kernel

private lemma check_d3 (m : â„•) (hm : m < 128) (htf : tf3 m = true) :
    âˆƒ c : â„•, eqUpper (adj3 m) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j)) = true := by
  have hdiv : m / 64 < 2 := by omega
  have hmod : m % 64 < 64 := Nat.mod_lt m (by decide)
  have hdecomp : 64 * (m / 64) + m % 64 = m := Nat.div_add_mod m 64
  match hq : m / 64 with
  | 0 =>
    have heq : 0 + m % 64 = m := by omega
    rw [â† heq] at htf âŠ¢
    exact âŸ¨tab3_0.getD (m % 64) 0, check_d3_0 âŸ¨m % 64, hmodâŸ© htfâŸ©
  | 1 =>
    have heq : 64 + m % 64 = m := by omega
    rw [â† heq] at htf âŠ¢
    exact âŸ¨tab3_1.getD (m % 64) 0, check_d3_1 âŸ¨m % 64, hmodâŸ© htfâŸ©
  | _ + 2 => omega

private lemma not_and3 {a b c : Bool} (h : a = true â†’ b = true â†’ c = true â†’ False) :
    !(a && b && c) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma solve_norm (H' : SimpleGraph (Fin 6)) [DecidableRel H'.Adj]
    (htri : âˆ€ a b c : Fin 6, H'.Adj a b â†’ H'.Adj b c â†’ Â¬ H'.Adj a c)
    (d : â„•) (hd : d â‰¤ 5)
    (h0_nbr : âˆ€ j : Fin 6, H'.Adj 0 j â†” 1 â‰¤ j.val âˆ§ j.val â‰¤ d)
    (hdeg : âˆ€ u : Fin 6, (Finset.univ.filter (H'.Adj u)).card â‰¤ d) :
    âˆƒ t : Fin 3, âˆƒ f : Fin 6 â†’ Fin 16,
      (âˆ€ i j : Fin 6, H'.Adj i j â†’ edgeBool t (f i) (f j) = true) âˆ§
      (âˆ€ S : Finset (Fin 6), (âˆ€ i âˆˆ S, âˆ€ j âˆˆ S, Â¬ H'.Adj i j) â†’
        âˆƒ a : Fin 16, âˆ€ i âˆˆ S, edgeBool t a (f i) = true) := by
  match d, hd with
  | 0, _ =>
    refine of_template H' 0 (fun _ => 5) (fun i j => ?_)
    have hno : Â¬ H'.Adj i j := by
      intro hij
      have hpos : 0 < (Finset.univ.filter (H'.Adj i)).card :=
        Finset.card_pos.mpr âŸ¨j, Finset.mem_filter.mpr âŸ¨Finset.mem_univ j, hijâŸ©âŸ©
      have := hdeg i; omega
    exact iff_of_false hno (by decide)
  | 1, _ =>
    have h1_no : âˆ€ j : Fin 6, j â‰  0 â†’ Â¬ H'.Adj 1 j := by
      intro j hj h1j
      have hsub : ({0, j} : Finset (Fin 6)) âŠ† Finset.univ.filter (H'.Adj 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl
        Â· exact ((h0_nbr 1).mpr (by decide)).symm
        Â· exact h1j
      have h2 : 2 â‰¤ (Finset.univ.filter (H'.Adj 1)).card := by
        calc 2 = ({0, j} : Finset (Fin 6)).card := (Finset.card_pair hj.symm).symm
          _ â‰¤ (Finset.univ.filter (H'.Adj 1)).card := Finset.card_le_card hsub
      have := hdeg 1; omega
    let b0 := decide (H'.Adj 2 3); let b1 := decide (H'.Adj 2 4); let b2 := decide (H'.Adj 2 5)
    let b3 := decide (H'.Adj 3 4); let b4 := decide (H'.Adj 3 5); let b5 := decide (H'.Adj 4 5)
    let mv : â„• := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)
    have hmv : mv < 64 := by dsimp only [mv]; split_ifs <;> omega
    have hpk := testBit_pack b0 b1 b2 b3 b4 b5 false false false
    dsimp only at hpk
    have hmv_eq : (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
        (if false then 64 else 0) + (if false then 128 else 0) + (if false then 256 else 0) = mv := by
      dsimp only [mv]; simp
    rw [hmv_eq] at hpk
    rcases hpk with âŸ¨_, hb0, hb1, hb2, hb3, hb4, hb5, _, _, _âŸ©
    have hadj : âˆ€ i j : Fin 6, H'.Adj i j â†” adj1 mv i j = true := by
      apply adj_iff_of_lt H' (adj1 mv) (adj1_symm mv) (adj1_diag mv)
      apply fin6_lt_cases (fun i j => H'.Adj i j â†” adj1 mv i j = true)
      Â· change H'.Adj 0 1 â†” true = true; rw [h0_nbr]; decide
      Â· change H'.Adj 0 2 â†” false = true; rw [h0_nbr]; decide
      Â· change H'.Adj 0 3 â†” false = true; rw [h0_nbr]; decide
      Â· change H'.Adj 0 4 â†” false = true; rw [h0_nbr]; decide
      Â· change H'.Adj 0 5 â†” false = true; rw [h0_nbr]; decide
      Â· exact iff_of_false (h1_no 2 (by decide)) (by change false â‰  true; decide)
      Â· exact iff_of_false (h1_no 3 (by decide)) (by change false â‰  true; decide)
      Â· exact iff_of_false (h1_no 4 (by decide)) (by change false â‰  true; decide)
      Â· exact iff_of_false (h1_no 5 (by decide)) (by change false â‰  true; decide)
      Â· change H'.Adj 2 3 â†” mv.testBit 0 = true; rw [hb0]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 2 4 â†” mv.testBit 1 = true; rw [hb1]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 2 5 â†” mv.testBit 2 = true; rw [hb2]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 3 4 â†” mv.testBit 3 = true; rw [hb3]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 3 5 â†” mv.testBit 4 = true; rw [hb4]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 4 5 â†” mv.testBit 5 = true; rw [hb5]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
    have htf : tf1 mv = true := by
      dsimp only [tf1]
      simp only [Bool.and_eq_true]
      refine âŸ¨âŸ¨âŸ¨?_, ?_âŸ©, ?_âŸ©, ?_âŸ©
      Â· apply not_and3; intro h0 h1 h3
        exact htri 2 3 4 ((hadj 2 3).mpr (by change mv.testBit 0 = true; exact h0))
          ((hadj 3 4).mpr (by change mv.testBit 3 = true; exact h3))
          ((hadj 2 4).mpr (by change mv.testBit 1 = true; exact h1))
      Â· apply not_and3; intro h0 h2 h4
        exact htri 2 3 5 ((hadj 2 3).mpr (by change mv.testBit 0 = true; exact h0))
          ((hadj 3 5).mpr (by change mv.testBit 4 = true; exact h4))
          ((hadj 2 5).mpr (by change mv.testBit 2 = true; exact h2))
      Â· apply not_and3; intro h1 h2 h5
        exact htri 2 4 5 ((hadj 2 4).mpr (by change mv.testBit 1 = true; exact h1))
          ((hadj 4 5).mpr (by change mv.testBit 5 = true; exact h5))
          ((hadj 2 5).mpr (by change mv.testBit 2 = true; exact h2))
      Â· apply not_and3; intro h3 h4 h5
        exact htri 3 4 5 ((hadj 3 4).mpr (by change mv.testBit 3 = true; exact h3))
          ((hadj 4 5).mpr (by change mv.testBit 5 = true; exact h5))
          ((hadj 3 5).mpr (by change mv.testBit 4 = true; exact h4))
    have hchk := check_d1 âŸ¨mv, hmvâŸ© htf
    dsimp only at hchk
    let c := tab1.getD mv 0
    have heq := eq_of_eqUpper (adj1 mv) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j))
      (adj1_symm mv) (fun i j => tplAdj_symm (decTpl c) (decPhi c i) (decPhi c j))
      (adj1_diag mv) (fun i => tplAdj_diag (decTpl c) (decPhi c i)) hchk
    exact of_template H' (decTpl c) (decPhi c) (fun i j => by rw [hadj i j, heq i j])
  | 2, _ =>
    have h12 : Â¬ H'.Adj 1 2 :=
      htri 1 0 2 ((h0_nbr 1).mpr (by decide)).symm ((h0_nbr 2).mpr (by decide))
    let b0 := decide (H'.Adj 1 3); let b1 := decide (H'.Adj 1 4); let b2 := decide (H'.Adj 1 5)
    let b3 := decide (H'.Adj 2 3); let b4 := decide (H'.Adj 2 4); let b5 := decide (H'.Adj 2 5)
    let b6 := decide (H'.Adj 3 4); let b7 := decide (H'.Adj 3 5); let b8 := decide (H'.Adj 4 5)
    let mv : â„• := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0)
    have hpk := testBit_pack b0 b1 b2 b3 b4 b5 b6 b7 b8
    dsimp only at hpk
    have hmv_eq : (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
        (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) = mv := rfl
    rw [hmv_eq] at hpk
    rcases hpk with âŸ¨hmv, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8âŸ©
    have hadj : âˆ€ i j : Fin 6, H'.Adj i j â†” adj2 mv i j = true := by
      apply adj_iff_of_lt H' (adj2 mv) (adj2_symm mv) (adj2_diag mv)
      apply fin6_lt_cases (fun i j => H'.Adj i j â†” adj2 mv i j = true)
      Â· change H'.Adj 0 1 â†” true = true; rw [h0_nbr]; decide
      Â· change H'.Adj 0 2 â†” true = true; rw [h0_nbr]; decide
      Â· change H'.Adj 0 3 â†” false = true; rw [h0_nbr]; decide
      Â· change H'.Adj 0 4 â†” false = true; rw [h0_nbr]; decide
      Â· change H'.Adj 0 5 â†” false = true; rw [h0_nbr]; decide
      Â· exact iff_of_false h12 (by change false â‰  true; decide)
      Â· change H'.Adj 1 3 â†” mv.testBit 0 = true; rw [hb0]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 1 4 â†” mv.testBit 1 = true; rw [hb1]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 1 5 â†” mv.testBit 2 = true; rw [hb2]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 2 3 â†” mv.testBit 3 = true; rw [hb3]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 2 4 â†” mv.testBit 4 = true; rw [hb4]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 2 5 â†” mv.testBit 5 = true; rw [hb5]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 3 4 â†” mv.testBit 6 = true; rw [hb6]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 3 5 â†” mv.testBit 7 = true; rw [hb7]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 4 5 â†” mv.testBit 8 = true; rw [hb8]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
    have htf : tf2 mv = true := by
      dsimp only [tf2]
      simp only [Bool.and_eq_true]
      refine âŸ¨âŸ¨âŸ¨âŸ¨âŸ¨âŸ¨?_, ?_âŸ©, ?_âŸ©, ?_âŸ©, ?_âŸ©, ?_âŸ©, ?_âŸ©
      Â· apply not_and3; intro h0 h1 h6
        exact htri 1 3 4 ((hadj 1 3).mpr (by change mv.testBit 0 = true; exact h0))
          ((hadj 3 4).mpr (by change mv.testBit 6 = true; exact h6))
          ((hadj 1 4).mpr (by change mv.testBit 1 = true; exact h1))
      Â· apply not_and3; intro h0 h2 h7
        exact htri 1 3 5 ((hadj 1 3).mpr (by change mv.testBit 0 = true; exact h0))
          ((hadj 3 5).mpr (by change mv.testBit 7 = true; exact h7))
          ((hadj 1 5).mpr (by change mv.testBit 2 = true; exact h2))
      Â· apply not_and3; intro h1 h2 h8
        exact htri 1 4 5 ((hadj 1 4).mpr (by change mv.testBit 1 = true; exact h1))
          ((hadj 4 5).mpr (by change mv.testBit 8 = true; exact h8))
          ((hadj 1 5).mpr (by change mv.testBit 2 = true; exact h2))
      Â· apply not_and3; intro h3 h4 h6
        exact htri 2 3 4 ((hadj 2 3).mpr (by change mv.testBit 3 = true; exact h3))
          ((hadj 3 4).mpr (by change mv.testBit 6 = true; exact h6))
          ((hadj 2 4).mpr (by change mv.testBit 4 = true; exact h4))
      Â· apply not_and3; intro h3 h5 h7
        exact htri 2 3 5 ((hadj 2 3).mpr (by change mv.testBit 3 = true; exact h3))
          ((hadj 3 5).mpr (by change mv.testBit 7 = true; exact h7))
          ((hadj 2 5).mpr (by change mv.testBit 5 = true; exact h5))
      Â· apply not_and3; intro h4 h5 h8
        exact htri 2 4 5 ((hadj 2 4).mpr (by change mv.testBit 4 = true; exact h4))
          ((hadj 4 5).mpr (by change mv.testBit 8 = true; exact h8))
          ((hadj 2 5).mpr (by change mv.testBit 5 = true; exact h5))
      Â· apply not_and3; intro h6 h7 h8
        exact htri 3 4 5 ((hadj 3 4).mpr (by change mv.testBit 6 = true; exact h6))
          ((hadj 4 5).mpr (by change mv.testBit 8 = true; exact h8))
          ((hadj 3 5).mpr (by change mv.testBit 7 = true; exact h7))
    obtain âŸ¨c, hchkâŸ© := check_d2 mv hmv htf
    have heq := eq_of_eqUpper (adj2 mv) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j))
      (adj2_symm mv) (fun i j => tplAdj_symm (decTpl c) (decPhi c i) (decPhi c j))
      (adj2_diag mv) (fun i => tplAdj_diag (decTpl c) (decPhi c i)) hchk
    exact of_template H' (decTpl c) (decPhi c) (fun i j => by rw [hadj i j, heq i j])
  | 3, _ =>
    have h12 : Â¬ H'.Adj 1 2 :=
      htri 1 0 2 ((h0_nbr 1).mpr (by decide)).symm ((h0_nbr 2).mpr (by decide))
    have h13 : Â¬ H'.Adj 1 3 :=
      htri 1 0 3 ((h0_nbr 1).mpr (by decide)).symm ((h0_nbr 3).mpr (by decide))
    have h23 : Â¬ H'.Adj 2 3 :=
      htri 2 0 3 ((h0_nbr 2).mpr (by decide)).symm ((h0_nbr 3).mpr (by decide))
    let b0 := decide (H'.Adj 1 4); let b1 := decide (H'.Adj 2 4); let b2 := decide (H'.Adj 3 4)
    let b3 := decide (H'.Adj 1 5); let b4 := decide (H'.Adj 2 5); let b5 := decide (H'.Adj 3 5)
    let b6 := decide (H'.Adj 4 5)
    let mv : â„• := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0)
    have hmv : mv < 128 := by dsimp only [mv]; split_ifs <;> omega
    have hpk := testBit_pack b0 b1 b2 b3 b4 b5 b6 false false
    dsimp only at hpk
    have hmv_eq : (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
        (if b6 then 64 else 0) + (if false then 128 else 0) + (if false then 256 else 0) = mv := by
      dsimp only [mv]; simp
    rw [hmv_eq] at hpk
    rcases hpk with âŸ¨_, hb0, hb1, hb2, hb3, hb4, hb5, hb6, _, _âŸ©
    have hadj : âˆ€ i j : Fin 6, H'.Adj i j â†” adj3 mv i j = true := by
      apply adj_iff_of_lt H' (adj3 mv) (adj3_symm mv) (adj3_diag mv)
      apply fin6_lt_cases (fun i j => H'.Adj i j â†” adj3 mv i j = true)
      Â· change H'.Adj 0 1 â†” true = true; rw [h0_nbr]; decide
      Â· change H'.Adj 0 2 â†” true = true; rw [h0_nbr]; decide
      Â· change H'.Adj 0 3 â†” true = true; rw [h0_nbr]; decide
      Â· change H'.Adj 0 4 â†” false = true; rw [h0_nbr]; decide
      Â· change H'.Adj 0 5 â†” false = true; rw [h0_nbr]; decide
      Â· exact iff_of_false h12 (by change false â‰  true; decide)
      Â· exact iff_of_false h13 (by change false â‰  true; decide)
      Â· change H'.Adj 1 4 â†” mv.testBit 0 = true; rw [hb0]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 1 5 â†” mv.testBit 3 = true; rw [hb3]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· exact iff_of_false h23 (by change false â‰  true; decide)
      Â· change H'.Adj 2 4 â†” mv.testBit 1 = true; rw [hb1]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 2 5 â†” mv.testBit 4 = true; rw [hb4]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 3 4 â†” mv.testBit 2 = true; rw [hb2]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 3 5 â†” mv.testBit 5 = true; rw [hb5]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
      Â· change H'.Adj 4 5 â†” mv.testBit 6 = true; rw [hb6]; exact âŸ¨decide_eq_true, of_decide_eq_trueâŸ©
    have htf : tf3 mv = true := by
      dsimp only [tf3]
      simp only [Bool.and_eq_true]
      refine âŸ¨âŸ¨?_, ?_âŸ©, ?_âŸ©
      Â· apply not_and3; intro h0 h3 h6
        exact htri 1 4 5 ((hadj 1 4).mpr (by change mv.testBit 0 = true; exact h0))
          ((hadj 4 5).mpr (by change mv.testBit 6 = true; exact h6))
          ((hadj 1 5).mpr (by change mv.testBit 3 = true; exact h3))
      Â· apply not_and3; intro h1 h4 h6
        exact htri 2 4 5 ((hadj 2 4).mpr (by change mv.testBit 1 = true; exact h1))
          ((hadj 4 5).mpr (by change mv.testBit 6 = true; exact h6))
          ((hadj 2 5).mpr (by change mv.testBit 4 = true; exact h4))
      Â· apply not_and3; intro h2 h5 h6
        exact htri 3 4 5 ((hadj 3 4).mpr (by change mv.testBit 2 = true; exact h2))
          ((hadj 4 5).mpr (by change mv.testBit 6 = true; exact h6))
          ((hadj 3 5).mpr (by change mv.testBit 5 = true; exact h5))
    obtain âŸ¨c, hchkâŸ© := check_d3 mv hmv htf
    have heq := eq_of_eqUpper (adj3 mv) (fun i j => tplAdj (decTpl c) (decPhi c i) (decPhi c j))
      (adj3_symm mv) (fun i j => tplAdj_symm (decTpl c) (decPhi c i) (decPhi c j))
      (adj3_diag mv) (fun i => tplAdj_diag (decTpl c) (decPhi c i)) hchk
    exact of_template H' (decTpl c) (decPhi c) (fun i j => by rw [hadj i j, heq i j])
  | 4, _ =>
    let Ï† : Fin 6 â†’ Fin 6 := fun i =>
      if i = 0 then 1 else if i = 5 then 3 else if H'.Adj 5 i then 2 else 0
    refine of_template H' 0 Ï† ?_
    apply adj_iff_of_lt H' (fun i j => tplAdj 0 (Ï† i) (Ï† j))
      (fun i j => tplAdj_symm 0 (Ï† i) (Ï† j)) (fun i => tplAdj_diag 0 (Ï† i))
    intro i j hij
    have hij_val : i.val < j.val := hij
    by_cases hi0 : i = 0
    Â· subst hi0
      have hj0 : j â‰  0 := fun h => by subst h; omega
      by_cases hj5 : j = 5
      Â· subst hj5
        have hno : Â¬ H'.Adj 0 5 := fun h => by
          have h5 := (h0_nbr 5).mp h
          change 1 â‰¤ 5 âˆ§ 5 â‰¤ 4 at h5
          omega
        dsimp only [Ï†]
        rw [if_pos rfl, if_neg hj0, if_pos rfl]
        exact iff_of_false hno (by decide)
      Â· have hjlt := j.isLt
        have hjv0 : j.val â‰  0 := fun h => hj0 (Fin.ext h)
        have hjv5 : j.val â‰  5 := fun h => hj5 (Fin.ext h)
        have h0j : H'.Adj 0 j := (h0_nbr j).mpr âŸ¨by omega, by omegaâŸ©
        dsimp only [Ï†]
        rw [if_pos rfl, if_neg hj0, if_neg hj5]
        by_cases h5j : H'.Adj 5 j
        Â· rw [if_pos h5j]; exact iff_of_true h0j (by decide)
        Â· rw [if_neg h5j]; exact iff_of_true h0j (by decide)
    Â· have hjlt := j.isLt
      have hiv0 : i.val â‰  0 := fun h => hi0 (Fin.ext h)
      have hi5 : i â‰  5 := fun h => by subst h; change 5 < j.val at hij_val; omega
      have hj0 : j â‰  0 := fun h => by subst h; change i.val < 0 at hij_val; omega
      have hi14 : 1 â‰¤ i.val âˆ§ i.val â‰¤ 4 := âŸ¨by omega, by omegaâŸ©
      by_cases hj5 : j = 5
      Â· subst hj5
        dsimp only [Ï†]
        rw [if_neg hi0, if_neg hi5, if_neg hj0, if_pos rfl]
        by_cases h5i : H'.Adj 5 i
        Â· rw [if_pos h5i]; exact iff_of_true h5i.symm (by decide)
        Â· rw [if_neg h5i]; exact iff_of_false (fun h => h5i h.symm) (by decide)
      Â· have hjv0 : j.val â‰  0 := fun h => hj0 (Fin.ext h)
        have hjv5 : j.val â‰  5 := fun h => hj5 (Fin.ext h)
        have hj14 : 1 â‰¤ j.val âˆ§ j.val â‰¤ 4 := âŸ¨by omega, by omegaâŸ©
        have hno : Â¬ H'.Adj i j :=
          htri i 0 j ((h0_nbr i).mpr hi14).symm ((h0_nbr j).mpr hj14)
        dsimp only [Ï†]
        rw [if_neg hi0, if_neg hi5, if_neg hj0, if_neg hj5]
        by_cases h5i : H'.Adj 5 i <;> by_cases h5j : H'.Adj 5 j
        Â· rw [if_pos h5i, if_pos h5j]; exact iff_of_false hno (by decide)
        Â· rw [if_pos h5i, if_neg h5j]; exact iff_of_false hno (by decide)
        Â· rw [if_neg h5i, if_pos h5j]; exact iff_of_false hno (by decide)
        Â· rw [if_neg h5i, if_neg h5j]; exact iff_of_false hno (by decide)
  | 5, _ =>
    let Ï† : Fin 6 â†’ Fin 6 := fun i => if i = 0 then 1 else 0
    refine of_template H' 0 Ï† ?_
    apply adj_iff_of_lt H' (fun i j => tplAdj 0 (Ï† i) (Ï† j))
      (fun i j => tplAdj_symm 0 (Ï† i) (Ï† j)) (fun i => tplAdj_diag 0 (Ï† i))
    intro i j hij
    have hij_val : i.val < j.val := hij
    by_cases hi0 : i = 0
    Â· subst hi0
      have hjlt := j.isLt
      have hj0 : j â‰  0 := fun h => by subst h; omega
      have hjv0 : j.val â‰  0 := fun h => hj0 (Fin.ext h)
      have h0j : H'.Adj 0 j := (h0_nbr j).mpr âŸ¨by omega, by omegaâŸ©
      dsimp only [Ï†]
      rw [if_pos rfl, if_neg hj0]
      exact iff_of_true h0j (by decide)
    Â· have hilt := i.isLt
      have hjlt := j.isLt
      have hiv0 : i.val â‰  0 := fun h => hi0 (Fin.ext h)
      have hj0 : j â‰  0 := fun h => by subst h; change i.val < 0 at hij_val; omega
      have hjv0 : j.val â‰  0 := fun h => hj0 (Fin.ext h)
      have hno : Â¬ H'.Adj i j :=
        htri i 0 j ((h0_nbr i).mpr âŸ¨by omega, by omegaâŸ©).symm ((h0_nbr j).mpr âŸ¨by omega, by omegaâŸ©)
      dsimp only [Ï†]
      rw [if_neg hi0, if_neg hj0]
      exact iff_of_false hno (by decide)

private lemma solve_fin6 (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (htri : âˆ€ a b c : Fin 6, H.Adj a b â†’ H.Adj b c â†’ Â¬ H.Adj a c) :
    âˆƒ t : Fin 3, âˆƒ f : Fin 6 â†’ Fin 16,
      (âˆ€ i j : Fin 6, H.Adj i j â†’ edgeBool t (f i) (f j) = true) âˆ§
      (âˆ€ S : Finset (Fin 6), (âˆ€ i âˆˆ S, âˆ€ j âˆˆ S, Â¬ H.Adj i j) â†’
        âˆƒ a : Fin 16, âˆ€ i âˆˆ S, edgeBool t a (f i) = true) := by
  obtain âŸ¨vâ‚€, _, hvâ‚€âŸ© := Finset.exists_max_image (Finset.univ : Finset (Fin 6))
    (fun v => (Finset.univ.filter (H.Adj v)).card) âŸ¨0, Finset.mem_univ 0âŸ©
  let Nâ‚€ : Finset (Fin 6) := Finset.univ.filter (H.Adj vâ‚€)
  let d : â„• := Nâ‚€.card
  have hvâ‚€_not_Nâ‚€ : vâ‚€ âˆ‰ Nâ‚€ := by
    simp only [Nâ‚€, Finset.mem_filter, Finset.mem_univ, true_and]
    exact H.loopless.irrefl vâ‚€
  have hNâ‚€_sub : Nâ‚€ âŠ† Finset.univ.erase vâ‚€ := fun x hx =>
    Finset.mem_erase.mpr âŸ¨fun h => hvâ‚€_not_Nâ‚€ (h â–¸ hx), Finset.mem_univ xâŸ©
  have herase_card : (Finset.univ.erase vâ‚€ : Finset (Fin 6)).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ vâ‚€), Finset.card_fin]
  have hd : d â‰¤ 5 := by
    calc d = Nâ‚€.card := rfl
      _ â‰¤ (Finset.univ.erase vâ‚€).card := Finset.card_le_card hNâ‚€_sub
      _ = 5 := herase_card
  let Râ‚€ : Finset (Fin 6) := (Finset.univ.erase vâ‚€) \ Nâ‚€
  have hRâ‚€_card : Râ‚€.card = 5 - d := by
    dsimp only [Râ‚€, d]
    rw [Finset.card_sdiff_of_subset hNâ‚€_sub, herase_card]
  let eN : {x : Fin 6 // x âˆˆ Nâ‚€} â‰ƒ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
  let eR : {x : Fin 6 // x âˆˆ Râ‚€} â‰ƒ Fin (5 - d) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRâ‚€_card])
  let toV : Fin 6 â†’ Fin 6 := fun i =>
    if h0 : i.val = 0 then vâ‚€
    else if h1 : i.val â‰¤ d then (eN.symm âŸ¨i.val - 1, by omegaâŸ©).val
    else (eR.symm âŸ¨i.val - d - 1, by omegaâŸ©).val
  have htoV_inj : Function.Injective toV := by
    intro i j hij
    dsimp only [toV] at hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    Â· exact Fin.ext (by omega)
    Â· rw [dif_pos hi0, dif_neg hj0] at hij
      by_cases hj1 : j.val â‰¤ d
      Â· rw [dif_pos hj1] at hij
        have hmem := (eN.symm âŸ¨j.val - 1, by omegaâŸ©).property
        rw [â† hij] at hmem
        exact absurd hmem hvâ‚€_not_Nâ‚€
      Â· rw [dif_neg hj1] at hij
        have hmem := (eR.symm âŸ¨j.val - d - 1, by omegaâŸ©).property
        rw [â† hij] at hmem
        exact absurd (Finset.mem_sdiff.mp hmem).1 (Finset.notMem_erase vâ‚€ Finset.univ)
    Â· rw [dif_neg hi0, dif_pos hj0] at hij
      by_cases hi1 : i.val â‰¤ d
      Â· rw [dif_pos hi1] at hij
        have hmem := (eN.symm âŸ¨i.val - 1, by omegaâŸ©).property
        rw [hij] at hmem
        exact absurd hmem hvâ‚€_not_Nâ‚€
      Â· rw [dif_neg hi1] at hij
        have hmem := (eR.symm âŸ¨i.val - d - 1, by omegaâŸ©).property
        rw [hij] at hmem
        exact absurd (Finset.mem_sdiff.mp hmem).1 (Finset.notMem_erase vâ‚€ Finset.univ)
    Â· rw [dif_neg hi0, dif_neg hj0] at hij
      by_cases hi1 : i.val â‰¤ d <;> by_cases hj1 : j.val â‰¤ d
      Â· rw [dif_pos hi1, dif_pos hj1] at hij
        have hsub : eN.symm âŸ¨i.val - 1, by omegaâŸ© = eN.symm âŸ¨j.val - 1, by omegaâŸ© :=
          Subtype.ext hij
        have hfin := eN.symm.injective hsub
        have hval : i.val - 1 = j.val - 1 := congrArg Fin.val hfin
        exact Fin.ext (by omega)
      Â· rw [dif_pos hi1, dif_neg hj1] at hij
        have h1 := (eN.symm âŸ¨i.val - 1, by omegaâŸ©).property
        have h2 := (eR.symm âŸ¨j.val - d - 1, by omegaâŸ©).property
        rw [â† hij] at h2
        exact absurd h1 (Finset.mem_sdiff.mp h2).2
      Â· rw [dif_neg hi1, dif_pos hj1] at hij
        have h1 := (eR.symm âŸ¨i.val - d - 1, by omegaâŸ©).property
        have h2 := (eN.symm âŸ¨j.val - 1, by omegaâŸ©).property
        rw [hij] at h1
        exact absurd h2 (Finset.mem_sdiff.mp h1).2
      Â· rw [dif_neg hi1, dif_neg hj1] at hij
        have hsub : eR.symm âŸ¨i.val - d - 1, by omegaâŸ© = eR.symm âŸ¨j.val - d - 1, by omegaâŸ© :=
          Subtype.ext hij
        have hfin := eR.symm.injective hsub
        have hval : i.val - d - 1 = j.val - d - 1 := congrArg Fin.val hfin
        exact Fin.ext (by omega)
  let e : Fin 6 â‰ƒ Fin 6 :=
    Equiv.ofBijective toV ((Fintype.bijective_iff_injective_and_card toV).mpr âŸ¨htoV_inj, rflâŸ©)
  let H' : SimpleGraph (Fin 6) :=
    { Adj := fun i j => H.Adj (e i) (e j)
      symm := âŸ¨fun _ _ h => h.symmâŸ©
      loopless := âŸ¨fun i h => H.loopless.irrefl (e i) hâŸ© }
  let _ : DecidableRel H'.Adj := fun i j => inferInstanceAs (Decidable (H.Adj (e i) (e j)))
  have he0 : e 0 = vâ‚€ := by
    change toV 0 = vâ‚€
    dsimp only [toV]
    rw [dif_pos Fin.val_zero]
  have h0_nbr : âˆ€ j : Fin 6, H'.Adj 0 j â†” 1 â‰¤ j.val âˆ§ j.val â‰¤ d := by
    intro j
    change H.Adj (e 0) (e j) â†” _
    rw [he0]
    change H.Adj vâ‚€ (toV j) â†” _
    dsimp only [toV]
    by_cases hj0 : j.val = 0
    Â· rw [dif_pos hj0]
      constructor
      Â· intro h; exact absurd h (H.loopless.irrefl vâ‚€)
      Â· intro h; omega
    Â· rw [dif_neg hj0]
      by_cases hj1 : j.val â‰¤ d
      Â· rw [dif_pos hj1]
        have hmem := (eN.symm âŸ¨j.val - 1, by omegaâŸ©).property
        have hadj : H.Adj vâ‚€ (eN.symm âŸ¨j.val - 1, by omegaâŸ©).val :=
          (Finset.mem_filter.mp hmem).2
        exact âŸ¨fun _ => âŸ¨by omega, hj1âŸ©, fun _ => hadjâŸ©
      Â· rw [dif_neg hj1]
        have hmem := (eR.symm âŸ¨j.val - d - 1, by omegaâŸ©).property
        have hnotN : (eR.symm âŸ¨j.val - d - 1, by omegaâŸ©).val âˆ‰ Nâ‚€ := (Finset.mem_sdiff.mp hmem).2
        have hnadj : Â¬ H.Adj vâ‚€ (eR.symm âŸ¨j.val - d - 1, by omegaâŸ©).val := fun h =>
          hnotN (Finset.mem_filter.mpr âŸ¨Finset.mem_univ _, hâŸ©)
        exact âŸ¨fun h => absurd h hnadj, fun h => by omegaâŸ©
  have hdeg : âˆ€ u : Fin 6, (Finset.univ.filter (H'.Adj u)).card â‰¤ d := by
    intro u
    have hmap : (Finset.univ.filter (H'.Adj u)).image e = Finset.univ.filter (H.Adj (e u)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      Â· rintro âŸ¨y, hy, rflâŸ©; exact hy
      Â· intro hx; exact âŸ¨e.symm x, by simpa [H'] using hx, e.apply_symm_apply xâŸ©
    rw [â† Finset.card_image_of_injective _ e.injective, hmap]
    exact hvâ‚€ (e u) (Finset.mem_univ (e u))
  have htri' : âˆ€ a b c : Fin 6, H'.Adj a b â†’ H'.Adj b c â†’ Â¬ H'.Adj a c :=
    fun a b c hab hbc hac => htri (e a) (e b) (e c) hab hbc hac
  obtain âŸ¨t, f', hf'_edge, hf'_indâŸ© := solve_norm H' htri' d hd h0_nbr hdeg
  refine âŸ¨t, fun v => f' (e.symm v), ?_, ?_âŸ©
  Â· intro i j hij
    apply hf'_edge (e.symm i) (e.symm j)
    change H.Adj (e (e.symm i)) (e (e.symm j))
    simpa using hij
  Â· intro S hS
    let S' : Finset (Fin 6) := S.image e.symm
    have hS' : âˆ€ i âˆˆ S', âˆ€ j âˆˆ S', Â¬ H'.Adj i j := by
      intro i hi j hj hij
      rcases Finset.mem_image.mp hi with âŸ¨x, hxS, rflâŸ©
      rcases Finset.mem_image.mp hj with âŸ¨y, hyS, rflâŸ©
      change H.Adj (e (e.symm x)) (e (e.symm y)) at hij
      rw [e.apply_symm_apply, e.apply_symm_apply] at hij
      exact hS x hxS y hyS hij
    obtain âŸ¨a, haâŸ© := hf'_ind S' hS'
    exact âŸ¨a, fun x hxS => ha (e.symm x) (Finset.mem_image_of_mem e.symm hxS)âŸ©

private lemma solve_H1 : OMA.R_Erdos128_erdos_128_R8_H2_R1.H1 := by
  intro V X _ _ _ G _ hG hcard r
  have hcard' : Fintype.card X â‰¤ 6 := by
    simpa [Nat.card_eq_fintype_card] using hcard
  let eX : X â‰ƒ Fin (Fintype.card X) := Fintype.equivFinOfCardEq rfl
  let Î¹ : X â†’ Fin 6 := fun x => Fin.castLE hcard' (eX x)
  let back : Fin 6 â†’ Option X := fun i =>
    if h : i.val < Fintype.card X then some (eX.symm âŸ¨i.val, hâŸ©) else none
  have hback_Î¹ : âˆ€ x : X, back (Î¹ x) = some x := by
    intro x
    have hlt : (Î¹ x).val < Fintype.card X := (eX x).isLt
    dsimp only [back]
    rw [dif_pos hlt]
    congr 1
    change eX.symm (eX x) = x
    exact eX.symm_apply_apply x
  let adj6 : Fin 6 â†’ Fin 6 â†’ Prop := fun i j =>
    match back i, back j with
    | some x, some y => G.Adj (r x) (r y)
    | _, _ => False
  let H : SimpleGraph (Fin 6) :=
    { Adj := adj6
      symm := âŸ¨fun i j h => by
        dsimp only [adj6] at h âŠ¢
        rcases hi : back i with _ | xi <;> rcases hj : back j with _ | xj
        Â· simp [hi, hj] at h
        Â· simp [hi, hj] at h
        Â· simp [hi, hj] at h
        Â· simp only [hi, hj] at h âŠ¢; exact h.symmâŸ©
      loopless := âŸ¨fun i h => by
        dsimp only [adj6] at h
        rcases hi : back i with _ | xi
        Â· simp [hi] at h
        Â· simp only [hi] at h; exact G.loopless.irrefl (r xi) hâŸ© }
  let _ : DecidableRel H.Adj := fun i j => by
    change Decidable (match back i, back j with | some x, some y => G.Adj (r x) (r y) | _, _ => False)
    cases back i <;> cases back j <;> infer_instance
  have htri : âˆ€ a b c : Fin 6, H.Adj a b â†’ H.Adj b c â†’ Â¬ H.Adj a c := by
    intro a b c hab hbc hac
    change adj6 a b at hab; change adj6 b c at hbc; change adj6 a c at hac
    dsimp only [adj6] at hab hbc hac
    rcases ha : back a with _ | xa; Â· simp [ha] at hab
    rcases hb : back b with _ | xb; Â· simp [ha, hb] at hab
    rcases hc : back c with _ | xc; Â· simp [hb, hc] at hbc
    simp only [ha, hb, hc] at hab hbc hac
    exact hG {r xa, r xb, r xc} (SimpleGraph.is3Clique_triple_iff.mpr âŸ¨hab, hac, hbcâŸ©)
  obtain âŸ¨t, f6, hf6_edge, hf6_indâŸ© := solve_fin6 H htri
  refine âŸ¨t, fun x => f6 (Î¹ x), ?_, ?_âŸ©
  Â· intro x y hxy
    have hH : H.Adj (Î¹ x) (Î¹ y) := by
      change adj6 (Î¹ x) (Î¹ y)
      dsimp only [adj6]
      rw [hback_Î¹ x, hback_Î¹ y]
      exact hxy
    exact hf6_edge (Î¹ x) (Î¹ y) hH
  Â· intro v
    let inS : Fin 6 â†’ Bool := fun i =>
      match back i with
      | some x => decide (G.Adj v (r x))
      | none => false
    let S : Finset (Fin 6) := Finset.univ.filter (fun i => inS i = true)
    have hS : âˆ€ i âˆˆ S, âˆ€ j âˆˆ S, Â¬ H.Adj i j := by
      intro i hi j hj hij
      have hi' : inS i = true := (Finset.mem_filter.mp hi).2
      have hj' : inS j = true := (Finset.mem_filter.mp hj).2
      dsimp only [inS] at hi' hj'
      rcases hbi : back i with _ | xi; Â· simp [hbi] at hi'
      rcases hbj : back j with _ | xj; Â· simp [hbj] at hj'
      simp only [hbi] at hi'; simp only [hbj] at hj'
      have hvi : G.Adj v (r xi) := of_decide_eq_true hi'
      have hvj : G.Adj v (r xj) := of_decide_eq_true hj'
      change adj6 i j at hij
      dsimp only [adj6] at hij
      rw [hbi, hbj] at hij
      exact hG {v, r xi, r xj} (SimpleGraph.is3Clique_triple_iff.mpr âŸ¨hvi, hvj, hijâŸ©)
    obtain âŸ¨a, haâŸ© := hf6_ind S hS
    refine âŸ¨a, fun x hvx => ?_âŸ©
    apply ha (Î¹ x)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, inS, hback_Î¹ x]
    exact decide_eq_true hvx

end Erdos128R8H2R1H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R8_H2_R1.H1 :=
  Erdos128R8H2R1H1.solve_H1
