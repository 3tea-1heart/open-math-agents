import OMAStatements.S_arxiv_2610_17884
-- Earlier partial proof by: claude-opus-5-6
open OMA.S_arxiv_2610_17884
namespace C25
open Finset SimpleGraph

/-- Masks use bit v for vertex v. The six centre pairs are
(0,1), (4,5), (8,9), (12,13), (16,17), (20,21). -/
def centre (i : Fin 12) : Fin 26 := ⟨4*(i.val/2) + i.val%2, by omega⟩

def assigned (i : Fin 12) : List ℕ :=
  match i.val with
  | 0 => [8930440, 8931400, 8931464]
  | 1 => [17056904, 17057928, 17319048, 17320008, 17320072, 20990024]
  | 2 => [4736068, 4752452, 8930372]
  | 3 => [4736132, 4752516]
  | 4 => [4737092, 4752456, 4753476, 21252160, 21266500]
  | 5 => [4737156, 4753480, 4753540]
  | 6 => [4752520, 8947848, 17073288, 17335432]
  | 7 => [4753544, 17336452, 17336456]
  | 8 => [8668228, 8668232, 8668292, 8669252]
  | 9 => [8930376]
  | 10 => [4473988, 4473992, 4474948, 4474952, 4475016, 4490312, 4491332, 4491336, 4491400, 8669316, 8684612, 8684616, 8684676, 8684680, 8685636, 8685700, 8946824, 17057924, 21250116]
  | _ => [8668296, 8669256, 8669320, 8685640, 8685704, 8930436, 8931396, 8931460, 8946756, 8946760, 8946820, 8947780, 8947784, 8947844]

def cores : List ℕ := [4456516, 4490372, 16794692, 17055744, 17072136, 17319044, 17335364, 17335428, 17336388, 20972680, 20973640, 20973696, 20987972, 20988992, 21005384]


def meetAll (r : ℕ) (L : List ℕ) : Bool := L.all fun s => (r &&& s) != 0

def extra (r : ℕ) : Bool := cores.any fun s => (r &&& s) == s

def nbr (i : Fin 12) : ℕ :=
  if i.val = 0 then 24 else
  if i.val % 2 = 0 then (centre i).val-1 else (centre i).val+1

def free (r : ℕ) (i : Fin 12) : Bool :=
  !(r.testBit (nbr i)) && !(meetAll r (assigned i))

def capacity (r : ℕ) : ℕ :=
  ((free r 0 || free r 1).toNat) +
  ((free r 2 || free r 3).toNat) +
  ((free r 4 || free r 5).toNat) +
  ((free r 6 || free r 7).toNat) +
  ((free r 8 || free r 9).toNat) +
  ((free r 10 || free r 11).toNat)

def offers (r : ℕ) : Bool := (List.finRange 12).any fun i => (assigned i).contains r

def OK (r c : ℕ) : Bool :=
  (r.testBit 23 && r.testBit 24) ||
  ((decide (c + capacity r < 7) || extra r) &&
    (c != 6 || meetAll r cores || offers r))

def scan (is : List ℕ) (r c : ℕ) : Bool :=
  match is with
  | [] => OK r c && OK (r ||| 16777216) (c+1)
  | i :: js => scan js r c && scan js (r ||| i) (c+1) && scan js (r ||| (2*i)) (c+1)

set_option maxHeartbeats 2000000 in
theorem core_check : cores.all (fun s => meetAll s cores) = true := by decide +kernel

/-- A cycle on 0 through 24, with 25 isolated. -/
abbrev edge (i j : Fin 26) : Prop :=
  i.val < 25 ∧ j.val < 25 ∧
    (i.val+1 = j.val ∨ j.val+1 = i.val ∨
      (i.val = 0 ∧ j.val = 24) ∨ (i.val = 24 ∧ j.val = 0))

def G : SimpleGraph (Fin 26) where
  Adj := edge
  symm := ⟨by intro i j h; unfold edge at *; omega⟩
  loopless := ⟨by intro i h; unfold edge at h; omega⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (edge i j))

abbrev liftV (i : Fin 25) : Fin 26 := i.castSucc

set_option maxHeartbeats 3000000 in
lemma adj_cycle : ∀ i j : Fin 25, G.Adj (liftV i) (liftV j) ↔
    (cycleGraph 25).Adj i j := by decide +kernel

lemma ident (u v : Fin 26) (h : G.Reachable u v) : u.val < 25 ↔ v.val < 25 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons h _ ih =>
    rw [← ih]
    exact iff_of_true h.1 h.2.1

theorem shape (C : G.ConnectedComponent) :
    (∃ m : ℕ, 0 < m ∧ Nonempty (C.toSimpleGraph ≃g pathGraph m)) ∨
    (∃ m : ℕ, 4*7-3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g cycleGraph m)) := by
  obtain ⟨v⟩ := C.connected_toSimpleGraph.nonempty
  have all (x : C) : v.val.val < 25 ↔ x.val.val < 25 :=
    ident v.val x.val (ConnectedComponent.exact (v.property.trans x.property.symm))
  by_cases hv : v.val.val < 25
  · let a : Fin 25 := ⟨v.val.val, hv⟩
    have mem (i : Fin 25) : liftV i ∈ C.supp := by
      have r : G.Reachable (liftV i) (liftV a) :=
        (cycleGraph_preconnected i a).map (⟨liftV, fun {i j} h => (adj_cycle i j).mpr h⟩ :
          cycleGraph 25 →g G)
      exact (ConnectedComponent.sound r).trans v.property
    let e : Fin 25 ≃ C :=
      { toFun := fun i => ⟨liftV i, mem i⟩
        invFun := fun x => ⟨x.val.val, (all x).mp hv⟩
        left_inv := fun i => rfl
        right_inv := fun x => rfl }
    let g : cycleGraph 25 ≃g C.toSimpleGraph := ⟨e, fun {i j} => adj_cycle i j⟩
    exact Or.inr ⟨25, by decide, ⟨g.symm⟩⟩
  · have uniq (x : C) : x = v := by
      apply Subtype.ext
      apply Fin.ext
      have := all x
      omega
    let e : C ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => v
        left_inv := fun x => (uniq x).symm
        right_inv := fun _ => Subsingleton.elim _ _ }
    refine Or.inl ⟨1, by decide, ⟨⟨e, ?_⟩⟩⟩
    intro i j
    rw [uniq i, uniq j]
    simp

abbrev St := StableSets G 7

lemma avoid (U : St) (a b : Fin 26) (he : G.Adj a b) (ha : a ∈ U.val) : b ∉ U.val :=
  fun hb => U.2.2 ha hb he.ne he

lemma joinScan (i : ℕ) (js : List ℕ) (r c : ℕ)
    (h0 : scan js r c = true)
    (h1 : scan js (r ||| i) (c+1) = true)
    (h2 : scan js (r ||| (2*i)) (c+1) = true) :
    scan (i::js) r c = true := by
  rw [scan, h0, h1, h2]
  rfl

set_option maxHeartbeats 2000000 in
theorem checked0000 : scan [262144, 4194304] 0 0 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0001 : scan [262144, 4194304] 16384 1 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0002 : scan [262144, 4194304] 32768 1 = true := by decide +kernel

theorem checked000 : scan [16384, 262144, 4194304] 0 0 = true :=
  joinScan 16384 [262144, 4194304] 0 0 checked0000 checked0001 checked0002

set_option maxHeartbeats 2000000 in
theorem checked0010 : scan [262144, 4194304] 1024 1 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0011 : scan [262144, 4194304] 17408 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0012 : scan [262144, 4194304] 33792 2 = true := by decide +kernel

theorem checked001 : scan [16384, 262144, 4194304] 1024 1 = true :=
  joinScan 16384 [262144, 4194304] 1024 1 checked0010 checked0011 checked0012

set_option maxHeartbeats 2000000 in
theorem checked0020 : scan [262144, 4194304] 2048 1 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0021 : scan [262144, 4194304] 18432 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0022 : scan [262144, 4194304] 34816 2 = true := by decide +kernel

theorem checked002 : scan [16384, 262144, 4194304] 2048 1 = true :=
  joinScan 16384 [262144, 4194304] 2048 1 checked0020 checked0021 checked0022

theorem checked00 : scan [1024, 16384, 262144, 4194304] 0 0 = true :=
  joinScan 1024 [16384, 262144, 4194304] 0 0 checked000 checked001 checked002

set_option maxHeartbeats 2000000 in
theorem checked0100 : scan [262144, 4194304] 64 1 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0101 : scan [262144, 4194304] 16448 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0102 : scan [262144, 4194304] 32832 2 = true := by decide +kernel

theorem checked010 : scan [16384, 262144, 4194304] 64 1 = true :=
  joinScan 16384 [262144, 4194304] 64 1 checked0100 checked0101 checked0102

set_option maxHeartbeats 2000000 in
theorem checked0110 : scan [262144, 4194304] 1088 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0111 : scan [262144, 4194304] 17472 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0112 : scan [262144, 4194304] 33856 3 = true := by decide +kernel

theorem checked011 : scan [16384, 262144, 4194304] 1088 2 = true :=
  joinScan 16384 [262144, 4194304] 1088 2 checked0110 checked0111 checked0112

set_option maxHeartbeats 2000000 in
theorem checked0120 : scan [262144, 4194304] 2112 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0121 : scan [262144, 4194304] 18496 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0122 : scan [262144, 4194304] 34880 3 = true := by decide +kernel

theorem checked012 : scan [16384, 262144, 4194304] 2112 2 = true :=
  joinScan 16384 [262144, 4194304] 2112 2 checked0120 checked0121 checked0122

theorem checked01 : scan [1024, 16384, 262144, 4194304] 64 1 = true :=
  joinScan 1024 [16384, 262144, 4194304] 64 1 checked010 checked011 checked012

set_option maxHeartbeats 2000000 in
theorem checked0200 : scan [262144, 4194304] 128 1 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0201 : scan [262144, 4194304] 16512 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0202 : scan [262144, 4194304] 32896 2 = true := by decide +kernel

theorem checked020 : scan [16384, 262144, 4194304] 128 1 = true :=
  joinScan 16384 [262144, 4194304] 128 1 checked0200 checked0201 checked0202

set_option maxHeartbeats 2000000 in
theorem checked0210 : scan [262144, 4194304] 1152 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0211 : scan [262144, 4194304] 17536 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0212 : scan [262144, 4194304] 33920 3 = true := by decide +kernel

theorem checked021 : scan [16384, 262144, 4194304] 1152 2 = true :=
  joinScan 16384 [262144, 4194304] 1152 2 checked0210 checked0211 checked0212

set_option maxHeartbeats 2000000 in
theorem checked0220 : scan [262144, 4194304] 2176 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0221 : scan [262144, 4194304] 18560 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked0222 : scan [262144, 4194304] 34944 3 = true := by decide +kernel

theorem checked022 : scan [16384, 262144, 4194304] 2176 2 = true :=
  joinScan 16384 [262144, 4194304] 2176 2 checked0220 checked0221 checked0222

theorem checked02 : scan [1024, 16384, 262144, 4194304] 128 1 = true :=
  joinScan 1024 [16384, 262144, 4194304] 128 1 checked020 checked021 checked022

theorem checked0 : scan [64, 1024, 16384, 262144, 4194304] 0 0 = true :=
  joinScan 64 [1024, 16384, 262144, 4194304] 0 0 checked00 checked01 checked02

set_option maxHeartbeats 2000000 in
theorem checked1000 : scan [262144, 4194304] 4 1 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1001 : scan [262144, 4194304] 16388 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1002 : scan [262144, 4194304] 32772 2 = true := by decide +kernel

theorem checked100 : scan [16384, 262144, 4194304] 4 1 = true :=
  joinScan 16384 [262144, 4194304] 4 1 checked1000 checked1001 checked1002

set_option maxHeartbeats 2000000 in
theorem checked1010 : scan [262144, 4194304] 1028 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1011 : scan [262144, 4194304] 17412 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1012 : scan [262144, 4194304] 33796 3 = true := by decide +kernel

theorem checked101 : scan [16384, 262144, 4194304] 1028 2 = true :=
  joinScan 16384 [262144, 4194304] 1028 2 checked1010 checked1011 checked1012

set_option maxHeartbeats 2000000 in
theorem checked1020 : scan [262144, 4194304] 2052 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1021 : scan [262144, 4194304] 18436 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1022 : scan [262144, 4194304] 34820 3 = true := by decide +kernel

theorem checked102 : scan [16384, 262144, 4194304] 2052 2 = true :=
  joinScan 16384 [262144, 4194304] 2052 2 checked1020 checked1021 checked1022

theorem checked10 : scan [1024, 16384, 262144, 4194304] 4 1 = true :=
  joinScan 1024 [16384, 262144, 4194304] 4 1 checked100 checked101 checked102

set_option maxHeartbeats 2000000 in
theorem checked1100 : scan [262144, 4194304] 68 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1101 : scan [262144, 4194304] 16452 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1102 : scan [262144, 4194304] 32836 3 = true := by decide +kernel

theorem checked110 : scan [16384, 262144, 4194304] 68 2 = true :=
  joinScan 16384 [262144, 4194304] 68 2 checked1100 checked1101 checked1102

set_option maxHeartbeats 2000000 in
theorem checked1110 : scan [262144, 4194304] 1092 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1111 : scan [262144, 4194304] 17476 4 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1112 : scan [262144, 4194304] 33860 4 = true := by decide +kernel

theorem checked111 : scan [16384, 262144, 4194304] 1092 3 = true :=
  joinScan 16384 [262144, 4194304] 1092 3 checked1110 checked1111 checked1112

set_option maxHeartbeats 2000000 in
theorem checked1120 : scan [262144, 4194304] 2116 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1121 : scan [262144, 4194304] 18500 4 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1122 : scan [262144, 4194304] 34884 4 = true := by decide +kernel

theorem checked112 : scan [16384, 262144, 4194304] 2116 3 = true :=
  joinScan 16384 [262144, 4194304] 2116 3 checked1120 checked1121 checked1122

theorem checked11 : scan [1024, 16384, 262144, 4194304] 68 2 = true :=
  joinScan 1024 [16384, 262144, 4194304] 68 2 checked110 checked111 checked112

set_option maxHeartbeats 2000000 in
theorem checked1200 : scan [262144, 4194304] 132 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1201 : scan [262144, 4194304] 16516 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1202 : scan [262144, 4194304] 32900 3 = true := by decide +kernel

theorem checked120 : scan [16384, 262144, 4194304] 132 2 = true :=
  joinScan 16384 [262144, 4194304] 132 2 checked1200 checked1201 checked1202

set_option maxHeartbeats 2000000 in
theorem checked1210 : scan [262144, 4194304] 1156 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1211 : scan [262144, 4194304] 17540 4 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1212 : scan [262144, 4194304] 33924 4 = true := by decide +kernel

theorem checked121 : scan [16384, 262144, 4194304] 1156 3 = true :=
  joinScan 16384 [262144, 4194304] 1156 3 checked1210 checked1211 checked1212

set_option maxHeartbeats 2000000 in
theorem checked1220 : scan [262144, 4194304] 2180 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1221 : scan [262144, 4194304] 18564 4 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked1222 : scan [262144, 4194304] 34948 4 = true := by decide +kernel

theorem checked122 : scan [16384, 262144, 4194304] 2180 3 = true :=
  joinScan 16384 [262144, 4194304] 2180 3 checked1220 checked1221 checked1222

theorem checked12 : scan [1024, 16384, 262144, 4194304] 132 2 = true :=
  joinScan 1024 [16384, 262144, 4194304] 132 2 checked120 checked121 checked122

theorem checked1 : scan [64, 1024, 16384, 262144, 4194304] 4 1 = true :=
  joinScan 64 [1024, 16384, 262144, 4194304] 4 1 checked10 checked11 checked12

set_option maxHeartbeats 2000000 in
theorem checked2000 : scan [262144, 4194304] 8 1 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2001 : scan [262144, 4194304] 16392 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2002 : scan [262144, 4194304] 32776 2 = true := by decide +kernel

theorem checked200 : scan [16384, 262144, 4194304] 8 1 = true :=
  joinScan 16384 [262144, 4194304] 8 1 checked2000 checked2001 checked2002

set_option maxHeartbeats 2000000 in
theorem checked2010 : scan [262144, 4194304] 1032 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2011 : scan [262144, 4194304] 17416 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2012 : scan [262144, 4194304] 33800 3 = true := by decide +kernel

theorem checked201 : scan [16384, 262144, 4194304] 1032 2 = true :=
  joinScan 16384 [262144, 4194304] 1032 2 checked2010 checked2011 checked2012

set_option maxHeartbeats 2000000 in
theorem checked2020 : scan [262144, 4194304] 2056 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2021 : scan [262144, 4194304] 18440 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2022 : scan [262144, 4194304] 34824 3 = true := by decide +kernel

theorem checked202 : scan [16384, 262144, 4194304] 2056 2 = true :=
  joinScan 16384 [262144, 4194304] 2056 2 checked2020 checked2021 checked2022

theorem checked20 : scan [1024, 16384, 262144, 4194304] 8 1 = true :=
  joinScan 1024 [16384, 262144, 4194304] 8 1 checked200 checked201 checked202

set_option maxHeartbeats 2000000 in
theorem checked2100 : scan [262144, 4194304] 72 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2101 : scan [262144, 4194304] 16456 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2102 : scan [262144, 4194304] 32840 3 = true := by decide +kernel

theorem checked210 : scan [16384, 262144, 4194304] 72 2 = true :=
  joinScan 16384 [262144, 4194304] 72 2 checked2100 checked2101 checked2102

set_option maxHeartbeats 2000000 in
theorem checked2110 : scan [262144, 4194304] 1096 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2111 : scan [262144, 4194304] 17480 4 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2112 : scan [262144, 4194304] 33864 4 = true := by decide +kernel

theorem checked211 : scan [16384, 262144, 4194304] 1096 3 = true :=
  joinScan 16384 [262144, 4194304] 1096 3 checked2110 checked2111 checked2112

set_option maxHeartbeats 2000000 in
theorem checked2120 : scan [262144, 4194304] 2120 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2121 : scan [262144, 4194304] 18504 4 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2122 : scan [262144, 4194304] 34888 4 = true := by decide +kernel

theorem checked212 : scan [16384, 262144, 4194304] 2120 3 = true :=
  joinScan 16384 [262144, 4194304] 2120 3 checked2120 checked2121 checked2122

theorem checked21 : scan [1024, 16384, 262144, 4194304] 72 2 = true :=
  joinScan 1024 [16384, 262144, 4194304] 72 2 checked210 checked211 checked212

set_option maxHeartbeats 2000000 in
theorem checked2200 : scan [262144, 4194304] 136 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2201 : scan [262144, 4194304] 16520 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2202 : scan [262144, 4194304] 32904 3 = true := by decide +kernel

theorem checked220 : scan [16384, 262144, 4194304] 136 2 = true :=
  joinScan 16384 [262144, 4194304] 136 2 checked2200 checked2201 checked2202

set_option maxHeartbeats 2000000 in
theorem checked2210 : scan [262144, 4194304] 1160 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2211 : scan [262144, 4194304] 17544 4 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2212 : scan [262144, 4194304] 33928 4 = true := by decide +kernel

theorem checked221 : scan [16384, 262144, 4194304] 1160 3 = true :=
  joinScan 16384 [262144, 4194304] 1160 3 checked2210 checked2211 checked2212

set_option maxHeartbeats 2000000 in
theorem checked2220 : scan [262144, 4194304] 2184 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2221 : scan [262144, 4194304] 18568 4 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked2222 : scan [262144, 4194304] 34952 4 = true := by decide +kernel

theorem checked222 : scan [16384, 262144, 4194304] 2184 3 = true :=
  joinScan 16384 [262144, 4194304] 2184 3 checked2220 checked2221 checked2222

theorem checked22 : scan [1024, 16384, 262144, 4194304] 136 2 = true :=
  joinScan 1024 [16384, 262144, 4194304] 136 2 checked220 checked221 checked222

theorem checked2 : scan [64, 1024, 16384, 262144, 4194304] 8 1 = true :=
  joinScan 64 [1024, 16384, 262144, 4194304] 8 1 checked20 checked21 checked22

theorem checked : scan [4, 64, 1024, 16384, 262144, 4194304] 0 0 = true :=
  joinScan 4 [64, 1024, 16384, 262144, 4194304] 0 0 checked0 checked1 checked2

/-- Every set bit in r corresponds to a vertex of U. -/
def Inside (U : St) (r : ℕ) : Prop :=
  ∀ j, r.testBit j = true → ∃ x ∈ U.val, x.val = j

lemma in_zero (U : St) : Inside U 0 := by
  intro j h
  simp at h

lemma in_add {U : St} {r : ℕ} (hr : Inside U r) {a : Fin 26} (ha : a ∈ U.val) :
    Inside U (r ||| 2^a.val) := by
  intro j hj
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hj
  rcases hj with h | h
  · exact hr j h
  · exact ⟨a, ha, of_decide_eq_true h⟩

lemma in_get {U : St} {r : ℕ} (hr : Inside U r) (a : Fin 26)
    (ha : r.testBit a.val = true) : a ∈ U.val := by
  obtain ⟨b, hb, he⟩ := hr _ ha
  exact Fin.ext he ▸ hb

lemma in_core {U : St} {r s : ℕ} (hr : Inside U r) (hs : r &&& s = s) :
    Inside U s := by
  intro j hj
  apply hr
  have h := congrArg (fun x : ℕ => x.testBit j) hs
  simp only [Nat.testBit_and, hj, Bool.and_true] at h
  exact h

lemma hit {U V : St} {r s : ℕ} (hr : Inside U r) (hs : Inside V s) (hne : r &&& s ≠ 0) :
    ¬ Disjoint U.val V.val := by
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and, Bool.and_eq_true] at hj
  obtain ⟨x, hx, he⟩ := hr _ hj.1
  obtain ⟨y, hy, hf⟩ := hs _ hj.2
  have hxy : x = y := Fin.ext (he.trans hf.symm)
  exact fun hd => disjoint_left.mp hd hx (hxy.symm ▸ hy)

lemma hit_list {U V : St} {r s : ℕ} {L : List ℕ} (hr : Inside U r) (hs : Inside V s)
    (h : meetAll r L = true) (hmem : s ∈ L) : ¬ Disjoint U.val V.val := by
  have a := List.all_eq_true.mp h s hmem
  exact hit hr hs (by simpa using a)

def w (U : St) (a : Fin 26) : ℕ := if a ∈ U.val then 1 else 0

lemma scan_step {U : St} (a b : Fin 26) (hab : G.Adj a b) (v : ℕ)
    (ha : 2^a.val = v) (hb : 2^b.val = 2*v)
    {r c : ℕ} {js : List ℕ} (hr : Inside U r) (hs : scan (v :: js) r c = true) :
    ∃ r', Inside U r' ∧ scan js r' (c + (w U a + w U b)) = true := by
  rw [scan, Bool.and_eq_true, Bool.and_eq_true] at hs
  by_cases h : a ∈ U.val
  · refine ⟨r ||| 2^a.val, in_add hr h, ?_⟩
    simpa [w, h, avoid U a b hab h, ha] using hs.1.2
  by_cases h' : b ∈ U.val
  · refine ⟨r ||| 2^b.val, in_add hr h', ?_⟩
    simpa [w, h, h', hb] using hs.2
  · exact ⟨r, hr, by simpa [w, h, h'] using hs.1.1⟩

def ys (U : St) : ℕ :=
  0 + (w U 2 + w U 3) + (w U 6 + w U 7) + (w U 10 + w U 11) +
    (w U 14 + w U 15) + (w U 18 + w U 19) + (w U 22 + w U 23) + w U 24

def xs (U : St) : ℕ :=
  (w U 0 + w U 1) + (w U 4 + w U 5) + (w U 8 + w U 9) +
    (w U 12 + w U 13) + (w U 16 + w U 17) + (w U 20 + w U 21)

set_option maxHeartbeats 800000 in
lemma seven (U : St) : ys U + xs U + w U 25 = 7 := by
  have hh : (∑ i : Fin 26, w U i) = 7 := by simp [w, U.property.1]
  have hv : (∑ i : Fin 26, w U i) =
    w U 0 + (w U 1 + (w U 2 + (w U 3 + (w U 4 + (w U 5 + (w U 6 + (w U 7 +
    (w U 8 + (w U 9 + (w U 10 + (w U 11 + (w U 12 + (w U 13 + (w U 14 + (w U 15 +
    (w U 16 + (w U 17 + (w U 18 + (w U 19 + (w U 20 + (w U 21 + (w U 22 +
    (w U 23 + (w U 24 + (w U 25 + 0))))))))))))))))))))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    rfl
  rw [← hh, hv]
  unfold ys xs
  omega

lemma find_mask (U : St) :
    ∃ r, Inside U r ∧ OK r (ys U) = true := by
  obtain ⟨r1, h1, s1⟩ := scan_step 2 3 (by decide) 4 rfl rfl (in_zero U) checked
  obtain ⟨r2, h2, s2⟩ := scan_step 6 7 (by decide) 64 rfl rfl h1 s1
  obtain ⟨r3, h3, s3⟩ := scan_step 10 11 (by decide) 1024 rfl rfl h2 s2
  obtain ⟨r4, h4, s4⟩ := scan_step 14 15 (by decide) 16384 rfl rfl h3 s3
  obtain ⟨r5, h5, s5⟩ := scan_step 18 19 (by decide) 262144 rfl rfl h4 s4
  obtain ⟨r6, h6, s6⟩ := scan_step 22 23 (by decide) 4194304 rfl rfl h5 s5
  rw [scan, Bool.and_eq_true] at s6
  by_cases h : (24 : Fin 26) ∈ U.val
  · refine ⟨_, in_add h6 h, ?_⟩
    unfold ys
    rw [show w U 24 = 1 by simp [w, h]]
    exact s6.2
  · refine ⟨_, h6, ?_⟩
    unfold ys
    rw [show w U 24 = 0 by simp [w, h], Nat.add_zero]
    exact s6.1

/-- Each of the twelve centre classes combines sets through the
centre and sets through 25 with an assigned mask. -/
def AtCentre (U : St) (i : Fin 12) : Prop :=
  (centre i ∈ U.val ∧ ((25 : Fin 26) ∈ U.val ∨
    ∃ r, Inside U r ∧ meetAll r (assigned i) = true)) ∨
  ((25 : Fin 26) ∈ U.val ∧ ∃ s ∈ assigned i, Inside U s)

/-- The thirteenth class uses the fifteen intersecting cores. -/
def Last (U : St) : Prop :=
  (∃ s ∈ cores, Inside U s) ∨
  ((25 : Fin 26) ∈ U.val ∧ ∃ r, Inside U r ∧ meetAll r cores = true)

def family (i : Option (Fin 12)) (U : St) : Prop :=
  match i with
  | some j => AtCentre U j
  | none => Last U

lemma neighbour_fact : ∀ i : Fin 12, ∀ x : Fin 26, x.val = nbr i → G.Adj (centre i) x := by
  decide +kernel

lemma slot_le (U : St) (f : Fin 12 → Bool)
    (h : ∀ i, centre i ∈ U.val → f i = true)
    (i j : Fin 12) (ha : G.Adj (centre i) (centre j)) :
    w U (centre i) + w U (centre j) ≤ (f i || f j).toNat := by
  by_cases hi : centre i ∈ U.val
  · simp [w, hi, avoid U _ _ ha hi, h i hi]
  by_cases hj : centre j ∈ U.val
  · simp [w, hi, hj, h j hj]
  · simp [w, hi, hj]

lemma slots_le (U : St) (f : Fin 12 → Bool)
    (h : ∀ i, centre i ∈ U.val → f i = true) :
    xs U ≤ (f 0 || f 1).toNat + (f 2 || f 3).toNat + (f 4 || f 5).toNat +
      (f 6 || f 7).toNat + (f 8 || f 9).toNat + (f 10 || f 11).toNat := by
  have b := slot_le U f h 0 1 (by decide)
  have c := Nat.add_le_add b (slot_le U f h 2 3 (by decide))
  have d := Nat.add_le_add c (slot_le U f h 4 5 (by decide))
  have e := Nat.add_le_add d (slot_le U f h 6 7 (by decide))
  have g := Nat.add_le_add e (slot_le U f h 8 9 (by decide))
  exact Nat.add_le_add g (slot_le U f h 10 11 (by decide))

lemma covered (U : St) : ∃ i, family i U := by
  obtain ⟨r, hr, hok⟩ := find_mask U
  have bad : ¬ (r.testBit 23 && r.testBit 24) = true := by
    intro h
    rw [Bool.and_eq_true] at h
    exact avoid U 23 24 (by decide) (in_get hr 23 h.1) (in_get hr 24 h.2)
  rw [OK, Bool.or_eq_true] at hok
  have hp := hok.resolve_left bad
  rw [Bool.and_eq_true] at hp
  have h7 := seven U
  by_cases ex : ∃ i, AtCentre U i
  · obtain ⟨i, hi⟩ := ex
    exact ⟨some i, hi⟩
  refine ⟨none, ?_⟩
  change Last U
  by_cases hz : (25 : Fin 26) ∈ U.val
  · have no (i : Fin 12) (hx : centre i ∈ U.val) : false = true :=
      False.elim (ex ⟨i, Or.inl ⟨hx, Or.inl hz⟩⟩)
    have hx : xs U ≤ 0 := slots_le U (fun _ => false) no
    have hw : w U 25 = 1 := if_pos hz
    have hy : ys U = 6 := by omega
    have h2 := hp.2
    rw [hy] at h2
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true] at h2
    rcases h2 with hm | ho
    · exact Or.inr ⟨hz, r, hr, hm⟩
    · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp ho
      exact False.elim (ex ⟨i, Or.inr ⟨hz, r, by simpa using hi, hr⟩⟩)
  · have avail (i : Fin 12) (hx : centre i ∈ U.val) : free r i = true := by
      have h1 : ¬ r.testBit (nbr i) = true := by
        intro he
        obtain ⟨x, hx', heq⟩ := hr _ he
        exact avoid U _ _ (neighbour_fact i x heq) hx hx'
      have h2 : ¬ meetAll r (assigned i) = true :=
        fun he => ex ⟨i, Or.inl ⟨hx, Or.inr ⟨r, hr, he⟩⟩⟩
      simp [free, Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2]
    have hx : xs U ≤ capacity r := slots_le U (free r) avail
    have hw : w U 25 = 0 := if_neg hz
    have h1 := hp.1
    rw [Bool.or_eq_true] at h1
    rcases h1 with h1 | he
    · have := of_decide_eq_true h1
      omega
    obtain ⟨s, hs, hs'⟩ := List.any_eq_true.mp he
    exact Or.inl ⟨s, hs, in_core hr (eq_of_beq hs')⟩

lemma common {U V : St} {x : Fin 26} (hu : x ∈ U.val) (hv : x ∈ V.val) :
    ¬ Disjoint U.val V.val :=
  fun hd => disjoint_left.mp hd hu hv

lemma intersect (i : Option (Fin 12)) (U V : St) (hu : family i U) (hv : family i V) :
    ¬ Disjoint U.val V.val := by
  cases i with
  | some i =>
    change AtCentre U i at hu
    change AtCentre V i at hv
    rcases hu with ⟨hu, hu'⟩ | ⟨hu, s, hs, hu'⟩ <;>
      rcases hv with ⟨hv, hv'⟩ | ⟨hv, t, ht, hv'⟩
    · exact common hu hv
    · rcases hu' with hz | ⟨r, hr, hm⟩
      · exact common hz hv
      · exact hit_list hr hv' hm ht
    · rcases hv' with hz | ⟨r, hr, hm⟩
      · exact common hu hz
      · exact fun hd => hit_list hr hu' hm hs hd.symm
    · exact common hu hv
  | none =>
    change Last U at hu
    change Last V at hv
    rcases hu with ⟨s, hs, hu⟩ | ⟨hz, r, hu, hm⟩ <;>
      rcases hv with ⟨t, ht, hv⟩ | ⟨hz', r', hv, hm'⟩
    · exact hit_list hu hv (List.all_eq_true.mp core_check s hs) ht
    · exact fun hd => hit_list hv hu hm' hs hd.symm
    · exact hit_list hu hv hm ht
    · exact common hz hz'

theorem thirteen : (stableKneser G 7 (by decide)).Colorable 13 := by
  choose c hc using covered
  let f : (stableKneser G 7 (by decide)).Coloring (Option (Fin 12)) :=
    Coloring.mk c (by
      intro U V hadj he
      have eq : c U = c V := he
      exact intersect (c U) U V (hc U) (eq.symm ▸ hc V) hadj)
  simpa using f.colorable

end C25

open OMA.S_arxiv_2610_17884 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_17884.main) := by
  intro h
  have eq := (h 7 26 (by decide) (by decide) C25.G).mpr (Or.inr C25.shape)
  have le := C25.thirteen.chromaticNumber_le
  rw [eq] at le
  exact absurd (ENat.natCast_le_natCast.mp le) (by decide)
