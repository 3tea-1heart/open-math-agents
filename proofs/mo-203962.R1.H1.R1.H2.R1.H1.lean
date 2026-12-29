import OMAReductions.R_mo_203962_R1_H1_R1_H2_R1

-- Credit: @soloipd
-- Complete integral color witnesses for every Young diagram with at most 20 cells.
-- The finite table is checked by Lean's kernel; no numerical solver is trusted.
-- Related prior computation: T. Y. Chow and M. G. Tiefenbruck, arXiv:2408.04086,
-- reports checking diagrams fitting a 12 by 12 square. This independent finite
-- certificate is a formalization for the stated reduction, not a new general theorem.

open scoped BigOperators

namespace Ferrers20

private def cells (p : List ℕ) : Finset (ℕ × ℕ) :=
  YoungDiagram.cellsOfRowLens p

private def color (p : List ℕ) (code : ℕ) (x : ℕ × ℕ) : ℕ :=
  code / (20 ^ ((p.take x.1).sum + x.2)) % 20

private def prof (p : List ℕ) (code i : ℕ) : ℕ :=
  ((cells p).filter fun x => color p code x = i).card

private def prefCount (p : List ℕ) (code k : ℕ) : ℕ :=
  ((cells p).filter fun x => color p code x < k).card

private def tailCard (p : List ℕ) (r s : ℕ) : ℕ :=
  ((cells p).filter fun x => r ≤ x.1 ∧ s ≤ x.2).card

private def cutR (q k : ℕ) : ℕ := (q / 441^k % 441) / 21
private def cutS (q k : ℕ) : ℕ := (q / 441^k % 441) % 21

private abbrev Cert := List ℕ × ℕ × ℕ

private def good (z : Cert) : Prop :=
  (∀ x ∈ cells z.1, ∀ y ∈ cells z.1,
    (x.1 = y.1 ∨ x.2 = y.2) →
      color z.1 z.2.1 x = color z.1 z.2.1 y → x = y) ∧
  (∀ i : Fin 20, prof z.1 z.2.1 (i.val+1) ≤ prof z.1 z.2.1 i.val) ∧
  (∀ k : Fin 21,
    k.val * (cutR z.2.2 k.val + cutS z.2.2 k.val) +
      tailCard z.1 (cutR z.2.2 k.val) (cutS z.2.2 k.val)
      ≤ prefCount z.1 z.2.1 k.val)


-- Enumerate partitions of an exact total, with a length and first-part bound.
private def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f+1, n, m =>
    if n = 0 then [[]] else
      (List.range (min n m)).reverse.flatMap fun j =>
        (parts f (n-(j+1)) (j+1)).map fun l => (j+1)::l

private theorem parts_complete (l : List ℕ) (fuel cap : ℕ)
    (hlen : l.length ≤ fuel) (hpair : l.Pairwise (· ≥ ·))
    (hall : ∀ x ∈ l, 0 < x ∧ x ≤ cap) :
    l ∈ parts fuel l.sum cap := by
  induction l generalizing fuel cap with
  | nil =>
    cases fuel <;> simp [parts]
  | cons a t ih =>
    cases fuel with
    | zero => simp at hlen
    | succ f =>
      have ha := hall a (by simp)
      have hs := List.pairwise_cons.mp hpair
      have hlen' : t.length ≤ f := by simpa using hlen
      have hta : ∀ x ∈ t, 0 < x ∧ x ≤ a := by
        intro x hx
        exact ⟨(hall x (by simp [hx])).1, hs.1 x hx⟩
      have hh := ih f a hlen' hs.2 hta
      change a :: t ∈ parts (f+1) (a+t.sum) cap
      rw [parts, if_neg (show a + t.sum ≠ 0 by omega)]
      apply List.mem_flatMap.mpr
      refine ⟨a - 1, ?_, ?_⟩
      · rw [List.mem_reverse, List.mem_range]
        omega
      · apply List.mem_map.mpr
        have ha' : a - 1 + 1 = a := by omega
        refine ⟨t, ?_, by rw [ha']⟩
        rw [ha', Nat.add_sub_cancel_left]
        exact hh

private theorem len_le_sum (l : List ℕ) (hp : ∀ x ∈ l, 0 < x) :
    l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hp a (by simp)
    have ht := ih (fun x hx => hp x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem mem_le_sum (l : List ℕ) (x : ℕ) (hx : x ∈ l) :
    x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    simp only [List.sum_cons]
    rcases hx with rfl | h
    · omega
    · have := ih h
      omega

private theorem card_cells (l : List ℕ) : (cells l).card = l.sum := by
  induction l with
  | nil => simp [cells, YoungDiagram.cellsOfRowLens]
  | cons a t ih =>
    let em : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
      Function.Embedding.prodMap ⟨Nat.succ, Nat.succ_injective⟩
        (Function.Embedding.refl ℕ)
    have hd : Disjoint (({0} : Finset ℕ) ×ˢ Finset.range a) ((cells t).map em) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hy
      have hp := (Finset.mem_product.mp hx).1
      simp only [Finset.mem_singleton] at hp
      change y.1.succ = 0 at hp
      omega
    change ((({0} : Finset ℕ) ×ˢ Finset.range a) ∪ ((cells t).map em)).card = _
    rw [Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_singleton,
      Finset.card_range, one_mul, Finset.card_map, ih, List.sum_cons]

-- Drop-in generic fallback: insert immediately after card_cells, before covered.
-- Remove the original goodDecidable instance near good; all data/theorems unchanged.
private def cellShift : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  Function.Embedding.prodMap ⟨Nat.succ, Nat.succ_injective⟩
    (Function.Embedding.refl ℕ)

private def cellList : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: t => (List.range a).map (fun j => (0,j)) ++ (cellList t).map cellShift

private theorem cellList_mem (p : List ℕ) (x : ℕ × ℕ) :
    x ∈ cellList p ↔ x ∈ cells p := by
  induction p generalizing x with
  | nil => simp [cellList, cells, YoungDiagram.cellsOfRowLens]
  | cons a t ih =>
    change x ∈ ((List.range a).map (fun j => (0,j)) ++ (cellList t).map cellShift) ↔
      x ∈ (({0} : Finset ℕ) ×ˢ Finset.range a) ∪ (cells t).map cellShift
    rw [List.mem_append, Finset.mem_union]
    constructor
    · intro h
      rcases h with h | h
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        exact Or.inl (Finset.mem_product.mpr ⟨by simp,
          Finset.mem_range.mpr (List.mem_range.mp hj)⟩)
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        exact Or.inr (Finset.mem_map.mpr ⟨y,(ih y).mp hy,rfl⟩)
    · intro h
      rcases h with h | h
      · obtain ⟨hr,hc⟩ := Finset.mem_product.mp h
        have hz : x.1 = 0 := Finset.mem_singleton.mp hr
        exact Or.inl (List.mem_map.mpr ⟨x.2,List.mem_range.mpr (Finset.mem_range.mp hc),
          Prod.ext hz.symm rfl⟩)
      · obtain ⟨y,hy,he⟩ := Finset.mem_map.mp h
        exact Or.inr (List.mem_map.mpr ⟨y,(ih y).mpr hy,he⟩)

private theorem cellList_toFinset (p : List ℕ) : (cellList p).toFinset = cells p := by
  ext x
  rw [List.mem_toFinset, cellList_mem]

private theorem cellList_length (p : List ℕ) : (cellList p).length = p.sum := by
  induction p with
  | nil => rfl
  | cons a t ih => simp [cellList, ih]

private theorem cellList_nodup (p : List ℕ) : (cellList p).Nodup := by
  apply Multiset.coe_nodup.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (cellList p).toFinset.card = (cellList p).length
  rw [cellList_toFinset, card_cells, cellList_length]

private abbrev TaggedCell := (ℕ × ℕ) × ℕ

private def tagged (z : Cert) : List TaggedCell :=
  (cellList z.1).map (fun x => (x,color z.1 z.2.1 x))

private theorem tagged_mem (z : Cert) (a : TaggedCell) :
    a ∈ tagged z ↔ a.1 ∈ cells z.1 ∧ a.2 = color z.1 z.2.1 a.1 := by
  unfold tagged
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨(cellList_mem _ _).mp hx,rfl⟩
  · intro h
    exact List.mem_map.mpr
      ⟨a.1,(cellList_mem _ _).mpr h.1,Prod.ext rfl h.2.symm⟩

private def tagProf (xs : List TaggedCell) (i : ℕ) : ℕ :=
  xs.countP (fun x => decide (x.2 = i))

private def tagPref (xs : List TaggedCell) (k : ℕ) : ℕ :=
  xs.countP (fun x => decide (x.2 < k))

private def tagTail (xs : List TaggedCell) (r s : ℕ) : ℕ :=
  xs.countP (fun x => decide (r ≤ x.1.1 ∧ s ≤ x.1.2))

private theorem tagProf_eq (z : Cert) (i : ℕ) :
    tagProf (tagged z) i = prof z.1 z.2.1 i := by
  unfold tagProf tagged
  rw [List.countP_map]
  change (cellList z.1).countP (fun x => decide (color z.1 z.2.1 x = i)) = _
  simpa only [cellList_toFinset, prof] using
    ((cellList_nodup z.1).card_eq_countP (P := fun x => color z.1 z.2.1 x = i)).symm

private theorem tagPref_eq (z : Cert) (k : ℕ) :
    tagPref (tagged z) k = prefCount z.1 z.2.1 k := by
  unfold tagPref tagged
  rw [List.countP_map]
  change (cellList z.1).countP (fun x => decide (color z.1 z.2.1 x < k)) = _
  simpa only [cellList_toFinset, prefCount] using
    ((cellList_nodup z.1).card_eq_countP (P := fun x => color z.1 z.2.1 x < k)).symm

private theorem tagTail_eq (z : Cert) (r s : ℕ) :
    tagTail (tagged z) r s = tailCard z.1 r s := by
  unfold tagTail tagged
  rw [List.countP_map]
  change (cellList z.1).countP (fun x => decide (r ≤ x.1 ∧ s ≤ x.2)) = _
  simpa only [cellList_toFinset, tailCard] using
    ((cellList_nodup z.1).card_eq_countP (P := fun x => r ≤ x.1 ∧ s ≤ x.2)).symm

private def pairB (a b : TaggedCell) : Bool :=
  decide ((a.1.1 = b.1.1 ∨ a.1.2 = b.1.2) → a.2 = b.2 → a.1 = b.1)

private def cutB (xs : List TaggedCell) (q k : ℕ) : Bool :=
  let digit := q / 441^k % 441
  let r := digit / 21
  let s := digit % 21
  decide (k * (r+s) + tagTail xs r s ≤ tagPref xs k)

private theorem cutB_iff (z : Cert) (k : ℕ) :
    cutB (tagged z) z.2.2 k = true ↔
      k * (cutR z.2.2 k + cutS z.2.2 k) +
        tailCard z.1 (cutR z.2.2 k) (cutS z.2.2 k) ≤ prefCount z.1 z.2.1 k := by
  change decide (k * (cutR z.2.2 k + cutS z.2.2 k) +
    tagTail (tagged z) (cutR z.2.2 k) (cutS z.2.2 k) ≤ tagPref (tagged z) k) = true ↔ _
  rw [decide_eq_true_eq, tagTail_eq, tagPref_eq]

private def goodB (z : Cert) : Bool :=
  let xs := tagged z
  xs.all (fun a => xs.all (pairB a)) &&
    ((List.range 20).all (fun i => decide (tagProf xs (i+1) ≤ tagProf xs i)) &&
      (List.range 21).all (cutB xs z.2.2))

private theorem goodB_iff (z : Cert) : goodB z = true ↔ good z := by
  unfold goodB good
  simp only [Bool.and_eq_true_iff, List.all_eq_true, List.mem_range,
    pairB, decide_eq_true_eq, tagProf_eq, cutB_iff]
  constructor
  · rintro ⟨hp,ha,hc⟩
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy hxy hcol
      have hx' : (x,color z.1 z.2.1 x) ∈ tagged z :=
        (tagged_mem _ _).mpr ⟨hx,rfl⟩
      have hy' : (y,color z.1 z.2.1 y) ∈ tagged z :=
        (tagged_mem _ _).mpr ⟨hy,rfl⟩
      exact hp _ hx' _ hy' hxy hcol
    · intro i
      exact ha i.val i.isLt
    · intro k
      exact hc k.val k.isLt
  · rintro ⟨hp,ha,hc⟩
    refine ⟨?_,?_,?_⟩
    · intro a ha' b hb' hxy hcol
      have hA := (tagged_mem _ _).mp ha'
      have hB := (tagged_mem _ _).mp hb'
      exact hp a.1 hA.1 b.1 hB.1 hxy (hA.2.symm.trans (hcol.trans hB.2))
    · intro i hi
      exact ha ⟨i,hi⟩
    · intro k hk
      exact hc ⟨k,hk⟩

private instance goodDecidable (z : Cert) : Decidable (good z) :=
  if h : goodB z = true then
    isTrue ((goodB_iff z).mp h)
  else
    isFalse (fun hg => h ((goodB_iff z).mpr hg))


private theorem appendGood (l r : List Cert)
    (hl : l.all (fun z => decide (good z)) = true)
    (hr : r.all (fun z => decide (good z)) = true) :
    (l++r).all (fun z => decide (good z)) = true := by
  rw [List.all_append, hl, hr]
  rfl

private theorem covered {n : ℕ} {rows : List Cert}
    (hs : rows.map (fun z => z.1) = parts 20 n n)
    (hv : rows.all (fun z => decide (good z)) = true) :
    ∀ l ∈ parts 20 n n, ∃ c q : ℕ, good (l,c,q) := by
  intro l hl
  rw [← hs] at hl
  obtain ⟨z, hz, hzl⟩ := List.mem_map.mp hl
  rcases z with ⟨p,c,q⟩
  change p = l at hzl
  subst p
  exact ⟨c,q,of_decide_eq_true ((List.all_eq_true.mp hv) _ hz)⟩

private def b0_0 : List Cert := [
  ([], 0, 0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b0_0_ok : b0_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d0 : List Cert := b0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d0_shape : d0.map (fun z => z.1) = parts 20 0 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d0_ok : d0.all (fun z => decide (good z)) = true := by
  simp only [d0, List.all_append, b0_0_ok, Bool.and_true]

private def b1_0 : List Cert := [
  ([1], 0, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b1_0_ok : b1_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d1 : List Cert := b1_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d1_shape : d1.map (fun z => z.1) = parts 20 1 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d1_ok : d1.all (fun z => decide (good z)) = true := by
  simp only [d1, List.all_append, b1_0_ok, Bool.and_true]

private def b2_0 : List Cert := [
  ([2], 20, 9263),
  ([1,1], 20, 442)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b2_0_ok : b2_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d2 : List Cert := b2_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d2_shape : d2.map (fun z => z.1) = parts 20 2 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d2_ok : d2.all (fun z => decide (good z)) = true := by
  simp only [d2, List.all_append, b2_0_ok, Bool.and_true]

private def b3_0 : List Cert := [
  ([3], 440, 4093365),
  ([2,1], 1, 443),
  ([1,1,1], 820, 194923)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b3_0_ok : b3_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d3 : List Cert := b3_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d3_shape : d3.map (fun z => z.1) = parts 20 3 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d3_ok : d3.all (fun z => decide (good z)) = true := by
  simp only [d3, List.all_append, b3_0_ok, Bool.and_true]

private def b4_0 : List Cert := [
  ([4], 8860, 1805181907),
  ([3,1], 41, 4093365),
  ([2,2], 420, 884),
  ([2,1,1], 801, 194924),
  ([1,1,1,1], 24820, 85961044)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b4_0_ok : b4_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d4 : List Cert := b4_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d4_shape : d4.map (fun z => z.1) = parts 20 4 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d4_ok : d4.all (fun z => decide (good z)) = true := by
  simp only [d4, List.all_append, b4_0_ok, Bool.and_true]

private def b5_0 : List Cert := [
  ([5], 177280, 796085228489),
  ([4,1], 861, 1805181907),
  ([3,2], 8440, 4102626),
  ([3,1,1], 160022, 204186),
  ([2,2,1], 160820, 195365),
  ([2,1,1,1], 24801, 85961045),
  ([1,1,1,1,1], 664820, 37908820405)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b5_0_ok : b5_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d5 : List Cert := b5_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d5_shape : d5.map (fun z => z.1) = parts 20 5 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d5_ok : d5.all (fun z => decide (good z)) = true := by
  simp only [d5, List.all_append, b5_0_ok, Bool.and_true]

private def b6_0 : List Cert := [
  ([6], 3545700, 351073585770711),
  ([5,1], 17281, 796085228489),
  ([4,2], 168860, 1805191168),
  ([4,1,1], 3200462, 1805182348),
  ([3,3], 6408440, 8186727),
  ([3,2,1], 8022, 195366),
  ([3,1,1,1], 3224022, 85970307),
  ([2,2,2], 3520440, 389846),
  ([2,2,1,1], 3680820, 85961486),
  ([2,1,1,1,1], 664801, 37908820406),
  ([1,1,1,1,1,1], 16664820, 16717789798606)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b6_0_ok : b6_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d6 : List Cert := b6_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d6_shape : d6.map (fun z => z.1) = parts 20 6 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d6_ok : d6.all (fun z => decide (good z)) = true := by
  simp only [d6, List.all_append, b6_0_ok, Bool.and_true]

private def b7_0 : List Cert := [
  ([7], 70914120, 154823451324890173),
  ([6,1], 345701, 351073585770711),
  ([5,2], 3377280, 796085237750),
  ([5,1,1], 64009282, 796085228930),
  ([4,3], 128169240, 1809275269),
  ([4,2,1], 184022, 1805182348),
  ([4,1,1,1], 131200443, 90054409),
  ([3,3,1], 176801, 8169528),
  ([3,2,2], 6560041, 389847),
  ([3,2,1,1], 192008022, 85961487),
  ([3,1,1,1,1], 64664022, 37908829668),
  ([2,2,2,1], 131680440, 86155967)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b7_0_ok : b7_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b7_1 : List Cert := [
  ([2,2,1,1,1], 77280820, 37908820847),
  ([2,1,1,1,1,1], 16664801, 16717789798607),
  ([1,1,1,1,1,1,1], 400664820, 7372545301185247)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b7_1_ok : b7_1.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d7 : List Cert := b7_0 ++ b7_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d7_shape : d7.map (fun z => z.1) = parts 20 7 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d7_ok : d7.all (fun z => decide (good z)) = true := by
  simp only [d7, List.all_append, b7_0_ok, b7_1_ok, Bool.and_true]

private def b8_0 : List Cert := [
  ([8], 1418282540, 68277142034276572475),
  ([7,1], 6914121, 154823451324890173),
  ([6,2], 67545700, 351073585779972),
  ([6,1,1], 1280185702, 351073585771152),
  ([5,3], 2563385640, 796089321851),
  ([5,2,1], 3864022, 796085228930),
  ([5,1,1,1], 2624008883, 796085423411),
  ([4,4], 2752168860, 3610363810),
  ([4,3,1], 128176023, 1809275269),
  ([4,2,2], 67208043, 1801487650),
  ([4,2,1,1], 2560176023, 90054409),
  ([4,1,1,1,1], 2624640443, 37912913770)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b8_0_ok : b8_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b8_1 : List Cert := [
  ([3,3,2], 67520022, 390288),
  ([3,3,1,1], 1280176403, 85961928),
  ([3,2,2,1], 2688008023, 86155968),
  ([3,2,1,1,1], 5312008022, 37908820848),
  ([3,1,1,1,1,1], 1296664022, 16717789807869),
  ([2,2,2,2], 2755520460, 171922088),
  ([2,2,2,1,1], 2819680440, 37909015328),
  ([2,2,1,1,1,1], 1613280820, 16717789799048),
  ([2,1,1,1,1,1,1], 400664801, 7372545301185248),
  ([1,1,1,1,1,1,1,1], 9360664820, 3251292477822693928)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b8_1_ok : b8_1.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d8 : List Cert := b8_0 ++ b8_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d8_shape : d8.map (fun z => z.1) = parts 20 8 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d8_ok : d8.all (fun z => decide (good z)) = true := by
  simp only [d8, List.all_append, b8_0_ok, b8_1_ok, Bool.and_true]

private def b9_0 : List Cert := [
  ([9], 28365650960, 30110219637115968467217),
  ([8,1], 138282541, 68277142034276572475),
  ([7,2], 1350914120, 154823451324899434),
  ([7,1,1], 25603714122, 154823451324890614),
  ([6,3], 51267714040, 351073589864073),
  ([6,2,1], 80664022, 351073585771152),
  ([6,1,1,1], 52480177703, 351073585965633),
  ([5,4], 55043392860, 797890410392),
  ([5,3,1], 2563856023, 796089321851),
  ([5,2,2], 1344480482, 796085229371),
  ([5,2,1,1], 51203856023, 796085423411),
  ([5,1,1,1,1], 79424008864, 39714002312)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b9_0_ok : b9_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b9_1 : List Cert := [
  ([4,4,1], 195536061, 3610363810),
  ([4,3,2], 25664328043, 1809284530),
  ([4,3,1,1], 25664328043, 90063670),
  ([4,2,2,1], 26880328043, 86165230),
  ([4,2,1,1,1], 104960176023, 37912913770),
  ([4,1,1,1,1,1], 52496640443, 16717793891971),
  ([3,3,3], 1414408440, 584769),
  ([3,3,2,1], 26883216043, 86156409),
  ([3,3,1,1,1], 25731224024, 37908821289),
  ([3,2,2,2], 3968176061, 171922089),
  ([3,2,2,1,1], 105088008023, 37909015329),
  ([3,2,1,1,1,1], 133312008022, 16717789799049)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b9_1_ok : b9_1.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b9_2 : List Cert := [
  ([3,1,1,1,1,1,1], 26000664022, 7372545301194510),
  ([2,2,2,2,1], 79619520460, 37994781449),
  ([2,2,2,1,1,1], 57859680440, 16717789993529),
  ([2,2,1,1,1,1,1], 33613280820, 7372545301185689),
  ([2,1,1,1,1,1,1,1], 9360664801, 3251292477822693929),
  ([1,1,1,1,1,1,1,1,1], 214160664820, 1433819982719808022249)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b9_2_ok : b9_2.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d9 : List Cert := b9_0 ++ b9_1 ++ b9_2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d9_shape : d9.map (fun z => z.1) = parts 20 9 9 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d9_ok : d9.all (fun z => decide (good z)) = true := by
  simp only [d9, List.all_append, b9_0_ok, b9_1_ok, b9_2_ok, Bool.and_true]

private def b10_0 : List Cert := [
  ([10], 567313019380, 13278606859968142094047999),
  ([9,1], 2765650961, 30110219637115968467217),
  ([8,2], 27018282540, 68277142034276581736),
  ([8,1,1], 512074282542, 68277142034276572916),
  ([7,3], 1025354282440, 154823451328983535),
  ([7,2,1], 1680664022, 154823451324890614),
  ([7,1,1,1], 1049603554123, 154823451325085095),
  ([6,4], 1100867880860, 351075390952614),
  ([6,3,1], 51280656023, 351073589864073),
  ([6,2,2], 26889616485, 351073585771593),
  ([6,2,1,1], 1024080656023, 351073585965633),
  ([6,1,1,1,1], 1588480177304, 351073671731754)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b10_0_ok : b10_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b10_1 : List Cert := [
  ([5,5], 1105923377280, 1592170456973),
  ([5,4,1], 79363696024, 797890410392),
  ([5,3,2], 513287048043, 796089331112),
  ([5,3,1,1], 513287048043, 796085432672),
  ([5,2,2,1], 537607048043, 796085423852),
  ([5,2,1,1,1], 1587203696024, 39714002312),
  ([5,1,1,1,1,1], 1588496008864, 16719594980513),
  ([4,4,2], 27078400462, 3610373071),
  ([4,4,1,1], 512070904022, 3610364251),
  ([4,3,3], 52544344820, 1813368631),
  ([4,3,2,1], 1283520443, 86156410),
  ([4,3,1,1,1], 2073664328043, 37912923031)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b10_1_ok : b10_1.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b10_2 : List Cert := [
  ([4,2,2,2], 588870400462, 171931351),
  ([4,2,2,1,1], 2074880328043, 37909024591),
  ([4,2,1,1,1,1], 2664960176023, 16717793891971),
  ([4,1,1,1,1,1,1], 1050000640443, 7372545305278612),
  ([3,3,3,1], 537728344820, 86350890),
  ([3,3,2,2], 29443544022, 171922530),
  ([3,3,2,1,1], 2074883216043, 37909015770),
  ([3,3,1,1,1,1], 2585795216024, 16717789799490),
  ([3,2,2,2,1], 1615488008024, 37994781450),
  ([3,2,2,1,1,1], 2665088008023, 16717789993530),
  ([3,2,1,1,1,1,1], 3205312008022, 7372545301185690),
  ([3,1,1,1,1,1,1,1], 521360664022, 3251292477822703191)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b10_2_ok : b10_2.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b10_3 : List Cert := [
  ([2,2,2,2,2], 1641155520480, 75817640810),
  ([2,2,2,2,1,1], 1666819520460, 16717875759650),
  ([2,2,2,1,1,1,1], 1184259680440, 7372545301380170),
  ([2,2,1,1,1,1,1,1], 699213280820, 3251292477822694370),
  ([2,1,1,1,1,1,1,1,1], 214160664801, 1433819982719808022250),
  ([1,1,1,1,1,1,1,1,1,1], 4822160664820, 632314612379435337811810)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b10_3_ok : b10_3.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d10 : List Cert := b10_0 ++ b10_1 ++ b10_2 ++ b10_3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d10_shape : d10.map (fun z => z.1) = parts 20 10 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d10_ok : d10.all (fun z => decide (good z)) = true := by
  simp only [d10, List.all_append, b10_0_ok, b10_1_ok, b10_2_ok, b10_3_ok, Bool.and_true]

private def b11_0 : List Cert := [
  ([11], 11346260387800, 5855865625245950663475172421),
  ([10,1], 55313019381, 13278606859968142094047999),
  ([9,2], 540365650960, 30110219637115968476478),
  ([9,1,1], 10241485650962, 30110219637115968467658),
  ([8,3], 20507085650840, 68277142034280665837),
  ([8,2,1], 34960664022, 68277142034276572916),
  ([8,1,1,1], 20992071082543, 68277142034276767397),
  ([7,4], 22017357648860, 154823453130072076),
  ([7,3,1], 1025680656023, 154823451328983535),
  ([7,2,2], 537987226082, 154823451324891055),
  ([7,2,1,1], 20481680656023, 154823451325085095),
  ([7,1,1,1,1], 31769603546124, 154823451410851216)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b11_0_ok : b11_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b11_1 : List Cert := [
  ([6,5], 22118468017280, 351869670999195),
  ([6,4,1], 1587280496024, 351075390952614),
  ([6,3,2], 10265744648043, 351073589873334),
  ([6,3,1,1], 10265744648043, 351073585974894),
  ([6,2,2,1], 10752144648043, 351073585966074),
  ([6,2,1,1,1], 31744080496024, 351073671731754),
  ([6,1,1,1,1,1], 42548480177285, 17513875027095),
  ([5,5,1], 81990721281, 1592170456973),
  ([5,4,2], 10318086888044, 797890419653),
  ([5,4,1,1], 10318086888044, 797890410833),
  ([5,3,3], 20507008641222, 796093415213),
  ([5,3,2,1], 25671040443, 796085423852)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b11_1_ok : b11_1.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b11_2 : List Cert := [
  ([5,3,1,1,1], 31233286888044, 39714011573),
  ([5,2,2,2], 21017606728083, 794456062034),
  ([5,2,2,1,1], 31257606888044, 39714002753),
  ([5,2,1,1,1,1], 52787203696024, 16719594980513),
  ([5,1,1,1,1,1,1], 31770000008864, 7372547106367154),
  ([4,4,3], 565952168860, 3614457172),
  ([4,4,2,1], 28163680462, 3610347052),
  ([4,4,1,1,1], 1049671048803, 37917007132),
  ([4,3,3,1], 1025283520443, 86350891),
  ([4,3,2,2], 20481283680462, 171922531),
  ([4,3,2,1,1], 40961283520443, 37909015771),
  ([4,3,1,1,1,1], 53273664328043, 16717793901232)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b11_2_ok : b11_2.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b11_3 : List Cert := [
  ([4,2,2,2,1], 32282880328044, 37994790712),
  ([4,2,2,1,1,1], 53274880328043, 16717790002792),
  ([4,2,1,1,1,1,1], 64104960176023, 7372545305278612),
  ([4,1,1,1,1,1,1,1], 21001360640443, 3251292477826787293),
  ([3,3,3,2], 11267910424440, 172117011),
  ([3,3,3,1,1], 40985728328823, 37909210251),
  ([3,3,2,2,1], 32282883216044, 37994781891),
  ([3,3,2,1,1,1], 53274883216043, 16717789993971),
  ([3,3,1,1,1,1,1], 62981187240022, 7372545301186131),
  ([3,2,2,2,2], 2124937776081, 75817640811),
  ([3,2,2,2,1,1], 52815488008024, 16717875759651),
  ([3,2,2,1,1,1,1], 64105088008023, 7372545301380171)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b11_3_ok : b11_3.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b11_4 : List Cert := [
  ([3,2,1,1,1,1,1,1], 74885312008022, 3251292477822694371),
  ([3,1,1,1,1,1,1,1,1], 10454160664022, 1433819982719808031512),
  ([2,2,2,2,2,1], 42626755520480, 16755698619011),
  ([2,2,2,2,1,1,1], 33922819520460, 7372545387146291),
  ([2,2,2,1,1,1,1,1], 24224259680440, 3251292477822888851),
  ([2,2,1,1,1,1,1,1,1], 14523213280820, 1433819982719808022691),
  ([2,1,1,1,1,1,1,1,1,1], 4822160664801, 632314612379435337811811),
  ([1,1,1,1,1,1,1,1,1,1,1], 107222160664820, 278850744059330983975008211)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b11_4_ok : b11_4.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d11 : List Cert := b11_0 ++ b11_1 ++ b11_2 ++ b11_3 ++ b11_4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d11_shape : d11.map (fun z => z.1) = parts 20 11 11 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d11_ok : d11.all (fun z => decide (good z)) = true := by
  simp only [d11, List.all_append, b11_0_ok, b11_1_ok, b11_2_ok, b11_3_ok, b11_4_ok, Bool.and_true]

private def b12_0 : List Cert := [
  ([12], 226925207756220, 2582436740733464242592551042083),
  ([11,1], 1106260387801, 5855865625245950663475172421),
  ([10,2], 10807313019380, 13278606859968142094057260),
  ([10,1,1], 204829713019382, 13278606859968142094048440),
  ([9,3], 410141713019240, 30110219637115972560579),
  ([9,2,1], 726160664022, 30110219637115968467658),
  ([9,1,1,1], 419841421650963, 30110219637115968662139),
  ([8,4], 440347153016860, 68277142036081754378),
  ([8,3,1], 20514960656023, 68277142034280665837),
  ([8,2,2], 10754756321706, 68277142034276573357),
  ([8,2,1,1], 409634960656023, 68277142034276767397),
  ([8,1,1,1,1], 635392070922544, 68277142034362533518)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b12_0_ok : b12_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b12_1 : List Cert := [
  ([7,5], 442369360977280, 154824247410118657),
  ([7,4,1], 31745680496024, 154823453130072076),
  ([7,3,2], 205314960648043, 154823451328992796),
  ([7,3,1,1], 205314960648043, 154823451325094356),
  ([7,2,2,1], 215042960648043, 154823451325085536),
  ([7,2,1,1,1], 634881680496024, 154823451410851216),
  ([7,1,1,1,1,1], 850969603545725, 154823489233710577),
  ([6,6], 442496067545700, 702147171541416),
  ([6,5,1], 42547277296025, 351869670999195),
  ([6,4,2], 206361744488044, 351075390961875),
  ([6,4,1,1], 206361744488044, 351075390953055),
  ([6,3,3], 419842640161282, 351073593957435)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b12_1_ok : b12_1.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b12_2 : List Cert := [
  ([6,3,2,1], 513424640443, 351073585966074),
  ([6,3,1,1,1], 624665744488044, 351073671741015),
  ([6,2,2,2], 204853840160883, 351073586160555),
  ([6,2,2,1,1], 625152144488044, 351073671732195),
  ([6,2,1,1,1,1], 850944077296025, 17513875027095),
  ([6,1,1,1,1,1,1], 850969984177285, 7373341386413736),
  ([5,5,2], 10834048009282, 1592170466234),
  ([5,5,1,1], 204830858080482, 1592170457414),
  ([5,4,3], 419892489928064, 797894503754),
  ([5,4,2,1], 588870880444, 797890410833),
  ([5,4,1,1,1], 419892489928064, 39718095674),
  ([5,3,3,1], 565763361244, 796093398014)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b12_2_ok : b12_2.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b12_3 : List Cert := [
  ([5,3,2,2], 11264070408864, 794456062034),
  ([5,3,2,1,1], 614425670880444, 39714002753),
  ([5,3,1,1,1,1], 1055233286888044, 16719594989774),
  ([5,2,2,2,1], 430617609928064, 37998874814),
  ([5,2,2,1,1,1], 1055257606888044, 16719594980954),
  ([5,2,1,1,1,1,1], 1281587203696024, 7372547106367154),
  ([5,1,1,1,1,1,1,1], 635401360008864, 3251292479627875835),
  ([4,4,4], 614965952168860, 5415545713),
  ([4,4,3,1], 10292486880861, 3614431153),
  ([4,4,2,2], 10753286880462, 171922972),
  ([4,4,2,1,1], 204851331688044, 37916989933),
  ([4,4,1,1,1,1], 461312131688044, 16717797985333)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b12_3_ok : b12_3.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b12_4 : List Cert := [
  ([4,3,3,2], 205314566880861, 172117012),
  ([4,3,3,1,1], 614428288160444, 37909210252),
  ([4,3,2,2,1], 645121283520444, 37994781892),
  ([4,3,2,1,1,1], 1064961283520443, 16717789993972),
  ([4,3,1,1,1,1,1], 1282073664328043, 7372545305287873),
  ([4,2,2,2,2], 245789446880482, 75817650073),
  ([4,2,2,2,1,1], 1056282880328044, 16717875768913),
  ([4,2,2,1,1,1,1], 1282074880328043, 7372545301389433),
  ([4,2,1,1,1,1,1,1], 1497704960176023, 3251292477826787293),
  ([4,1,1,1,1,1,1,1,1], 420054160640443, 1433819982719812115614),
  ([3,3,3,3], 226817417608860, 257883132),
  ([3,3,3,2,1], 430644483224064, 37994976372)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b12_4_ok : b12_4.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b12_5 : List Cert := [
  ([3,3,3,1,1,1], 666137734560044, 16717790188452),
  ([3,3,2,2,2], 12292099544022, 75817641252),
  ([3,3,2,2,1,1], 1056282883216044, 16717875760092),
  ([3,3,2,1,1,1,1], 1282074883216043, 7372545301380612),
  ([3,3,1,1,1,1,1,1], 13881859224026, 3251292477822694812),
  ([3,2,2,2,2,1], 861775488008025, 16755698619012),
  ([3,2,2,2,1,1,1], 1281615488008024, 7372545387146292),
  ([3,2,2,1,1,1,1,1], 1497705088008023, 3251292477822888852),
  ([3,2,1,1,1,1,1,1,1], 1713285312008022, 1433819982719808022692),
  ([3,1,1,1,1,1,1,1,1,1], 209622160664022, 632314612379435337821073),
  ([2,2,2,2,2,2], 872041155520500, 33435579597212),
  ([2,2,2,2,2,1,1], 882306755520480, 7372583210005652)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b12_5_ok : b12_5.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b12_6 : List Cert := [
  ([2,2,2,2,1,1,1,1], 689282819520460, 3251292477908654972),
  ([2,2,2,1,1,1,1,1,1], 495264259680440, 1433819982719808217172),
  ([2,2,1,1,1,1,1,1,1,1], 301243213280820, 632314612379435337812252),
  ([2,1,1,1,1,1,1,1,1,1,1], 107222160664801, 278850744059330983975008212),
  ([1,1,1,1,1,1,1,1,1,1,1,1], 2360022160664820, 122973178130164963932978621052)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b12_6_ok : b12_6.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d12 : List Cert := b12_0 ++ b12_1 ++ b12_2 ++ b12_3 ++ b12_4 ++ b12_5 ++ b12_6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d12_shape : d12.map (fun z => z.1) = parts 20 12 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d12_ok : d12.all (fun z => decide (good z)) = true := by
  simp only [d12, List.all_append, b12_0_ok, b12_1_ok, b12_2_ok, b12_3_ok, b12_4_ok, b12_5_ok, b12_6_ok, Bool.and_true]

private def b13_0 : List Cert := [
  ([13], 4538504155124640, 1138854602663457730983315009562585),
  ([12,1], 22125207756221, 2582436740733464242592551042083),
  ([11,2], 216146260387800, 5855865625245950663475181682),
  ([11,1,1], 4096594260387802, 5855865625245950663475172862),
  ([10,3], 8202834260387640, 13278606859968142098141361),
  ([10,2,1], 15062160664022, 13278606859968142094048440),
  ([10,1,1,1], 8396828433019383, 13278606859968142094242921),
  ([9,4], 8806943060384860, 30110219637117773649120),
  ([9,3,1], 410326160656023, 30110219637115972560579),
  ([9,2,2], 4096669913640482, 30110219637115968468099),
  ([9,2,1,1], 8192726160656023, 30110219637115968662139),
  ([9,1,1,1,1], 12707841418450964, 30110219637116054428260)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b13_0_ok : b13_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b13_1 : List Cert := [
  ([8,5], 8847387220337280, 68277142830361800959),
  ([8,4,1], 634914960496024, 68277142036081754378),
  ([8,3,2], 4106300560648043, 68277142034280675098),
  ([8,3,1,1], 4106300560648043, 68277142034276776658),
  ([8,2,2,1], 4300860560648043, 68277142034276767838),
  ([8,2,1,1,1], 12697634960496024, 68277142034362533518),
  ([8,1,1,1,1,1], 17019392070914545, 68277142072185392879),
  ([7,6], 8849921363545700, 155174524910660878),
  ([7,5,1], 850945677296025, 154824247410118657),
  ([7,4,2], 4127234960488044, 154823453130081337),
  ([7,4,1,1], 4127234960488044, 154823453130072517),
  ([7,3,3], 226305488969640, 154823451333076897)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b13_1_ok : b13_1.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b13_2 : List Cert := [
  ([7,3,2,1], 10268560640443, 154823451325085536),
  ([7,3,1,1,1], 12493314960488044, 154823451410860477),
  ([7,2,2,2], 8407042758562485, 154823451325280017),
  ([7,2,2,1,1], 12503042960488044, 154823451410851657),
  ([7,2,1,1,1,1], 17018881677296025, 154823489233710577),
  ([7,1,1,1,1,1,1], 21330969603545706, 7723618886955958),
  ([6,6,1], 32897414425701, 702147171541416),
  ([6,5,2], 4138521741288045, 351869671008456),
  ([6,5,1,1], 4138521741288045, 351869670999636),
  ([6,4,3], 8397849808328064, 351075395045976),
  ([6,4,2,1], 11777424480444, 351075390953055),
  ([6,4,1,1,1], 8397849808328064, 351073675825116)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b13_2_ok : b13_2.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b13_3 : List Cert := [
  ([6,3,3,1], 410113420824445, 351073593940236),
  ([6,3,2,2], 419842624200883, 351073586160555),
  ([6,3,2,1,1], 12288513424480444, 351073671732195),
  ([6,3,1,1,1,1], 17008665741288045, 17513875036356),
  ([6,2,2,2,1], 8612352208328064, 351073671926676),
  ([6,2,2,1,1,1], 17009152141288045, 17513875027536),
  ([6,2,1,1,1,1,1], 25426944077296025, 7373341386413736),
  ([6,1,1,1,1,1,1,1], 17019401344177285, 3251293273907922417),
  ([5,5,3], 226385923377280, 1592174550335),
  ([5,5,2,1], 11366474240462, 1592170457414),
  ([5,5,1,1,1], 8396828365440443, 1592170651895),
  ([5,4,4], 8816718086721661, 799695592295)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b13_3_ok : b13_3.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b13_4 : List Cert := [
  ([5,4,3,1], 410163273920464, 797894503754),
  ([5,4,2,2], 215065798424444, 797886716135),
  ([5,4,2,1,1], 8192563273920464, 39718095674),
  ([5,4,1,1,1,1], 20899892489928064, 16719599073875),
  ([5,3,3,2], 4097050886560883, 794452172855),
  ([5,3,3,1,1], 4106291273760864, 39710308055),
  ([5,3,2,2,1], 8601625673920464, 37998874814),
  ([5,3,2,1,1,1], 21094425670880444, 16719594980954),
  ([5,3,1,1,1,1,1], 25631233286888044, 7372547106376415),
  ([5,2,2,2,2], 9022465472008883, 75821734175),
  ([5,2,2,2,1,1], 20910617609928064, 16717879853015),
  ([5,2,2,1,1,1,1], 25631257606888044, 7372547106367595)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b13_4_ok : b13_4.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b13_5 : List Cert := [
  ([5,2,1,1,1,1,1,1], 29953587203696024, 3251292479627875835),
  ([5,1,1,1,1,1,1,1,1], 12708054160008864, 1433819982721613204156),
  ([4,4,4,1], 11344643537201, 5415519694),
  ([4,4,3,2], 205363270888860, 172117453),
  ([4,4,3,1,1], 4096563271048803, 37909210693),
  ([4,4,2,2,1], 10804490240443, 37994782333),
  ([4,4,2,1,1,1], 8222745731848045, 16717797968134),
  ([4,4,1,1,1,1,1], 24587368964008803, 7372545309371974),
  ([4,3,3,3], 440834755200861, 257883133),
  ([4,3,3,2,1], 8602625283680464, 37994976373),
  ([4,3,3,1,1,1], 16588828288480445, 16717790188453),
  ([4,3,2,2,2], 9052161283680462, 75817641253)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b13_5_ok : b13_5.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b13_6 : List Cert := [
  ([4,3,2,2,1,1], 21125121283520444, 16717875760093),
  ([4,3,2,1,1,1,1], 25640961283520443, 7372545301380613),
  ([4,3,1,1,1,1,1,1], 29954073664328043, 3251292477826796554),
  ([4,2,2,2,2,1], 17235482880328045, 16755698628274),
  ([4,2,2,2,1,1,1], 25632282880328044, 7372545387155554),
  ([4,2,2,1,1,1,1,1], 29954074880328043, 3251292477822898114),
  ([4,2,1,1,1,1,1,1,1], 34265704960176023, 1433819982719812115614),
  ([4,1,1,1,1,1,1,1,1,1], 8401622160640443, 632314612379435341905175),
  ([3,3,3,3,1], 16395343430880403, 38080742493),
  ([3,3,3,2,2], 4547076102424440, 75817835733),
  ([3,3,3,2,1,1], 20910644483224064, 16717875954573),
  ([3,3,3,1,1,1,1], 881689798600041, 7372545301575093)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b13_6_ok : b13_6.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b13_7 : List Cert := [
  ([3,3,2,2,2,1], 17235482883216045, 16755698619453),
  ([3,3,2,2,1,1,1], 25632282883216044, 7372545387146733),
  ([3,3,2,1,1,1,1,1], 29954074883216043, 3251292477822889293),
  ([3,3,1,1,1,1,1,1,1], 21381149824216402, 1433819982719808023133),
  ([3,2,2,2,2,2], 1065042057776101, 33435579597213),
  ([3,2,2,2,2,1,1], 25437775488008025, 7372583210005653),
  ([3,2,2,2,1,1,1,1], 29953615488008024, 3251292477908654973),
  ([3,2,2,1,1,1,1,1,1], 34265705088008023, 1433819982719808217173),
  ([3,2,1,1,1,1,1,1,1,1], 38577285312008022, 632314612379435337812253),
  ([3,1,1,1,1,1,1,1,1,1,1], 4203222160664022, 278850744059330983975017474),
  ([2,2,2,2,2,2,1], 21362281155520500, 7389263090983853),
  ([2,2,2,2,2,1,1,1], 17880706755520480, 3251292515731514333)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b13_7_ok : b13_7.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b13_8 : List Cert := [
  ([2,2,2,2,1,1,1,1,1], 14001282819520460, 1433819982719893983293),
  ([2,2,2,1,1,1,1,1,1,1], 10120864259680440, 632314612379435338006733),
  ([2,2,1,1,1,1,1,1,1,1,1], 6240443213280820, 278850744059330983975008653),
  ([2,1,1,1,1,1,1,1,1,1,1,1], 2360022160664801, 122973178130164963932978621053),
  ([1,1,1,1,1,1,1,1,1,1,1,1,1], 51512022160664820, 54231171555402749094443571883933)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b13_8_ok : b13_8.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d13 : List Cert := b13_0 ++ b13_1 ++ b13_2 ++ b13_3 ++ b13_4 ++ b13_5 ++ b13_6 ++ b13_7 ++ b13_8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d13_shape : d13.map (fun z => z.1) = parts 20 13 13 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d13_ok : d13.all (fun z => decide (good z)) = true := by
  simp only [d13, List.all_append, b13_0_ok, b13_1_ok, b13_2_ok, b13_3_ok, b13_4_ok, b13_5_ok, b13_6_ok, b13_7_ok, b13_8_ok, Bool.and_true]

private def b14_0 : List Cert := [
  ([14], 90770083102493060, 502234879774584859363641919217103527),
  ([13,1], 442504155124641, 1138854602663457730983315009562585),
  ([12,2], 4322925207756220, 2582436740733464242592551051344),
  ([12,1,1], 81931885207756222, 2582436740733464242592551042524),
  ([11,3], 164056685207756040, 5855865625245950663479265783),
  ([11,2,1], 312022160664022, 5855865625245950663475172862),
  ([11,1,1,1], 167936568660387803, 5855865625245950663475367343),
  ([10,4], 176138861207752860, 13278606859968143899229902),
  ([10,3,1], 8207062160656023, 13278606859968142098141361),
  ([10,2,2], 4301519828072083, 13278606859968142094048881),
  ([10,2,1,1], 163855062160656023, 13278606859968142094242921),
  ([10,1,1,1,1], 254156828369019384, 13278606859968142180009042)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b14_0_ok : b14_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b14_1 : List Cert := [
  ([9,5], 176947744407697280, 30110219637912053695701),
  ([9,4,1], 12698326160496024, 30110219637117773649120),
  ([9,3,2], 82126038160648043, 30110219637115972569840),
  ([9,3,1,1], 82126038160648043, 30110219637115968671400),
  ([9,2,2,1], 86017238160648043, 30110219637115968662580),
  ([9,2,1,1,1], 253952726160496024, 30110219637116054428260),
  ([9,1,1,1,1,1], 340387841418290965, 30110219637153877287621),
  ([8,6], 176998427286745700, 68277493107862343180),
  ([8,5,1], 17018914957296025, 68277142830361800959),
  ([8,4,2], 82544700560488044, 68277142036081763639),
  ([8,4,1,1], 82544700560488044, 68277142036081754819),
  ([8,3,3], 82330653446617725, 68277142034284759199)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b14_1_ok : b14_1.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b14_2 : List Cert := [
  ([8,3,2,1], 205372560640443, 68277142034276767838),
  ([8,3,1,1,1], 249866300560488044, 68277142034362542779),
  ([8,2,2,2], 82339896326586545, 68277142034276962319),
  ([8,2,2,1,1], 250060860560488044, 68277142034362533959),
  ([8,2,1,1,1,1], 340377634957296025, 68277142072185392879),
  ([8,1,1,1,1,1,1], 426619392070914146, 68277158752066371080),
  ([7,7], 177001473350914120, 309646902649780339),
  ([7,6,1], 21330945613296026, 155174524910660878),
  ([7,5,2], 82770434957288045, 154824247410127918),
  ([7,5,1,1], 82770434957288045, 154824247410119098),
  ([7,4,3], 167956996240328064, 154823453134165438),
  ([7,4,2,1], 235548560480444, 154823453130072517)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b14_2_ok : b14_2.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b14_3 : List Cert := [
  ([7,4,1,1,1], 167956996240328064, 154823451414944578),
  ([7,3,3,1], 8202268288528485, 154823451333059698),
  ([7,3,2,2], 8396852544832923, 154823451325280017),
  ([7,3,2,1,1], 245770268560480444, 154823451410851657),
  ([7,3,1,1,1,1], 340173314957288045, 154823489233719838),
  ([7,2,2,2,1], 172247044240328064, 154823451411046138),
  ([7,2,2,1,1,1], 340183042957288045, 154823489233711018),
  ([7,2,1,1,1,1,1], 426618881613296026, 7723618886955958),
  ([7,1,1,1,1,1,1,1], 426619400963545706, 3251643551408464639),
  ([6,6,2], 4333698560185702, 702147171550677),
  ([6,6,1,1], 81932418761609702, 702147171541857),
  ([6,5,3], 167978009805128065, 351869675092557)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b14_3_ok : b14_3.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b14_4 : List Cert := [
  ([6,5,2,1], 247297421280445, 351869670999636),
  ([6,5,1,1,1], 167978009805128065, 351869671194117),
  ([6,4,4], 12708407044024082, 351077196134517),
  ([6,4,3,1], 8203265488320464, 351075395045976),
  ([6,4,2,2], 81930269568488904, 351075387258357),
  ([6,4,2,1,1], 163851265488320464, 351073675825116),
  ([6,4,1,1,1,1], 336077849805128065, 17513879120457),
  ([6,3,3,2], 81941017737608904, 351073586160996),
  ([6,3,3,1,1], 81931801737761645, 351073671732636),
  ([6,3,2,2,1], 172032513488320464, 351073671926676),
  ([6,3,2,1,1,1], 339968513421280445, 17513875027536),
  ([6,3,1,1,1,1,1], 508528665741288045, 7373341386422997)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b14_4_ok : b14_4.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b14_5 : List Cert := [
  ([6,2,2,2,2], 12708407046584104, 350355123364938),
  ([6,2,2,2,1,1], 336292352205128065, 17513875222017),
  ([6,2,2,1,1,1,1], 508529152141288045, 7373341386414177),
  ([6,2,1,1,1,1,1,1], 598866944077296025, 3251293273907922417),
  ([6,1,1,1,1,1,1,1,1], 340388054144177285, 1433819983515893250738),
  ([5,5,4], 245986410243377660, 1593975638876),
  ([5,5,3,1], 8203827277120483, 1592174550335),
  ([5,5,2,2], 4301315981288082, 1592170457855),
  ([5,5,2,1,1], 163851827277120483, 1592170651895),
  ([5,5,1,1,1,1], 94618167056328064, 16721400162416),
  ([5,4,4,1], 4118071043680482, 799695592295),
  ([5,4,3,2], 82125849737760864, 797894513015)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b14_5_ok : b14_5.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b14_6 : List Cert := [
  ([5,4,3,1,1], 82125849737760864, 39718104935),
  ([5,4,2,2,1], 86017049737760864, 37998884075),
  ([5,4,2,1,1,1], 417792563273920464, 16719599073875),
  ([5,4,1,1,1,1,1], 512419892489928064, 7372547110460516),
  ([5,3,3,3], 4721666563209282, 794537938976),
  ([5,3,3,2,1], 86026291337760864, 37994985635),
  ([5,3,3,1,1,1], 249866368070561244, 16719591286256),
  ([5,3,2,2,2], 254361625677120483, 75821734175),
  ([5,3,2,2,1,1], 418201625673920464, 16717879853015),
  ([5,3,2,1,1,1,1], 512614425670880444, 7372547106367595),
  ([5,3,1,1,1,1,1,1], 599071233286888044, 3251292479627885096),
  ([5,2,2,2,2,1], 344494617609928065, 16755702712376)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b14_6_ok : b14_6.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b14_7 : List Cert := [
  ([5,2,2,2,1,1,1], 512430617609928064, 7372545391239656),
  ([5,2,2,1,1,1,1,1], 599071257606888044, 3251292479627876276),
  ([5,2,1,1,1,1,1,1,1], 685313587203696024, 1433819982721613204156),
  ([5,1,1,1,1,1,1,1,1,1], 254161622160008864, 632314612379437142993717),
  ([4,4,4,2], 4322816070904022, 5404045315),
  ([4,4,4,1,1], 4321382470904022, 43226904676),
  ([4,4,3,3], 4730907078400462, 257883574),
  ([4,4,3,2,1], 86026292486880864, 37994976814),
  ([4,4,3,1,1,1], 245975091332008044, 16717790188894),
  ([4,4,2,2,2], 12913152071048082, 75817641694),
  ([4,4,2,2,1,1], 81941070087200464, 16717875760534),
  ([4,4,2,1,1,1,1], 340172852487200826, 7372545309354775)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b14_7_ok : b14_7.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b14_8 : List Cert := [
  ([4,4,1,1,1,1,1,1], 328981532163680445, 3251292477830880655),
  ([4,3,3,3,1], 4731907846561224, 38080742494),
  ([4,3,3,2,2], 254362625283840483, 75817835734),
  ([4,3,3,2,1,1], 418202625283680464, 16717875954574),
  ([4,3,3,1,1,1,1], 16650268288480445, 7372545301575094),
  ([4,3,2,2,2,1], 344709121283520445, 16755698619454),
  ([4,3,2,2,1,1,1], 512645121283520444, 7372545387146734),
  ([4,3,2,1,1,1,1,1], 599080961283520443, 3251292477822889294),
  ([4,3,1,1,1,1,1,1,1], 685314073664328043, 1433819982719812124875),
  ([4,2,2,2,2,2], 102412292102880502, 33435579606475),
  ([4,2,2,2,2,1,1], 508755482880328045, 7372583210014915),
  ([4,2,2,2,1,1,1,1], 599072282880328044, 3251292477908664235)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b14_8_ok : b14_8.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b14_9 : List Cert := [
  ([4,2,2,1,1,1,1,1,1], 685314074880328043, 1433819982719808226435),
  ([4,2,1,1,1,1,1,1,1,1], 771545704960176023, 632314612379435341905175),
  ([4,1,1,1,1,1,1,1,1,1,1], 168043222160640443, 278850744059330983979101576),
  ([3,3,3,3,2], 176374785545608860, 75903601854),
  ([3,3,3,3,1,1], 12311118342408462, 16717961720694),
  ([3,3,3,2,2,1], 344494644483224065, 16755698813934),
  ([3,3,3,2,1,1,1], 512430644483224064, 7372545387341214),
  ([3,3,3,1,1,1,1,1], 328981529926584041, 3251292477823083774),
  ([3,3,2,2,2,2], 5122180099544022, 33435579597654),
  ([3,3,2,2,2,1,1], 508755482883216045, 7372583210006094),
  ([3,3,2,2,1,1,1,1], 599072282883216044, 3251292477908655414),
  ([3,3,2,1,1,1,1,1,1], 685314074883216043, 1433819982719808217614)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b14_9_ok : b14_9.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b14_10 : List Cert := [
  ([3,3,1,1,1,1,1,1,1,1], 18299604803216023, 632314612379435337812694),
  ([3,2,2,2,2,2,1], 430941775488008026, 7389263090983854),
  ([3,2,2,2,2,1,1,1], 598877775488008025, 3251292515731514334),
  ([3,2,2,2,1,1,1,1,1], 685313615488008024, 1433819982719893983294),
  ([3,2,2,1,1,1,1,1,1,1], 771545705088008023, 632314612379435338006734),
  ([3,2,1,1,1,1,1,1,1,1,1], 857777285312008022, 278850744059330983975008654),
  ([3,1,1,1,1,1,1,1,1,1,1,1], 84280022160664022, 122973178130164963932978630315),
  ([2,2,2,2,2,2,2], 435048041155520520, 14745090602370494),
  ([2,2,2,2,2,2,1,1], 439154281155520500, 3251309195612492534),
  ([2,2,2,2,2,1,1,1,1], 361944706755520480, 1433819982757716842654),
  ([2,2,2,2,1,1,1,1,1,1], 284337282819520460, 632314612379435423772854),
  ([2,2,2,1,1,1,1,1,1,1,1], 206728864259680440, 278850744059330983975203134)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b14_10_ok : b14_10.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b14_11 : List Cert := [
  ([2,2,1,1,1,1,1,1,1,1,1,1], 129120443213280820, 122973178130164963932978621494),
  ([2,1,1,1,1,1,1,1,1,1,1,1,1], 51512022160664801, 54231171555402749094443571883934),
  ([1,1,1,1,1,1,1,1,1,1,1,1,1,1], 1116472022160664820, 23915946655932612350649615200814454)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b14_11_ok : b14_11.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d14 : List Cert := b14_0 ++ b14_1 ++ b14_2 ++ b14_3 ++ b14_4 ++ b14_5 ++ b14_6 ++ b14_7 ++ b14_8 ++ b14_9 ++ b14_10 ++ b14_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d14_shape : d14.map (fun z => z.1) = parts 20 14 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d14_ok : d14.all (fun z => decide (good z)) = true := by
  simp only [d14, List.all_append, b14_0_ok, b14_1_ok, b14_2_ok, b14_3_ok, b14_4_ok, b14_5_ok, b14_6_ok, b14_7_ok, b14_8_ok, b14_9_ok, b14_10_ok, b14_11_ok, Bool.and_true]

private def b15_0 : List Cert := [
  ([15], 1815401662049861480, 221485581980591922979366086374742658509),
  ([14,1], 8850083102493061, 502234879774584859363641919217103527),
  ([13,2], 86458504155124640, 1138854602663457730983315009571846),
  ([13,1,1], 1638637704155124642, 1138854602663457730983315009563026),
  ([12,3], 3281133704155124440, 2582436740733464242592555135445),
  ([12,2,1], 6456022160664022, 2582436740733464242592551042524),
  ([12,1,1,1], 3358731373207756223, 2582436740733464242592551237005),
  ([11,4], 3522777224155120860, 5855865625245950665280354324),
  ([11,3,1], 164152022160656023, 5855865625245950663479265783),
  ([11,2,2], 86061320134410183, 5855865625245950663475173303),
  ([11,2,1,1], 3277112022160656023, 5855865625245950663475367343),
  ([11,1,1,1,1], 5083136567380387804, 5855865625245950663561133464)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_0_ok : b15_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b15_1 : List Cert := [
  ([10,5], 3538954888155057280, 13278606859968938179276483),
  ([10,4,1], 253967062160496024, 13278606859968143899229902),
  ([10,3,2], 1642521302160648043, 13278606859968142098150622),
  ([10,3,1,1], 1642521302160648043, 13278606859968142094252182),
  ([10,2,2,1], 1720345302160648043, 13278606859968142094243362),
  ([10,2,1,1,1], 5079055062160496024, 13278606859968142180009042),
  ([10,1,1,1,1,1], 6807756828365819385, 13278606859968180002868403),
  ([9,6], 3539968545753945700, 30110219988189554237922),
  ([9,5,1], 340378326157296025, 30110219637912053695701),
  ([9,4,2], 1650894038160488044, 30110219637117773658381),
  ([9,4,1,1], 1650894038160488044, 30110219637117773649561),
  ([9,3,3], 3358925977677178163, 30110219637115976653941)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_1_ok : b15_1.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b15_2 : List Cert := [
  ([9,3,2,1], 4107478160640443, 30110219637115968662580),
  ([9,3,1,1,1], 4997326038160488044, 30110219637116054437521),
  ([9,2,2,2], 1638830745677656963, 30110219637115968857061),
  ([9,2,2,1,1], 5001217238160488044, 30110219637116054428701),
  ([9,2,1,1,1,1], 6807552726157296025, 30110219637153877287621),
  ([9,1,1,1,1,1,1], 8532387841418282966, 30110219653833758265822),
  ([8,7], 3540029467334914120, 68431965485601462641),
  ([8,6,1], 426618914893296026, 68277493107862343180),
  ([8,5,2], 1655408700557288045, 68277142830361810220),
  ([8,5,1,1], 1655408700557288045, 68277142830361801400),
  ([8,4,3], 3359139926160328064, 68277142036085847740),
  ([8,4,2,1], 4710972560480444, 68277142036081754819)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_2_ok : b15_2.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b15_3 : List Cert := [
  ([8,4,1,1,1], 3359139926160328064, 68277142034366626880),
  ([8,3,3,1], 4526114630450083, 68277142034284742000),
  ([8,3,2,2], 167937052163866906, 68277142034276962319),
  ([8,3,2,1,1], 4915405372560480444, 68277142034362533959),
  ([8,3,1,1,1,1], 6803466300557288045, 68277142072185402140),
  ([8,2,2,2,1], 3444940886160328064, 68277142034362728440),
  ([8,2,2,1,1,1], 6803660860557288045, 68277142072185393320),
  ([8,2,1,1,1,1,1], 8532377634893296026, 68277158752066371080),
  ([8,1,1,1,1,1,1,1], 10257019392070914127, 3406115929147584101),
  ([7,7,1], 13161500288514121, 309646902649780339),
  ([7,6,2], 1659730434893288046, 155174524910670139),
  ([7,6,1,1], 1659730434893288046, 155174524910661319)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_3_ok : b15_3.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b15_4 : List Cert := [
  ([7,5,3], 3359560196237128065, 154824247414212019),
  ([7,5,2,1], 4945948557280445, 154824247410119098),
  ([7,5,1,1,1], 3359560196237128065, 154824247410313579),
  ([7,4,4], 3371038772493608923, 154823454935253979),
  ([7,4,3,1], 164065309840320464, 154823453134165438),
  ([7,4,2,2], 1638615119424521646, 154823453126377819),
  ([7,4,2,1,1], 3277025309840320464, 154823451414944578),
  ([7,4,1,1,1,1], 6721556996237128065, 154823489237803939),
  ([7,3,3,2], 1638820354579848865, 154823451325280458),
  ([7,3,3,1,1], 1638636034880488886, 154823451410852098),
  ([7,3,2,2,1], 3440650269840320464, 154823451411046138),
  ([7,3,2,1,1,1], 6799370268557280445, 154823489233711018)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_4_ok : b15_4.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b15_5 : List Cert := [
  ([7,3,1,1,1,1,1], 8532173314893288046, 7723618886965219),
  ([7,2,2,2,2], 3281510991376488924, 154823451496812259),
  ([7,2,2,2,1,1], 6725847044237128065, 154823489233905499),
  ([7,2,2,1,1,1,1], 8532183042893288046, 7723618886956399),
  ([7,2,1,1,1,1,1,1], 11895418881613296026, 3251643551408464639),
  ([7,1,1,1,1,1,1,1,1], 8532388053763545706, 1433820333793393792960),
  ([6,6,3], 90554496067545700, 702147175634778),
  ([6,6,2,1], 4558849488640462, 702147171541857),
  ([6,6,1,1,1], 3358731396108808903, 702147171736338),
  ([6,5,4], 5083167769865928085, 351871476181098),
  ([6,5,3,1], 164086785485120465, 351869675092557),
  ([6,5,2,2], 1638615122060840443, 351869671000077)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_5_ok : b15_5.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b15_6 : List Cert := [
  ([6,5,2,1,1], 3277046785485120465, 351869671194117),
  ([6,5,1,1,1,1], 5083167769865928085, 17515680208998),
  ([6,4,4,1], 253962754752496485, 351077196134517),
  ([6,4,3,2], 1642516994768160864, 351075395055237),
  ([6,4,3,1,1], 1642516994768160864, 351073675834377),
  ([6,4,2,2,1], 1720340994768160864, 351073671935937),
  ([6,4,2,1,1,1], 6717451265485120465, 17513879120457),
  ([6,4,1,1,1,1,1], 10166477849805128065, 7373341390507098),
  ([6,3,3,3], 90522140160329304, 351072042565299),
  ([6,3,3,2,1], 1720525826768160864, 351073671927117),
  ([6,3,3,1,1,1], 331787289795681645, 17513875027977),
  ([6,3,2,2,2], 3281510915971217304, 350355123364938)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_6_ok : b15_6.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b15_7 : List Cert := [
  ([6,3,2,2,1,1], 6725632513485120465, 17513875222017),
  ([6,3,2,1,1,1,1], 10170368513421280445, 7373341386414177),
  ([6,3,1,1,1,1,1,1], 11977328665741288045, 3251293273907931678),
  ([6,2,2,2,2,1], 5169572352265928085, 16757503800918),
  ([6,2,2,2,1,1,1], 10166692352205128065, 7373341386608658),
  ([6,2,2,1,1,1,1,1], 11977329152141288045, 3251293273907922858),
  ([6,2,1,1,1,1,1,1,1], 13706066944077296025, 1433819983515893250738),
  ([6,1,1,1,1,1,1,1,1,1], 6807761622144177285, 632314612380231423040299),
  ([5,5,5], 5243106385923377280, 2388255685457),
  ([5,5,4,1], 94229068941280881, 1593975638876),
  ([5,5,3,2], 1642518041740960883, 1592174559596),
  ([5,5,3,1,1], 1642518041740960883, 1592170661156)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_7_ok : b15_7.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b15_8 : List Cert := [
  ([5,5,2,2,1], 1720342041740960883, 1592170652336),
  ([5,5,2,1,1,1], 4919316995984496024, 16721400162416),
  ([5,5,1,1,1,1,1], 8274360887059688044, 7372548911549057),
  ([5,4,4,2], 86038019910752460, 799695601556),
  ([5,4,4,1,1], 82341401798744404, 43238405516),
  ([5,4,3,3], 3280907316672161643, 794553718397),
  ([5,4,3,2,1], 4107265417608864, 37994976815),
  ([5,4,3,1,1,1], 8274125849737760864, 16719599083136),
  ([5,4,2,2,2], 5001217049740960883, 75821743436),
  ([5,4,2,2,1,1], 8278017049737760864, 16717879862276),
  ([5,4,2,1,1,1,1], 10248192563273920464, 7372547110460516),
  ([5,4,1,1,1,1,1,1], 11981219892489928064, 3251292479631969197)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_8_ok : b15_8.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b15_9 : List Cert := [
  ([5,3,3,3,1], 250275916931208864, 38080751756),
  ([5,3,3,2,2], 5001226291340960883, 75817844996),
  ([5,3,3,2,1,1], 8278026291337760864, 16717875963836),
  ([5,3,3,1,1,1,1], 414925390086408864, 7372547102672897),
  ([5,3,2,2,2,1], 6889881625673920465, 16755702712376),
  ([5,3,2,2,1,1,1], 10248601625673920464, 7372545391239656),
  ([5,3,2,1,1,1,1,1], 11981414425670880444, 3251292479627876276),
  ([5,3,1,1,1,1,1,1,1], 13706271233286888044, 1433819982721613213417),
  ([5,2,2,2,2,2], 3690906214604808903, 33435583690577),
  ([5,2,2,2,2,1,1], 10174894617609928065, 7372583214099017),
  ([5,2,2,2,1,1,1,1], 11981230617609928064, 3251292477912748337),
  ([5,2,2,1,1,1,1,1,1], 13706271257606888044, 1433819982721613204597)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_9_ok : b15_9.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b15_10 : List Cert := [
  ([5,2,1,1,1,1,1,1,1,1], 15430913587203696024, 632314612379437142993717),
  ([5,1,1,1,1,1,1,1,1,1,1], 5083243222160008864, 278850744059330985780190118),
  ([4,4,4,3], 90552347017600443, 258078055),
  ([4,4,4,2,1], 90317926537776403, 37995171295),
  ([4,4,4,1,1,1], 1802650190208800444, 16717790383375),
  ([4,4,3,3,1], 90932763008481222, 38080742935),
  ([4,4,3,2,2], 5001226292487040883, 75817836175),
  ([4,4,3,2,1,1], 8278026292486880864, 16717875955015),
  ([4,4,3,1,1,1,1], 9835120691331848045, 7372545301575535),
  ([4,4,2,2,2,1], 90736743693600443, 16755698619895),
  ([4,4,2,2,1,1,1], 4919521382474568045, 7372545387147175),
  ([4,4,2,1,1,1,1,1], 11636787276871056026, 3251292477830863456)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_10_ok : b15_10.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b15_11 : List Cert := [
  ([4,4,1,1,1,1,1,1,1], 1672625228871208804, 1433819982719816208976),
  ([4,3,3,3,2], 1888871938567040881, 75903601855),
  ([4,3,3,3,1,1], 3285003832323680465, 16717961720695),
  ([4,3,3,2,2,1], 6889882625283680465, 16755698813935),
  ([4,3,3,2,1,1,1], 10248602625283680464, 7372545387341215),
  ([4,3,3,1,1,1,1,1], 2146355260224320823, 3251292477823083775),
  ([4,3,2,2,2,2], 3707740161283680462, 33435579597655),
  ([4,3,2,2,2,1,1], 10175109121283520445, 7372583210006095),
  ([4,3,2,2,1,1,1,1], 11981445121283520444, 3251292477908655415),
  ([4,3,2,1,1,1,1,1,1], 13706280961283520443, 1433819982719808217615),
  ([4,3,1,1,1,1,1,1,1,1], 15430914073664328043, 632314612379435341914436),
  ([4,2,2,2,2,2,1], 8618835482880328046, 7389263090993116)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_11_ok : b15_11.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b15_12 : List Cert := [
  ([4,2,2,2,2,1,1,1], 11977555482880328045, 3251292515731523596),
  ([4,2,2,2,1,1,1,1,1], 13706272282880328044, 1433819982719893992556),
  ([4,2,2,1,1,1,1,1,1,1], 15430914074880328043, 632314612379435338015996),
  ([4,2,1,1,1,1,1,1,1,1,1], 17155545704960176023, 278850744059330983979101576),
  ([4,1,1,1,1,1,1,1,1,1,1,1], 3361080022160640443, 122973178130164963932982714417),
  ([3,3,3,3,3], 3539170817420809280, 113726461215),
  ([3,3,3,3,2,1], 5169787444483232085, 16755784580055),
  ([3,3,3,3,1,1,1], 3789211726080488443, 7372545473107335),
  ([3,3,3,2,2,2], 1822968324102424440, 33435579792135),
  ([3,3,3,2,2,1,1], 10174894644483224065, 7372583210200575),
  ([3,3,3,2,1,1,1,1], 11981230644483224064, 3251292477908849895),
  ([3,3,3,1,1,1,1,1,1], 2082204697728352823, 1433819982719808412095)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_12_ok : b15_12.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b15_13 : List Cert := [
  ([3,3,2,2,2,2,1], 8618835482883216046, 7389263090984295),
  ([3,3,2,2,2,1,1,1], 11977555482883216045, 3251292515731514775),
  ([3,3,2,2,1,1,1,1,1], 13706272282883216044, 1433819982719893983735),
  ([3,3,2,1,1,1,1,1,1,1], 15430914074883216043, 632314612379435338007175),
  ([3,3,1,1,1,1,1,1,1,1,1], 2084909320131224022, 278850744059330983975009095),
  ([3,2,2,2,2,2,2], 512043602057776121, 14745090602370495),
  ([3,2,2,2,2,2,1,1], 11899741775488008026, 3251309195612492535),
  ([3,2,2,2,2,1,1,1,1], 13706077775488008025, 1433819982757716842655),
  ([3,2,2,2,1,1,1,1,1,1], 15430913615488008024, 632314612379435423772855),
  ([3,2,2,1,1,1,1,1,1,1,1], 17155545705088008023, 278850744059330983975203135),
  ([3,2,1,1,1,1,1,1,1,1,1,1], 18880177285312008022, 122973178130164963932978621495),
  ([3,1,1,1,1,1,1,1,1,1,1,1,1], 1689912022160664022, 54231171555402749094443571893196)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_13_ok : b15_13.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b15_14 : List Cert := [
  ([2,2,2,2,2,2,2,1], 10269544041155520520, 3258665023123879175),
  ([2,2,2,2,2,2,1,1,1], 8876914281155520500, 1433819999437597820855),
  ([2,2,2,2,2,1,1,1,1,1], 7325144706755520480, 632314612379473246632215),
  ([2,2,2,2,1,1,1,1,1,1,1], 5772977282819520460, 278850744059330984060969255),
  ([2,2,2,1,1,1,1,1,1,1,1,1], 4220808864259680440, 122973178130164963932978815975),
  ([2,2,1,1,1,1,1,1,1,1,1,1,1], 2668640443213280820, 54231171555402749094443571884375),
  ([2,1,1,1,1,1,1,1,1,1,1,1,1,1], 1116472022160664801, 23915946655932612350649615200814455),
  ([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 24054072022160664820, 10546932475266282046636480303559174215)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15_14_ok : b15_14.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d15 : List Cert := b15_0 ++ b15_1 ++ b15_2 ++ b15_3 ++ b15_4 ++ b15_5 ++ b15_6 ++ b15_7 ++ b15_8 ++ b15_9 ++ b15_10 ++ b15_11 ++ b15_12 ++ b15_13 ++ b15_14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d15_shape : d15.map (fun z => z.1) = parts 20 15 15 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d15_ok : d15.all (fun z => decide (good z)) = true := by
  simp only [d15, List.all_append, b15_0_ok, b15_1_ok, b15_2_ok, b15_3_ok, b15_4_ok, b15_5_ok, b15_6_ok, b15_7_ok, b15_8_ok, b15_9_ok, b15_10_ok, b15_11_ok, b15_12_ok, b15_13_ok, b15_14_ok, Bool.and_true]

private def b16_0 : List Cert := [
  ([16], 36308033240997229900, 97675141653441038033900444091261512405131),
  ([15,1], 177001662049861481, 221485581980591922979366086374742658509),
  ([14,2], 1729170083102493060, 502234879774584859363641919217112788),
  ([14,1,1], 32772754083102493062, 502234879774584859363641919217103968),
  ([13,3], 65622674083102492840, 1138854602663457730983315013655947),
  ([13,2,1], 133432022160664022, 1138854602663457730983315009563026),
  ([13,1,1,1], 67174627464155124643, 1138854602663457730983315009757507),
  ([12,4], 70455544483102488860, 2582436740733464242594356223986),
  ([12,3,1], 3283256022160656023, 2582436740733464242592555135445),
  ([12,2,2], 32772611594525368506, 2582436740733464242592551042965),
  ([12,2,1,1], 65542456022160656023, 2582436740733464242592551237005),
  ([12,1,1,1,1], 101662731347607756224, 2582436740733464242592637003126)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_0_ok : b16_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_1 : List Cert := [
  ([11,5], 70779097763102417280, 5855865625245951459560400905),
  ([11,4,1], 5079352022160496024, 5855865625245950665280354324),
  ([11,3,2], 32850436822160648043, 5855865625245950663479275044),
  ([11,3,1,1], 32850436822160648043, 5855865625245950663475376604),
  ([11,2,2,1], 34406916822160648043, 5855865625245950663475367784),
  ([11,2,1,1,1], 101581112022160496024, 5855865625245950663561133464),
  ([11,1,1,1,1,1], 136155136567316387805, 5855865625245950701383992825),
  ([10,6], 70799370915101145700, 13278606860319215679818704),
  ([10,5,1], 6807567062157296025, 13278606859968938179276483),
  ([10,4,2], 33017881302160488044, 13278606859968143899239163),
  ([10,4,1,1], 33017881302160488044, 13278606859968143899230343),
  ([10,3,3], 36045028866756034588, 13278606859968142102234723)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_1_ok : b16_1.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_2 : List Cert := [
  ([10,3,2,1], 82150102160640443, 13278606859968142094243362),
  ([10,3,1,1,1], 99946521302160488044, 13278606859968142180018303),
  ([10,2,2,2], 1802468866756034588, 13278606859968142094437843),
  ([10,2,2,1,1], 100024345302160488044, 13278606859968142180009483),
  ([10,2,1,1,1,1], 136151055062157296025, 13278606859968180002868403),
  ([10,1,1,1,1,1,1], 170647756828365659386, 13278606859984859883846604),
  ([9,7], 70800589347078914120, 30110374460567293357383),
  ([9,6,1], 8532378326093296026, 30110219988189554237922),
  ([9,5,2], 33108174038157288045, 30110219637912053704962),
  ([9,5,1,1], 33108174038157288045, 30110219637912053696142),
  ([9,4,3], 67182798550160328064, 30110219637117777742482),
  ([9,4,2,1], 94219478160480444, 30110219637117773649561)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_2_ok : b16_2.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_3 : List Cert := [
  ([9,4,1,1,1], 67182798550160328064, 30110219637116058521622),
  ([9,3,3,1], 168141936832178545, 30110219637115976636742),
  ([9,3,2,2], 3358741017942898564, 30110219637115968857061),
  ([9,3,2,1,1], 98308107478160480444, 30110219637116054428701),
  ([9,3,1,1,1,1], 136069326038157288045, 30110219637153877296882),
  ([9,2,2,2,1], 68898817750160328064, 30110219637116054623182),
  ([9,2,2,1,1,1], 136073217238157288045, 30110219637153877288062),
  ([9,2,1,1,1,1,1], 170647552726093296026, 30110219653833758265822),
  ([9,1,1,1,1,1,1,1], 205140387841418282567, 30110227009661269652463),
  ([8,8], 70800660507018282540, 136554284068553144942),
  ([8,7,1], 10257018913613296027, 68431965485601462641),
  ([8,6,2], 33194608700493288046, 68277493107862352441)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_3_ok : b16_3.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_4 : List Cert := [
  ([8,6,1,1], 33194608700493288046, 68277493107862343621),
  ([8,5,3], 67191203926157128065, 68277142830365894321),
  ([8,5,2,1], 98918972557280445, 68277142830361801400),
  ([8,5,1,1,1], 67191203926157128065, 68277142830361995881),
  ([8,4,4], 37692027398854561723, 68277142037886936281),
  ([8,4,3,1], 3281306198160320464, 68277142036085847740),
  ([8,4,2,2], 32772301908624032467, 68277142036078060121),
  ([8,4,2,1,1], 65540506198160320464, 68277142034366626880),
  ([8,4,1,1,1,1], 134431139926157128065, 68277142072189486241),
  ([8,3,3,2], 32850330654800480946, 68277142034276962760),
  ([8,3,3,1,1], 1720730189187866047, 68277142034362534400),
  ([8,3,2,2,1], 68813005398160320464, 68277142034362728440)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_4_ok : b16_4.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_5 : List Cert := [
  ([8,3,2,1,1,1], 135987405372557280445, 68277142072185393320),
  ([8,3,1,1,1,1,1], 170643466300493288046, 68277158752066380341),
  ([8,2,2,2,2], 65544817235404960927, 68277142034448494561),
  ([8,2,2,2,1,1], 134516940886157128065, 68277142072185587801),
  ([8,2,2,1,1,1,1], 170643660860493288046, 68277158752066371521),
  ([8,2,1,1,1,1,1,1], 205140377633613296027, 3406115929147584101),
  ([8,1,1,1,1,1,1,1,1], 205140388044870914127, 1433974806171132912422),
  ([7,7,2], 1733481523203714122, 309646902649789600),
  ([7,7,1,1], 32772969527232194122, 309646902649780780),
  ([7,6,3], 67195720196173128066, 155174524914754240),
  ([7,6,2,1], 103249948493280446, 155174524910661319),
  ([7,6,1,1,1], 67195720196173128066, 155174524910855800)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_5_ok : b16_5.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_6 : List Cert := [
  ([7,5,4], 101663355397513928085, 154824249215300560),
  ([7,5,3,1], 3281735709837120465, 154824247414212019),
  ([7,5,2,2], 32772301906003217285, 154824247410119539),
  ([7,5,2,1,1], 65540935709837120465, 154824247410313579),
  ([7,5,1,1,1,1], 101663355397513928085, 154823491038892480),
  ([7,4,4,1], 254177309760184886, 154823454935253979),
  ([7,4,3,2], 32850339895440160864, 154823453134174699),
  ([7,4,3,1,1], 32850339895440160864, 154823451414953839),
  ([7,4,2,2,1], 34406819895440160864, 154823451411055399),
  ([7,4,2,1,1,1], 134349025309837120465, 154823489237803939),
  ([7,4,1,1,1,1,1], 170561556996173128066, 7723618891049320),
  ([7,3,3,3], 67178516532870409703, 154823451325474939)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_6_ok : b16_6.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_7 : List Cert := [
  ([7,3,3,2,1], 34410516535440160864, 154823451411046579),
  ([7,3,3,1,1,1], 98386166274576329666, 154823489233711459),
  ([7,3,2,2,2], 99955097628352329706, 154823451496812259),
  ([7,3,2,2,1,1], 134512650269837120465, 154823489233905499),
  ([7,3,2,1,1,1,1], 170639370268493280446, 7723618886956399),
  ([7,3,1,1,1,1,1,1], 237908173314893288046, 3251643551408473900),
  ([7,2,2,2,2,1], 103391447045513928085, 154823489319671620),
  ([7,2,2,2,1,1,1], 170565847044173128066, 7723618887150880),
  ([7,2,2,1,1,1,1,1], 237908183042893288046, 3251643551408465080),
  ([7,2,1,1,1,1,1,1,1], 274039418881613296026, 1433820333793393792960),
  ([7,1,1,1,1,1,1,1,1,1], 170647761621763545706, 632314612730508923582521),
  ([6,6,4], 98394565196867554060, 702148976723319)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_7_ok : b16_7.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_8 : List Cert := [
  ([6,6,3,1], 3281562625552320483, 702147175634778),
  ([6,6,2,2], 1720526978758880485, 702147171542298),
  ([6,6,2,1,1], 65540762625552320483, 702147171736338),
  ([6,6,1,1,1,1], 101662731346256008864, 702147257502459),
  ([6,5,5], 70779126862092840443, 352665756227679),
  ([6,5,4,1], 5079276545545920485, 351871476181098),
  ([6,5,3,2], 32850371074764960865, 351869675101818),
  ([6,5,3,1,1], 32850371074764960865, 351869671203378),
  ([6,5,2,2,1], 34406851074764960865, 351869671194558),
  ([6,5,2,1,1,1], 101581036545545920485, 17515680208998),
  ([6,5,1,1,1,1,1], 201691167769865928085, 7373343191595639),
  ([6,4,4,2], 33017877507910561304, 351077196143778)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_8_ok : b16_8.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_9 : List Cert := [
  ([6,4,4,1,1], 1643131905478601204, 351077196134958),
  ([6,4,3,3], 67178518018624177304, 351075399139338),
  ([6,4,3,2,1], 82145308368008864, 351073671927117),
  ([6,4,3,1,1,1], 132714516994764960865, 17513879129718),
  ([6,4,2,2,2], 1814732829577928085, 350355123374199),
  ([6,4,2,2,1,1], 132792340994764960865, 17513875231278),
  ([6,4,2,1,1,1,1], 203325451265485120465, 7373341390507098),
  ([6,4,1,1,1,1,1,1], 239542477849805128065, 3251293273912015779),
  ([6,3,3,3,1], 68894926338624177304, 351072042565299),
  ([6,3,3,2,2], 65626318339904184904, 350355123365379),
  ([6,3,3,2,1,1], 132792525826764960865, 17513875222458),
  ([6,3,3,1,1,1,1], 3690702849472329666, 7373341386414618)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_9_ok : b16_9.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_10 : List Cert := [
  ([6,3,2,2,2,1], 103391232513545920485, 16757503800918),
  ([6,3,2,2,1,1,1], 203333632513485120465, 7373341386608658),
  ([6,3,2,1,1,1,1,1], 239546368513421280445, 3251293273907922858),
  ([6,3,1,1,1,1,1,1,1], 274121328665741288045, 1433819983515893259999),
  ([6,2,2,2,2,2], 106672353310720177304, 33437384779119),
  ([6,2,2,2,2,1,1], 201777572352265928085, 7372585015187559),
  ([6,2,2,2,1,1,1,1], 239542692352205128065, 3251293273908117339),
  ([6,2,2,1,1,1,1,1,1], 274121329152141288045, 1433819983515893251179),
  ([6,2,1,1,1,1,1,1,1,1], 308618066944077296025, 632314612380231423040299),
  ([6,1,1,1,1,1,1,1,1,1,1], 136155243222144177285, 278850744059331780060236700),
  ([5,5,5,1], 332217861190744081, 2388255685457),
  ([5,5,4,2], 32935967769804961282, 1593975648137)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_10_ok : b16_10.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_11 : List Cert := [
  ([5,5,4,1,1], 32935967769804961282, 1593975639317),
  ([5,5,3,3], 3362838530633929660, 1592178643697),
  ([5,5,3,2,1], 82146817420808883, 1592170635137),
  ([5,5,3,1,1,1], 99942626868496160864, 16721400171677),
  ([5,5,2,2,2], 1802466305484976083, 75825827537),
  ([5,5,2,2,1,1], 5005323289804961245, 16721400162857),
  ([5,5,2,1,1,1,1], 132718623235984008866, 7372548911549057),
  ([5,5,1,1,1,1,1,1], 32957081655116960867, 3251292481433057738),
  ([5,4,4,3], 3359345692170256460, 799699685657),
  ([5,4,4,2,1], 86047746633624444, 43226904677),
  ([5,4,4,1,1,1], 3367118361741121225, 16719603167237),
  ([5,4,3,3,1], 1646623234633609244, 38080742936)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_11_ok : b16_11.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_12 : List Cert := [
  ([5,4,3,2,2], 98308107265420808883, 75817836176),
  ([5,4,3,2,1,1], 163844107265417608864, 16717875955016),
  ([5,4,3,1,1,1,1], 204882125849737760864, 7372547110469777),
  ([5,4,2,2,2,1], 137711617049737760865, 16755702721637),
  ([5,4,2,2,1,1,1], 204886017049737760864, 7372545391248917),
  ([5,4,2,1,1,1,1,1], 239624192563273920464, 3251292479631969197),
  ([5,4,1,1,1,1,1,1,1], 274125219892489928064, 1433819982721617297518),
  ([5,3,3,3,2], 67342346317004961282, 75903611117),
  ([5,3,3,3,1,1], 167284737562889761244, 16717961729957),
  ([5,3,3,2,2,1], 137711626291337760865, 16755698823197),
  ([5,3,3,2,1,1,1], 204886026291337760864, 7372545387350477),
  ([5,3,3,1,1,1,1,1], 132964352666902561245, 3251292479624181578)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_12_ok : b16_12.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_13 : List Cert := [
  ([5,3,2,2,2,2], 106914201625677120483, 33435583690577),
  ([5,3,2,2,2,1,1], 203497881625673920465, 7372583214099017),
  ([5,3,2,2,1,1,1,1], 239624601625673920464, 3251292477912748337),
  ([5,3,2,1,1,1,1,1,1], 274125414425670880444, 1433819982721613204597),
  ([5,3,1,1,1,1,1,1,1,1], 308618271233286888044, 632314612379437143002978),
  ([5,2,2,2,2,2,1], 172376494617609928066, 7389263095077218),
  ([5,2,2,2,2,1,1,1], 239550894617609928065, 3251292515735607698),
  ([5,2,2,2,1,1,1,1,1], 274125230617609928064, 1433819982719898076658),
  ([5,2,2,1,1,1,1,1,1,1], 308618271257606888044, 632314612379437142994158),
  ([5,2,1,1,1,1,1,1,1,1,1], 343110913587203696024, 278850744059330985780190118),
  ([5,1,1,1,1,1,1,1,1,1,1,1], 101665080022160008864, 122973178130164963934783802959),
  ([4,4,4,4], 1815142965952168860, 343844176)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_13_ok : b16_13.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_14 : List Cert := [
  ([4,4,4,3,1], 3281132646473936023, 38080937416),
  ([4,4,4,2,2], 65634715673673928803, 75818030656),
  ([4,4,4,2,1,1], 167121122818563680444, 16717876149496),
  ([4,4,4,1,1,1,1], 131162133122624968043, 7372545301770016),
  ([4,4,3,3,2], 67342346318090241282, 75903602296),
  ([4,4,3,3,1,1], 167280856577286881224, 16717961721136),
  ([4,4,3,2,2,1], 137711626292486880865, 16755698814376),
  ([4,4,3,2,1,1,1], 204886026292486880864, 7372545387341656),
  ([4,4,3,1,1,1,1,1], 234311885364608960444, 3251292477823084216),
  ([4,4,2,2,2,2], 39731640346889920485, 33435579598096),
  ([4,4,2,2,2,1,1], 9924660250893120464, 7372583210006536),
  ([4,4,2,2,1,1,1,1], 134353162369286880467, 3251292477908655856)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_14_ok : b16_14.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_15 : List Cert := [
  ([4,4,2,1,1,1,1,1,1], 8373719065731688048, 1433819982719816191777),
  ([4,4,1,1,1,1,1,1,1,1], 143286947867008800448, 632314612379435345998537),
  ([4,3,3,3,3], 5251103283459521281, 113726461216),
  ([4,3,3,3,2,1], 103395738625283840485, 16755784580056),
  ([4,3,3,3,1,1,1], 6803476512198560866, 7372545473107336),
  ([4,3,3,2,2,2], 106914202625283840483, 33435579792136),
  ([4,3,3,2,2,1,1], 203497882625283680465, 7372583210200576),
  ([4,3,3,2,1,1,1,1], 239624602625283680464, 3251292477908849896),
  ([4,3,3,1,1,1,1,1,1], 109954252835968160445, 1433819982719808412096),
  ([4,3,2,2,2,2,1], 172376709121283520446, 7389263090984296),
  ([4,3,2,2,2,1,1,1], 239551109121283520445, 3251292515731514776),
  ([4,3,2,2,1,1,1,1,1], 274125445121283520444, 1433819982719893983736)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_15_ok : b16_15.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_16 : List Cert := [
  ([4,3,2,1,1,1,1,1,1,1], 308618280961283520443, 632314612379435338007176),
  ([4,3,1,1,1,1,1,1,1,1,1], 343110914073664328043, 278850744059330983979110837),
  ([4,2,2,2,2,2,2], 42603522180102880522, 14745090602379757),
  ([4,2,2,2,2,2,1,1], 237994835482880328046, 3251309195612501797),
  ([4,2,2,2,2,1,1,1,1], 274121555482880328045, 1433819982757716851917),
  ([4,2,2,2,1,1,1,1,1,1], 308618272282880328044, 632314612379435423782117),
  ([4,2,2,1,1,1,1,1,1,1,1], 343110914074880328043, 278850744059330983975212397),
  ([4,2,1,1,1,1,1,1,1,1,1,1], 377603545704960176023, 122973178130164963932982714417),
  ([4,1,1,1,1,1,1,1,1,1,1,1,1], 67225912022160640443, 54231171555402749094443575977298),
  ([3,3,3,3,3,1], 36372716622348840043, 16793607439416),
  ([3,3,3,3,2,2], 70869240321545608860, 33435665558256),
  ([3,3,3,3,2,1,1], 201777787444483232085, 7372583295966696)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_16_ok : b16_16.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_17 : List Cert := [
  ([3,3,3,3,1,1,1,1], 239391334913539544860, 3251292477994616016),
  ([3,3,3,2,2,2,1], 172376494644483224066, 7389263091178776),
  ([3,3,3,2,2,1,1,1], 239550894644483224065, 3251292515731709256),
  ([3,3,3,2,1,1,1,1,1], 274125230644483224064, 1433819982719894178216),
  ([3,3,3,1,1,1,1,1,1,1], 133456547843078600407, 632314612379435338201656),
  ([3,3,2,2,2,2,2], 2131007620099544022, 14745090602370936),
  ([3,3,2,2,2,2,1,1], 237994835482883216046, 3251309195612492976),
  ([3,3,2,2,2,1,1,1,1], 274121555482883216045, 1433819982757716843096),
  ([3,3,2,2,1,1,1,1,1,1], 308618272282883216044, 632314612379435423773296),
  ([3,3,2,1,1,1,1,1,1,1,1], 343110914074883216043, 278850744059330983975203576),
  ([3,3,1,1,1,1,1,1,1,1,1,1], 80545280522560248406, 122973178130164963932978621936),
  ([3,2,2,2,2,2,2,1], 206869341775488008027, 3258665023123879176)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_17_ok : b16_17.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_18 : List Cert := [
  ([3,2,2,2,2,2,1,1,1], 274043741775488008026, 1433819999437597820856),
  ([3,2,2,2,2,1,1,1,1,1], 308618077775488008025, 632314612379473246632216),
  ([3,2,2,2,1,1,1,1,1,1,1], 343110913615488008024, 278850744059330984060969256),
  ([3,2,2,1,1,1,1,1,1,1,1,1], 377603545705088008023, 122973178130164963932978815976),
  ([3,2,1,1,1,1,1,1,1,1,1,1,1], 412096177285312008022, 54231171555402749094443571884376),
  ([3,1,1,1,1,1,1,1,1,1,1,1,1,1], 33884472022160664022, 23915946655932612350649615200823717),
  ([2,2,2,2,2,2,2,2], 208511848041155520540, 6502584955645387856),
  ([2,2,2,2,2,2,2,1,1], 210154344041155520520, 1433827355265109207496),
  ([2,2,2,2,2,2,1,1,1,1], 179270514281155520500, 632314612396153127610416),
  ([2,2,2,2,2,1,1,1,1,1,1], 148227544706755520480, 278850744059331021883828616),
  ([2,2,2,2,1,1,1,1,1,1,1,1], 117184177282819520460, 122973178130164963933064582096),
  ([2,2,2,1,1,1,1,1,1,1,1,1,1], 86140808864259680440, 54231171555402749094443572078856)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_18_ok : b16_18.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b16_19 : List Cert := [
  ([2,2,1,1,1,1,1,1,1,1,1,1,1,1], 55097440443213280820, 23915946655932612350649615200814896),
  ([2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 24054072022160664801, 10546932475266282046636480303559174216),
  ([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 515574072022160664820, 4651197221592430382566687813869595828816)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16_19_ok : b16_19.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d16 : List Cert := b16_0 ++ b16_1 ++ b16_2 ++ b16_3 ++ b16_4 ++ b16_5 ++ b16_6 ++ b16_7 ++ b16_8 ++ b16_9 ++ b16_10 ++ b16_11 ++ b16_12 ++ b16_13 ++ b16_14 ++ b16_15 ++ b16_16 ++ b16_17 ++ b16_18 ++ b16_19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d16_shape : d16.map (fun z => z.1) = parts 20 16 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d16_ok : d16.all (fun z => decide (good z)) = true := by
  unfold d16
  exact appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (b16_0_ok) b16_1_ok) b16_2_ok) b16_3_ok) b16_4_ok) b16_5_ok) b16_6_ok) b16_7_ok) b16_8_ok) b16_9_ok) b16_10_ok) b16_11_ok) b16_12_ok) b16_13_ok) b16_14_ok) b16_15_ok) b16_16_ok) b16_17_ok) b16_18_ok) b16_19_ok

private def b17_0 : List Cert := [
  ([17], 726160664819944598320, 43074737469167497772950095844246326970664993),
  ([16,1], 3540033240997229901, 97675141653441038033900444091261512405131),
  ([15,2], 34583401662049861480, 221485581980591922979366086374742667770),
  ([15,1,1], 655455081662049861482, 221485581980591922979366086374742658950),
  ([14,3], 1312453481662049861240, 502234879774584859363641919221196889),
  ([14,2,1], 2754872022160664022, 502234879774584859363641919217103968),
  ([14,1,1,1], 1343492549283102493063, 502234879774584859363641919217298449),
  ([13,4], 1409110889662049856860, 1138854602663457730983316814744488),
  ([13,3,1], 65669432022160656023, 1138854602663457730983315013655947),
  ([13,2,2], 34444312100641792066, 1138854602663457730983315009563467),
  ([13,2,1,1], 1310853432022160656023, 1138854602663457730983315009757507),
  ([13,1,1,1,1], 2033254626952155124644, 1138854602663457730983315095523628)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_0_ok : b17_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_1 : List Cert := [
  ([12,5], 1415581955262049777280, 2582436740733464243388636270567),
  ([12,4,1], 101587256022160496024, 2582436740733464242594356223986),
  ([12,3,2], 657008952022160648043, 2582436740733464242592555144706),
  ([12,3,1,1], 657008952022160648043, 2582436740733464242592551246266),
  ([12,2,2,1], 688138552022160648043, 2582436740733464242592551237446),
  ([12,2,1,1,1], 2031622456022160496024, 2582436740733464242592637003126),
  ([12,1,1,1,1,1], 2723102731346327756225, 2582436740733464242630459862487),
  ([11,6], 1415987418302048345700, 5855865625246301737060943126),
  ([11,5,1], 136151352022157296025, 5855865625245951459560400905),
  ([11,4,2], 660357636822160488044, 5855865625245950665280363585),
  ([11,4,1,1], 660357636822160488044, 5855865625245950665280354765),
  ([11,3,3], 720900527621787082541, 5855865625245950663483359145)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_1_ok : b17_1.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_2 : List Cert := [
  ([11,3,2,1], 1643012822160640443, 5855865625245950663475367784),
  ([11,3,1,1,1], 1998930436822160488044, 5855865625245950663561142725),
  ([11,2,2,2], 655532278349465962549, 5855865625245950663475562265),
  ([11,2,2,1,1], 2000486916822160488044, 5855865625245950663561133905),
  ([11,2,1,1,1,1], 2723021112022157296025, 5855865625245950701383992825),
  ([11,1,1,1,1,1,1], 3412955136567313187806, 5855865625245967381264971026),
  ([10,7], 1416011786942022914120, 13278607014791593418938165),
  ([10,6,1], 170647567062093296026, 13278606860319215679818704),
  ([10,5,2], 662163481302157288045, 13278606859968938179285744),
  ([10,5,1,1], 662163481302157288045, 13278606859968938179276924),
  ([10,4,3], 1343655971542160328064, 13278606859968143903323264),
  ([10,4,2,1], 1884390102160480444, 13278606859968143899230343)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_2_ok : b17_2.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_3 : List Cert := [
  ([10,4,1,1,1], 1343655971542160328064, 13278606859968142184102404),
  ([10,3,3,1], 32932261438993282427, 13278606859968142102217524),
  ([10,3,2,2], 67174820568336657327, 13278606859968142094437843),
  ([10,3,2,1,1], 1966162150102160480444, 13278606859968142180009483),
  ([10,3,1,1,1,1], 2721386521302157288045, 13278606859968180002877664),
  ([10,2,2,2,1], 1377976355542160328064, 13278606859968142180203964),
  ([10,2,2,1,1,1], 2721464345302157288045, 13278606859968180002868844),
  ([10,2,1,1,1,1,1], 3412951055062093296026, 13278606859984859883846604),
  ([10,1,1,1,1,1,1,1], 4102807756828365651387, 13278606867340687395233245),
  ([9,8], 1416013210147978282540, 30178496779150245039684),
  ([9,7,1], 205140378324813296027, 30110374460567293357383),
  ([9,6,2], 663892174038093288046, 30110219988189554247183)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_3_ok : b17_3.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_4 : List Cert := [
  ([9,6,1,1], 663892174038093288046, 30110219988189554238363),
  ([9,5,3], 1343824078550157128065, 30110219637912057789063),
  ([9,5,2,1], 1978379478157280445, 30110219637912053696142),
  ([9,5,1,1,1], 1343824078550157128065, 30110219637912053890623),
  ([9,4,4], 660451748024851217301, 30110219637119578831023),
  ([9,4,3,1], 65626123990160320464, 30110219637117777742482),
  ([9,4,2,2], 655446047821079216528, 30110219637117769954863),
  ([9,4,2,1,1], 1310810123990160320464, 30110219637116058521622),
  ([9,4,1,1,1,1], 2688622798550157128065, 30110219637153881380983),
  ([9,3,3,2], 32858337459459563323, 30110219637115968857502),
  ([9,3,3,1,1], 655450318342490112927, 30110219637116054429142),
  ([9,3,2,2,1], 1376260107990160320464, 30110219637116054623182)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_4_ok : b17_4.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_5 : List Cert := [
  ([9,3,2,1,1,1], 2719748107478157280445, 30110219637153877288062),
  ([9,3,1,1,1,1,1], 3412869326038093288046, 30110219653833758275083),
  ([9,2,2,2,2], 758579630771459699306, 30110219637116140389303),
  ([9,2,2,2,1,1], 2690338817750157128065, 30110219637153877482543),
  ([9,2,2,1,1,1,1], 3412873217238093288046, 30110219653833758266263),
  ([9,2,1,1,1,1,1,1], 4102807552724813296027, 30110227009661269652463),
  ([9,1,1,1,1,1,1,1,1], 4792660387841418282548, 1502097124754084594724),
  ([8,8,1], 5264661045770282541, 136554284068553144942),
  ([8,7,2], 665617008699213288047, 68431965485601471902),
  ([8,7,1,1], 665617008699213288047, 68431965485601463082),
  ([8,6,3], 1343914403926093128066, 68277493107866436542),
  ([8,6,2,1], 2064998972493280446, 68277493107862343621)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_5_ok : b17_5.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_6 : List Cert := [
  ([8,6,1,1,1], 1343914403926093128066, 68277493107862538102),
  ([8,5,4], 2033267107951753928085, 68277142832166982862),
  ([8,5,3,1], 65634714198157120465, 68277142830365894321),
  ([8,5,2,2], 655442751028813816043, 68277142830361801841),
  ([8,5,2,1,1], 1310818714198157120465, 68277142830361995881),
  ([8,5,1,1,1,1], 2033267107951753928085, 68277142073990574782),
  ([8,4,4,1], 3371214391181960406, 68277142037886936281),
  ([8,4,3,2], 657006797910160160864, 68277142036085857001),
  ([8,4,3,1,1], 657006797910160160864, 68277142034366636141),
  ([8,4,2,2,1], 688136397910160160864, 68277142034362737701),
  ([8,4,2,1,1,1], 2686980506198157120465, 68277142072189486241),
  ([8,4,1,1,1,1,1], 3411231139926093128066, 68277158752070464442)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_6_ok : b17_6.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_7 : List Cert := [
  ([8,3,3,3], 1343570330655043218467, 68277142034277157241),
  ([8,3,3,2,1], 688210330710160160864, 68277142034362728881),
  ([8,3,3,1,1,1], 37765530214537794507, 68277142072185393761),
  ([8,3,2,2,2], 655618458649814730086, 68277142034448494561),
  ([8,3,2,2,1,1], 2690253005398157120465, 68277142072185587801),
  ([8,3,2,1,1,1,1], 3412787405372493280446, 68277158752066371521),
  ([8,3,1,1,1,1,1,1], 4102803466299213288047, 3406115929147593362),
  ([8,2,2,2,2,1], 2067828940911753928085, 68277142072271353922),
  ([8,2,2,2,1,1,1], 3411316940886093128066, 68277158752066566002),
  ([8,2,2,1,1,1,1,1], 4102803660859213288047, 3406115929147584542),
  ([8,2,1,1,1,1,1,1,1], 5448020377633613296027, 1433974806171132912422),
  ([8,1,1,1,1,1,1,1,1,1], 4102807761612870914127, 632314767202886662701983)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_7_ok : b17_7.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_8 : List Cert := [
  ([7,7,3], 36221801473350914120, 309646902653873701),
  ([7,7,2,1], 1827880989840640462, 309646902649780780),
  ([7,7,1,1,1], 1343492559954176178123, 309646902649975261),
  ([7,6,4], 2033275515397449928086, 155174526715842781),
  ([7,6,3,1], 65639239709773120466, 155174524914754240),
  ([7,6,2,2], 655446427780038410485, 155174524910661760),
  ([7,6,2,1,1], 1310823239709773120466, 155174524910855800),
  ([7,6,1,1,1,1], 2033275515397449928086, 155174524996621921),
  ([7,5,5], 2723103355397520328083, 154825043495347141),
  ([7,5,4,1], 101585530911113920485, 154824249215300560),
  ([7,5,3,2], 657007421495436960865, 154824247414221280),
  ([7,5,3,1,1], 657007421495436960865, 154824247410322840)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_8_ok : b17_8.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_9 : List Cert := [
  ([7,5,2,2,1], 688137021495436960865, 154824247410314020),
  ([7,5,2,1,1,1], 2031620730911113920485, 154823491038892480),
  ([7,5,1,1,1,1,1], 3378463355397449928086, 7723620692137861),
  ([7,4,4,2], 657244570702409808044, 154823454935263240),
  ([7,4,4,1,1], 36049510991367049306, 154823454935254420),
  ([7,4,3,3], 36208865869126561723, 154823453138258800),
  ([7,4,3,2,1], 1642906167440008864, 154823451411046579),
  ([7,4,3,1,1,1], 2654290339895436960865, 154823489237813200),
  ([7,4,2,2,2], 36049520719369778124, 154823451496821520),
  ([7,4,2,2,1,1], 2655846819895436960865, 154823489233914760),
  ([7,4,2,1,1,1,1], 3411149025309773120466, 7723618891049320),
  ([7,4,1,1,1,1,1,1], 4758081556996173128066, 3251643551412558001)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_9_ok : b17_9.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_10 : List Cert := [
  ([7,3,3,3,1], 657166746627847049306, 154823451411241060),
  ([7,3,3,2,2], 34574950455369760924, 154823451496812700),
  ([7,3,3,2,1,1], 2655850516535436960865, 154823489233905940),
  ([7,3,3,1,1,1,1], 1999261736988169778086, 7723618886956840),
  ([7,3,2,2,2,1], 2067824650271113920485, 154823489319671620),
  ([7,3,2,2,1,1,1], 3411312650269773120466, 7723618887150880),
  ([7,3,2,1,1,1,1,1], 4758159370268493280446, 3251643551408465080),
  ([7,3,1,1,1,1,1,1,1], 5480788173314893288046, 1433820333793393802221),
  ([7,2,2,2,2,2], 39494277150860809306, 154506609403945162),
  ([7,2,2,2,2,1,1], 3380191447045449928086, 7723618972917001),
  ([7,2,2,2,1,1,1,1], 4758085847044173128066, 3251643551408659561),
  ([7,2,2,1,1,1,1,1,1], 5480788183042893288046, 1433820333793393793401)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_10_ok : b17_10.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_11 : List Cert := [
  ([7,2,1,1,1,1,1,1,1,1], 6172279418881613296026, 632314612730508923582521),
  ([7,1,1,1,1,1,1,1,1,1,1], 3412955243221763545706, 278850744059682057560778922),
  ([6,6,5], 2097242574438467561280, 702943256769900),
  ([6,6,4,1], 101585746945609920504, 702148976723319),
  ([6,6,3,2], 657007258114832160883, 702147175644039),
  ([6,6,3,1,1], 657007258114832160883, 702147171745599),
  ([6,6,2,2,1], 688136858114832160883, 702147171736779),
  ([6,6,2,1,1,1], 2031620946945609920504, 702147257502459),
  ([6,6,1,1,1,1,1], 2659132242483587521285, 7374137471642220),
  ([6,5,5,1], 37692252215104330083, 352665756227679),
  ([6,5,4,2], 660357560834825760885, 351871476190359),
  ([6,5,4,1,1], 660357560834825760885, 351871476181539)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_11_ok : b17_11.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_12 : List Cert := [
  ([6,5,3,3], 721060056069312650062, 351869679185919),
  ([6,5,3,2,1], 1642946588364808865, 351869671194558),
  ([6,5,3,1,1,1], 1998930360834825760885, 17515680218259),
  ([6,5,2,2,2], 34578432568515696104, 351868041832740),
  ([6,5,2,2,1,1], 2000486840834825760885, 17515680209439),
  ([6,5,2,1,1,1,1], 4033741036545545920485, 7373343191595639),
  ([6,5,1,1,1,1,1,1], 4789211167769865928085, 3251293275713104320),
  ([6,4,4,3], 721141985843395217304, 351077200227879),
  ([6,4,4,2,1], 1720954932675217304, 351077196117759),
  ([6,4,4,1,1,1], 1343655977012681792045, 17513883213819),
  ([6,4,3,3,1], 32932259892675217304, 351072042565299),
  ([6,4,3,2,2], 34406840349571217285, 350355123365379)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_12_ok : b17_12.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_13 : List Cert := [
  ([6,4,3,2,1,1], 2621522145308364808865, 17513875222458),
  ([6,4,3,1,1,1,1], 4064874516994764960865, 7373341390516359),
  ([6,4,2,2,2,1], 2066104340994825760885, 16757503810179),
  ([6,4,2,2,1,1,1], 4064952340994764960865, 7373341386617919),
  ([6,4,2,1,1,1,1,1], 4790845451265485120465, 3251293273912015779),
  ([6,4,1,1,1,1,1,1,1], 5482422477849805128065, 1433819983515897344100),
  ([6,3,3,3,2], 32858338871043217304, 350353408237440),
  ([6,3,3,3,1,1], 2688778251827264177285, 17512245860640),
  ([6,3,3,2,2,1], 2066104525826825760885, 16757503801359),
  ([6,3,3,2,1,1,1], 4064952525826764960865, 7373341386609099),
  ([6,3,3,1,1,1,1,1], 3970170891290051521285, 3251293273907923299),
  ([6,3,2,2,2,2], 2724831232513609920504, 33437384779119)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_13_ok : b17_13.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_14 : List Cert := [
  ([6,3,2,2,2,1,1], 4035551232513545920485, 7372585015187559),
  ([6,3,2,2,1,1,1,1], 4790853632513485120465, 3251293273908117339),
  ([6,3,2,1,1,1,1,1,1], 5482426368513421280445, 1433819983515893251179),
  ([6,3,1,1,1,1,1,1,1,1], 6172361328665741288045, 632314612380231423049560),
  ([6,2,2,2,2,2,1], 3445809572352265928086, 7389264896165760),
  ([6,2,2,2,2,1,1,1], 4789297572352265928085, 3251292517536696240),
  ([6,2,2,2,1,1,1,1,1], 5482422692352205128065, 1433819983515893445660),
  ([6,2,2,1,1,1,1,1,1,1], 6172361329152141288045, 632314612380231423040740),
  ([6,2,1,1,1,1,1,1,1,1,1], 6862218066944077296025, 278850744059331780060236700),
  ([6,1,1,1,1,1,1,1,1,1,1,1], 2723105080022144177285, 122973178130164964729063849541),
  ([5,5,5,2], 34742886430858080482, 2388255694718),
  ([5,5,5,1,1], 655450769409418112022, 2388255685898)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_14_ok : b17_14.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_15 : List Cert := [
  ([5,5,4,3], 67182827572685129280, 1593979732238),
  ([5,5,4,2,1], 1802476545484809282, 1593975613298),
  ([5,5,4,1,1,1], 720978361345488017224, 16721404255778),
  ([5,5,3,3,1], 65618145309581120483, 1588833730139),
  ([5,5,3,2,2], 36045026305484808883, 75825810338),
  ([5,5,3,2,1,1], 32932076035980816465, 16721400145658),
  ([5,5,3,1,1,1,1], 659132447308944321224, 7372548911558318),
  ([5,5,2,2,2,1], 36212777474825928065, 16755706805738),
  ([5,5,2,2,1,1,1], 36147231769805280446, 7372548911549498),
  ([5,5,2,1,1,1,1,1], 133292063820880009246, 3251292481433057738),
  ([5,5,1,1,1,1,1,1,1], 3972055676441753617225, 1433819982723418386059),
  ([5,4,4,4], 1409118219292352320483, 801500774198)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_15_ok : b17_15.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_16 : List Cert := [
  ([5,4,4,3,1], 3359345692169616464, 38080937417),
  ([5,4,4,2,2], 655524280857740816483, 75818030657),
  ([5,4,4,2,1,1], 65626124289417608865, 16717876149497),
  ([5,4,4,1,1,1,1], 1443434907137424496026, 7372547114553878),
  ([5,4,3,3,2], 1314000907777484809282, 75903602297),
  ([5,4,3,3,1,1], 32858523137488009244, 16717961721137),
  ([5,4,3,2,2,1], 2752516107265417608865, 16755698814377),
  ([5,4,3,2,1,1,1], 4096004107265417608864, 7372545387341657),
  ([5,4,3,1,1,1,1,1], 4792402125849737760864, 3251292479631978458),
  ([5,4,2,2,2,2], 2138198017049740960883, 33435583699838),
  ([5,4,2,2,2,1,1], 4069871617049737760865, 7372583214108278),
  ([5,4,2,2,1,1,1,1], 4792406017049737760864, 3251292477912757598)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_16_ok : b17_16.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_17 : List Cert := [
  ([5,4,2,1,1,1,1,1,1], 5482504192563273920464, 1433819982721617297518),
  ([5,4,1,1,1,1,1,1,1,1], 6172365219892489928064, 632314612379437147087079),
  ([5,3,3,3,3], 760222330910848009282, 113726470478),
  ([5,3,3,3,2,1], 2066272266291340960885, 16755784589318),
  ([5,3,3,3,1,1,1], 2721472512567056008866, 7372545473116598),
  ([5,3,3,2,2,2], 2138198026291340960883, 33435579801398),
  ([5,3,3,2,2,1,1], 4069871626291337760865, 7372583210209838),
  ([5,3,3,2,1,1,1,1], 4792406026291337760864, 3251292477908859158),
  ([5,3,3,1,1,1,1,1,1], 753845453441305608867, 1433819982721609509899),
  ([5,3,2,2,2,2,1], 3447529881625673920466, 7389263095077218),
  ([5,3,2,2,2,1,1,1], 4791017881625673920465, 3251292515735607698),
  ([5,3,2,2,1,1,1,1,1], 5482504601625673920464, 1433819982719898076658)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_17_ok : b17_17.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_18 : List Cert := [
  ([5,3,2,1,1,1,1,1,1,1], 6172365414425670880444, 632314612379437142994158),
  ([5,3,1,1,1,1,1,1,1,1,1], 6862218271233286888044, 278850744059330985780199379),
  ([5,2,2,2,2,2,2], 1509130496109004808923, 14745090606463859),
  ([5,2,2,2,2,2,1,1], 4759896494617609928066, 3251309195616585899),
  ([5,2,2,2,2,1,1,1,1], 5482430894617609928065, 1433819982757720936019),
  ([5,2,2,2,1,1,1,1,1,1], 6172365230617609928064, 632314612379435427866219),
  ([5,2,2,1,1,1,1,1,1,1,1], 6862218271257606888044, 278850744059330985780190559),
  ([5,2,1,1,1,1,1,1,1,1,1,1], 7552070913587203696024, 122973178130164963934783802959),
  ([5,1,1,1,1,1,1,1,1,1,1,1,1], 2033305912022160008864, 54231171555402749094445377065840),
  ([4,4,4,4,1], 2657730591285824504041, 38166703537),
  ([4,4,4,3,2], 65703957071434249280, 75903796777),
  ([4,4,4,3,1,1], 32948450944195536403, 16717961915617)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_18_ok : b17_18.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_19 : List Cert := [
  ([4,4,4,2,2,1], 1319162277888131848043, 16755699008857),
  ([4,4,4,2,1,1,1], 36311459918087040826, 7372545387536137),
  ([4,4,4,1,1,1,1,1], 2657505291444608976023, 3251292477823278697),
  ([4,4,3,3,3], 39567586817542880482, 113726461657),
  ([4,4,3,3,2,1], 2066272266292487040885, 16755784580497),
  ([4,4,3,3,1,1,1], 3286794476134473928043, 7372545473107777),
  ([4,4,3,2,2,2], 2138198026292487040883, 33435579792577),
  ([4,4,3,2,2,1,1], 4069871626292486880865, 7372583210201017),
  ([4,4,3,2,1,1,1,1], 4792406026292486880864, 3251292477908850337),
  ([4,4,3,1,1,1,1,1,1], 36479795891271688803, 1433819982719808412537),
  ([4,4,2,2,2,2,1], 824214118451271368085, 7389263090984737),
  ([4,4,2,2,2,1,1,1], 1312460872858890240483, 3251292515731515217)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_19_ok : b17_19.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_20 : List Cert := [
  ([4,4,2,2,1,1,1,1,1], 2687242250931271368068, 1433819982719893984177),
  ([4,4,2,1,1,1,1,1,1,1], 296973537484931848047, 632314612379435345981338),
  ([4,4,1,1,1,1,1,1,1,1,1], 72914597555271856025, 278850744059330983983194938),
  ([4,3,3,3,3,1], 2097234761248137600444, 16793607439417),
  ([4,3,3,3,2,2], 2724835738625284000504, 33435665558257),
  ([4,3,3,3,2,1,1], 4035555738625283840485, 7372583295966697),
  ([4,3,3,3,1,1,1,1], 3347345612882049120446, 3251292477994616017),
  ([4,3,3,2,2,2,1], 3447529882625283680466, 7389263091178777),
  ([4,3,3,2,2,1,1,1], 4791017882625283680465, 3251292515731709257),
  ([4,3,3,2,1,1,1,1,1], 5482504602625283680464, 1433819982719894178217),
  ([4,3,3,1,1,1,1,1,1,1], 1344000850955524480447, 632314612379435338201657),
  ([4,3,2,2,2,2,2], 1517589340161283680462, 14745090602370937)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_20_ok : b17_20.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_21 : List Cert := [
  ([4,3,2,2,2,2,1,1], 4759896709121283520446, 3251309195612492977),
  ([4,3,2,2,2,1,1,1,1], 5482431109121283520445, 1433819982757716843097),
  ([4,3,2,2,1,1,1,1,1,1], 6172365445121283520444, 632314612379435423773297),
  ([4,3,2,1,1,1,1,1,1,1,1], 6862218280961283520443, 278850744059330983975203577),
  ([4,3,1,1,1,1,1,1,1,1,1,1], 7552070914073664328043, 122973178130164963932982723678),
  ([4,2,2,2,2,2,2,1], 4137386835482880328047, 3258665023123888438),
  ([4,2,2,2,2,2,1,1,1], 5480874835482880328046, 1433819999437597830118),
  ([4,2,2,2,2,1,1,1,1,1], 6172361555482880328045, 632314612379473246641478),
  ([4,2,2,2,1,1,1,1,1,1,1], 6862218272282880328044, 278850744059330984060978518),
  ([4,2,2,1,1,1,1,1,1,1,1,1], 7552070914074880328043, 122973178130164963932978825238),
  ([4,2,1,1,1,1,1,1,1,1,1,1,1], 8241923545704960176023, 54231171555402749094443575977298),
  ([4,1,1,1,1,1,1,1,1,1,1,1,1,1], 1344604472022160640443, 23915946655932612350649615204907819)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_21_ok : b17_21.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_22 : List Cert := [
  ([3,3,3,3,3,2], 2100850915841420809280, 33473488417617),
  ([3,3,3,3,3,1,1], 2659132241972867560083, 7372621118826057),
  ([3,3,3,3,2,2,1], 3445809787444483232086, 7389263176944897),
  ([3,3,3,3,2,1,1,1], 4789297787444483232085, 3251292515817475377),
  ([3,3,3,3,1,1,1,1,1], 4006473752601862889220, 1433819982719979944337),
  ([3,3,3,2,2,2,2], 730830072324102424440, 14745090602565417),
  ([3,3,3,2,2,2,1,1], 4759896494644483224066, 3251309195612687457),
  ([3,3,3,2,2,1,1,1,1], 5482430894644483224065, 1433819982757717037577),
  ([3,3,3,2,1,1,1,1,1,1], 6172365230644483224064, 632314612379435423967777),
  ([3,3,3,1,1,1,1,1,1,1,1], 3342833296897923576809, 278850744059330983975398057),
  ([3,3,2,2,2,2,2,1], 4137386835482883216047, 3258665023123879617),
  ([3,3,2,2,2,2,1,1,1], 5480874835482883216046, 1433819999437597821297)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_22_ok : b17_22.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_23 : List Cert := [
  ([3,3,2,2,2,1,1,1,1,1], 6172361555482883216045, 632314612379473246632657),
  ([3,3,2,2,1,1,1,1,1,1,1], 6862218272282883216044, 278850744059330984060969697),
  ([3,3,2,1,1,1,1,1,1,1,1,1], 7552070914074883216043, 122973178130164963932978816417),
  ([3,3,1,1,1,1,1,1,1,1,1,1,1], 4735422490660544184406, 54231171555402749094443571884817),
  ([3,2,2,2,2,2,2,2], 239228152402057776141, 6502584955645387857),
  ([3,2,2,2,2,2,2,1,1], 5449749341775488008027, 1433827355265109207497),
  ([3,2,2,2,2,2,1,1,1,1], 6172283741775488008026, 632314612396153127610417),
  ([3,2,2,2,2,1,1,1,1,1,1], 6862218077775488008025, 278850744059331021883828617),
  ([3,2,2,2,1,1,1,1,1,1,1,1], 7552070913615488008024, 122973178130164963933064582097),
  ([3,2,2,1,1,1,1,1,1,1,1,1,1], 8241923545705088008023, 54231171555402749094443572078857),
  ([3,2,1,1,1,1,1,1,1,1,1,1,1,1], 8931776177285312008022, 23915946655932612350649615200814897),
  ([3,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 679414072022160664022, 10546932475266282046636480303559183478)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_23_ok : b17_23.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b17_24 : List Cert := [
  ([2,2,2,2,2,2,2,2,1], 4797670248041155520540, 1437071275197630716177),
  ([2,2,2,2,2,2,2,1,1,1], 4240618344041155520520, 632314619751980638997057),
  ([2,2,2,2,2,2,1,1,1,1,1], 3619910514281155520500, 278850744059347701764806817),
  ([2,2,2,2,2,1,1,1,1,1,1,1], 2999043544706755520480, 122973178130164963970887441457),
  ([2,2,2,2,1,1,1,1,1,1,1,1,1], 2378176177282819520460, 54231171555402749094443657844977),
  ([2,2,2,1,1,1,1,1,1,1,1,1,1,1], 1757308808864259680440, 23915946655932612350649615201009377),
  ([2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], 1136441440443213280820, 10546932475266282046636480303559174657),
  ([2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 515574072022160664801, 4651197221592430382566687813869595828817),
  ([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 11001334072022160664820, 2051177974722261798711909325916491760507857)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_24_ok : b17_24.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d17 : List Cert := b17_0 ++ b17_1 ++ b17_2 ++ b17_3 ++ b17_4 ++ b17_5 ++ b17_6 ++ b17_7 ++ b17_8 ++ b17_9 ++ b17_10 ++ b17_11 ++ b17_12 ++ b17_13 ++ b17_14 ++ b17_15 ++ b17_16 ++ b17_17 ++ b17_18 ++ b17_19 ++ b17_20 ++ b17_21 ++ b17_22 ++ b17_23 ++ b17_24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d17_shape : d17.map (fun z => z.1) = parts 20 17 17 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d17_ok : d17.all (fun z => decide (good z)) = true := by
  unfold d17
  exact appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (b17_0_ok) b17_1_ok) b17_2_ok) b17_3_ok) b17_4_ok) b17_5_ok) b17_6_ok) b17_7_ok) b17_8_ok) b17_9_ok) b17_10_ok) b17_11_ok) b17_12_ok) b17_13_ok) b17_14_ok) b17_15_ok) b17_16_ok) b17_17_ok) b17_18_ok) b17_19_ok) b17_20_ok) b17_21_ok) b17_22_ok) b17_23_ok) b17_24_ok

private def b18_0 : List Cert := [
  ([18], 14523213296398891966740, 18995959223902866517870992267312630194063263695),
  ([17,1], 70800664819944598321, 43074737469167497772950095844246326970664993),
  ([16,2], 691668033240997229900, 97675141653441038033900444091261512414392),
  ([16,1,1], 13109101633240997229902, 97675141653441038033900444091261512405572),
  ([15,3], 26249069633240997229640, 221485581980591922979366086374746751871),
  ([15,2,1], 56822072022160664022, 221485581980591922979366086374742658950),
  ([15,1,1,1], 26869850985662049861483, 221485581980591922979366086374742853431),
  ([14,4], 28182217793240997224860, 502234879774584859363641921022285430),
  ([14,3,1], 1313474872022160656023, 502234879774584859363641919221196889),
  ([14,2,2], 688175237738769490852, 502234879774584859363641919217104409),
  ([14,2,1,1], 26217154872022160656023, 502234879774584859363641919217298449),
  ([14,1,1,1,1], 40665092539043102493064, 502234879774584859363641919303064570)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_0_ok : b18_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_1 : List Cert := [
  ([13,5], 28311639105240997137280, 1138854602663457730984111094791069),
  ([13,4,1], 2031749432022160496024, 1138854602663457730983316814744488),
  ([13,3,2], 13140183352022160648043, 1138854602663457730983315013665208),
  ([13,3,1,1], 13140183352022160648043, 1138854602663457730983315009766768),
  ([13,2,2,1], 13762775352022160648043, 1138854602663457730983315009757948),
  ([13,2,1,1,1], 40632453432022160496024, 1138854602663457730983315095523628),
  ([13,1,1,1,1,1], 54462054626926555124645, 1138854602663457730983352918382989),
  ([12,6], 28319748366040995545700, 2582436740733464593666136812788),
  ([12,5,1], 2723027256022157296025, 2582436740733464243388636270567),
  ([12,4,2], 13207152952022160488044, 2582436740733464242594356233247),
  ([12,4,1,1], 13207152952022160488044, 2582436740733464242594356224427),
  ([12,3,3], 13176096802003329817781, 2582436740733464242592559228807)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_1_ok : b18_1.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_2 : List Cert := [
  ([12,3,2,1], 32860472022160640443, 2582436740733464242592551237446),
  ([12,3,1,1,1], 39978608952022160488044, 2582436740733464242592637012387),
  ([12,2,2,2], 13174384673998209817785, 2582436740733464242592551431927),
  ([12,2,2,1,1], 40009738552022160488044, 2582436740733464242592637003567),
  ([12,2,1,1,1,1], 54460422456022157296025, 2582436740733464242630459862487),
  ([12,1,1,1,1,1,1], 68259102731346263756226, 2582436740733464259310340840688),
  ([11,7], 28320235738840966914120, 5855865625400774114800062587),
  ([11,6,1], 3412951352022093296026, 5855865625246301737060943126),
  ([11,5,2], 13243269636822157288045, 5855865625245951459560410166),
  ([11,5,1,1], 13243269636822157288045, 5855865625245951459560401346),
  ([11,4,3], 26873119441622160328064, 5855865625245950665284447686),
  ([11,4,2,1], 37687812822160480444, 5855865625245950665280354765)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_2_ok : b18_2.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_3 : List Cert := [
  ([11,4,1,1,1], 26873119441622160328064, 5855865625245950663565226826),
  ([11,3,3,1], 36208868101593624586, 5855865625245950663483341946),
  ([11,3,2,2], 1343496398399200194166, 5855865625245950663475562265),
  ([11,3,2,1,1], 39323243012822160480444, 5855865625245950663561133905),
  ([11,3,1,1,1,1], 54427730436822157288045, 5855865625245950701384002086),
  ([11,2,2,2,1], 27559527121622160328064, 5855865625245950663561328386),
  ([11,2,2,1,1,1], 54429286916822157288045, 5855865625245950701383993266),
  ([11,2,1,1,1,1,1], 68259021112022093296026, 5855865625245967381264971026),
  ([11,1,1,1,1,1,1,1], 82056155136567313027807, 5855865625253323208776357667),
  ([10,8], 28320264202968458282540, 13278675137110176370620466),
  ([10,7,1], 4102807567060813296027, 13278607014791593418938165),
  ([10,6,2], 13277843481302093288046, 13278606860319215679827965)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_3_ok : b18_3.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_4 : List Cert := [
  ([10,6,1,1], 13277843481302093288046, 13278606860319215679819145),
  ([10,5,3], 26876481571542157128065, 13278606859968938183369845),
  ([10,5,2,1], 39567590102157280445, 13278606859968938179276924),
  ([10,5,1,1,1], 26876481571542157128065, 13278606859968938179471405),
  ([10,4,4], 13209031069340352683628, 13278606859968145704411805),
  ([10,4,3,1], 1312522480342160320464, 13278606859968143903323264),
  ([10,4,2,2], 688132540501766602489, 13278606859968143895535645),
  ([10,4,2,1,1], 26216202480342160320464, 13278606859968142184102404),
  ([10,4,1,1,1,1], 53772455971542157128065, 13278606859968180006961765),
  ([10,3,3,2], 13110562836994894138583, 13278606859968142094438284),
  ([10,3,3,1,1], 13109006368496899218507, 13278606859968142180009924),
  ([10,3,2,2,1], 27525202160342160320464, 13278606859968142180203964)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_4_ok : b18_4.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_5 : List Cert := [
  ([10,3,2,1,1,1], 54394962150102157280445, 13278606859968180002868844),
  ([10,3,1,1,1,1,1], 68257386521302093288046, 13278606859984859883855865),
  ([10,2,2,2,2], 2066186469017731867708, 13278606859968142265970085),
  ([10,2,2,2,1,1], 53806776355542157128065, 13278606859968180003063325),
  ([10,2,2,1,1,1,1], 68257464345302093288046, 13278606859984859883847045),
  ([10,2,1,1,1,1,1,1], 82056151055060813296027, 13278606867340687395233245),
  ([10,1,1,1,1,1,1,1,1], 95853207756828365650988, 13278610111260619916741926),
  ([9,9], 28320265830940365650960, 60220439274231936934425),
  ([9,8,1], 4792660378299213296028, 30178496779150245039684),
  ([9,7,2], 13312340174036813288047, 30110374460567293366644),
  ([9,7,1,1], 13312340174036813288047, 30110374460567293357824),
  ([9,6,3], 26878288078550093128066, 30110219988189558331284)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_5_ok : b18_5.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_6 : List Cert := [
  ([9,6,2,1], 41299979478093280446, 30110219988189554238363),
  ([9,6,1,1,1], 26878288078550093128066, 30110219988189554432844),
  ([9,5,4], 40665342159062153928085, 30110219637913858877604),
  ([9,5,3,1], 1312694283990157120465, 30110219637912057789063),
  ([9,5,2,2], 13108850934988937802544, 30110219637912053696583),
  ([9,5,2,1,1], 26216374283990157120465, 30110219637912053890623),
  ([9,5,1,1,1,1], 40665342159062153928085, 30110219637155682469524),
  ([9,4,4,1], 37859349102218890805, 30110219637119578831023),
  ([9,4,3,2], 13140135958230160160864, 30110219637117777751743),
  ([9,4,3,1,1], 13140135958230160160864, 30110219637116058530883),
  ([9,4,2,2,1], 13762727958230160160864, 30110219637116054632443),
  ([9,4,2,1,1,1], 53739610123990157120465, 30110219637153881380983)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_6_ok : b18_6.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_7 : List Cert := [
  ([9,4,1,1,1,1,1], 68224622798550093128066, 30110219653833762359184),
  ([9,3,3,3], 26248970251271824225344, 30110219637115969051983),
  ([9,3,3,2,1], 13764206614230160160864, 30110219637116054623623),
  ([9,3,3,1,1,1], 15073370318926100057648, 30110219637153877288503),
  ([9,3,2,2,2], 721149963778947905307, 30110219637116140389303),
  ([9,3,2,2,1,1], 53805060107990157120465, 30110219637153877482543),
  ([9,3,2,1,1,1,1], 68255748107478093280446, 30110219653833758266263),
  ([9,3,1,1,1,1,1,1], 82056069326036813288047, 30110227009661269661724),
  ([9,2,2,2,2,1], 41356578818262153928085, 30110219637153963248664),
  ([9,2,2,2,1,1,1], 68226338817750093128066, 30110219653833758460744),
  ([9,2,2,1,1,1,1,1], 82056073217236813288047, 30110227009661269652904),
  ([9,2,1,1,1,1,1,1,1], 95853207552699213296028, 1502097124754084594724)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_7_ok : b18_7.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_8 : List Cert := [
  ([9,1,1,1,1,1,1,1,1,1], 95853207761409418282548, 632382889521469614384285),
  ([8,8,2], 693392661504074282542, 136554284068553154203),
  ([8,8,1,1], 13109187861584643882542, 136554284068553145383),
  ([8,7,3], 26880016803924813128067, 68431965485605556003),
  ([8,7,2,1], 43024998971213280447, 68431965485601463082),
  ([8,7,1,1,1], 26880016803924813128067, 68431965485601657563),
  ([8,6,4], 40665510307951689928086, 68277493109667525083),
  ([8,6,3,1], 1312784794198093120466, 68277493107866436542),
  ([8,6,2,2], 688210966118678610043, 68277493107862344062),
  ([8,6,2,1,1], 26216464794198093120466, 68277493107862538102),
  ([8,6,1,1,1,1], 40665510307951689928086, 68277493107948304223),
  ([8,5,5], 726147922432326937721, 68277143626447029443)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_8_ok : b18_8.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_9 : List Cert := [
  ([8,5,4,1], 2031710618223753920485, 68277142832166982862),
  ([8,5,3,2], 13140148429910156960865, 68277142830365903582),
  ([8,5,3,1,1], 13140148429910156960865, 68277142830362005142),
  ([8,5,2,2,1], 13762740429910156960865, 68277142830361996322),
  ([8,5,2,1,1,1], 40632414618223753920485, 68277142073990574782),
  ([8,5,1,1,1,1,1], 67569267107951689928086, 68277158753871552983),
  ([8,4,4,2], 13208784907831507848045, 68277142037886945542),
  ([8,4,4,1,1], 13112205537364800344544, 68277142037886936722),
  ([8,4,3,3], 26247258533380227842845, 68277142036089941102),
  ([8,4,3,2,1], 32858123350160008864, 68277142034362728881),
  ([8,4,3,1,1,1], 53085806797910156960865, 68277142072189495502),
  ([8,4,2,2,2], 39357649101903382601324, 68277142034448503822)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_9_ok : b18_9.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_10 : List Cert := [
  ([8,4,2,2,1,1], 53116936397910156960865, 68277142072185597062),
  ([8,4,2,1,1,1,1], 68222980506198093120466, 68277158752070464442),
  ([8,4,1,1,1,1,1,1], 82054431139924813128067, 3406115929151677463),
  ([8,3,3,3,1], 13828100526160899522146, 68277142034362923362),
  ([8,3,3,2,2], 26314424934971078410885, 68277142034448495002),
  ([8,3,3,2,1,1], 53117010330710156960865, 68277142072185588242),
  ([8,3,3,1,1,1,1], 65572127539791373001346, 68277158752066371962),
  ([8,3,2,2,2,1], 41356493005423753920485, 68277142072271353922),
  ([8,3,2,2,1,1,1], 68226253005398093120466, 68277158752066566002),
  ([8,3,2,1,1,1,1,1], 82055987405371213280447, 3406115929147584542),
  ([8,3,1,1,1,1,1,1,1], 108960403466299213288047, 1433974806171132921683),
  ([8,2,2,2,2,2], 2688869171789078729306, 68277142110094213283)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_10_ok : b18_10.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_11 : List Cert := [
  ([8,2,2,2,2,1,1], 67603828940911689928086, 68277158752152332123),
  ([8,2,2,2,1,1,1,1], 82054516940884813128067, 3406115929147779023),
  ([8,2,2,1,1,1,1,1,1], 108960403660859213288047, 1433974806171132912863),
  ([8,2,1,1,1,1,1,1,1,1], 123412820377633613296027, 632314767202886662701983),
  ([8,1,1,1,1,1,1,1,1,1,1], 82056155243212870914127, 278850744214154435299898384),
  ([7,7,4], 39357826110977351082460, 309646904454962242),
  ([7,7,3,1], 1312629780511120320483, 309646902653873701),
  ([7,7,2,2], 688459799124500009282, 309646902649781221),
  ([7,7,2,1,1], 26216309780511120320483, 309646902649975261),
  ([7,7,1,1,1,1], 40665092539501120177324, 309646902735741382),
  ([7,6,5], 54462071419398665928106, 155175320995889362),
  ([7,6,4,1], 2031719034911049920486, 155174526715842781)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_11_ok : b18_11.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_12 : List Cert := [
  ([7,6,3,2], 13140153149495372960866, 155174524914763501),
  ([7,6,3,1,1], 13140153149495372960866, 155174524910865061),
  ([7,6,2,2,1], 13762745149495372960866, 155174524910856241),
  ([7,6,2,1,1,1], 40632423034911049920486, 155174524996621921),
  ([7,6,1,1,1,1,1], 54462071419398665928106, 7724414972184442),
  ([7,5,5,1], 2624967311388483217723, 154825043495347141),
  ([7,5,4,2], 13207151216696713760885, 154824249215309821),
  ([7,5,4,1,1], 13207151216696713760885, 154824249215301001),
  ([7,5,3,3], 14421201131625155217706, 154824247418305381),
  ([7,5,3,2,1], 32858931767436808865, 154824247410314020),
  ([7,5,3,1,1,1], 39978607216696713760885, 154823491038901741),
  ([7,5,2,2,2], 1343656141930624329304, 154824245780952202)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_12_ok : b18_12.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_13 : List Cert := [
  ([7,5,2,2,1,1], 40009736816696713760885, 154823491038892921),
  ([7,5,2,1,1,1,1], 67567620730911049920486, 7723620692137861),
  ([7,5,1,1,1,1,1,1], 95128863355397449928086, 3251643553213646542),
  ([7,4,4,3], 14418170297345677128065, 154823454939347341),
  ([7,4,4,2,1], 32862638109651210044, 154823454935237221),
  ([7,4,4,1,1,1], 26873041521669252001286, 154823489241897301),
  ([7,4,3,3,1], 658645197853587210064, 154823451411241060),
  ([7,4,3,2,2], 39323242906167056488924, 154823451496812700),
  ([7,4,3,2,1,1], 52430442906167436808865, 154823489233905940),
  ([7,4,3,1,1,1,1], 68190290339895372960866, 7723618891058581),
  ([7,4,2,2,2,1], 41322086819896713760885, 154823489319680881),
  ([7,4,2,2,1,1,1], 68191846819895372960866, 7723618887160141)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_13_ok : b18_13.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_14 : List Cert := [
  ([7,4,2,1,1,1,1,1], 95161549025309773120466, 3251643551412558001),
  ([7,4,1,1,1,1,1,1,1], 109615681556996173128066, 1433820333793397886322),
  ([7,3,3,3,2], 28185481237529744009324, 154823451497007181),
  ([7,3,3,3,1,1], 26871648666629443217286, 154823489234100421),
  ([7,3,3,2,2,1], 41322090516536713760885, 154823489319672061),
  ([7,3,3,2,1,1,1], 68191850516535372960866, 7723618887151321),
  ([7,3,3,1,1,1,1,1], 66323009566748288201286, 3251643551408465521),
  ([7,3,2,2,2,2], 52432257259598342424506, 154506609403945162),
  ([7,3,2,2,2,1,1], 67603824650271049920486, 7723618972917001),
  ([7,3,2,2,1,1,1,1], 95161712650269773120466, 3251643551408659561),
  ([7,3,2,1,1,1,1,1,1], 109615759370268493280446, 1433820333793393793401),
  ([7,3,1,1,1,1,1,1,1,1], 123445588173314893288046, 632314612730508923591782)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_14_ok : b18_14.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_15 : List Cert := [
  ([7,2,2,2,2,2,1], 55153631447046665928106, 7390059176212342),
  ([7,2,2,2,2,1,1,1], 95130591447045449928086, 3251643551494425682),
  ([7,2,2,2,1,1,1,1,1], 109615685847044173128066, 1433820333793393987882),
  ([7,2,2,1,1,1,1,1,1,1], 123445588183042893288046, 632314612730508923582962),
  ([7,2,1,1,1,1,1,1,1,1,1], 137244279418881613296026, 278850744059682057560778922),
  ([7,1,1,1,1,1,1,1,1,1,1,1], 68259105080021763545706, 122973178130165315006564391763),
  ([6,6,6], 42106970554496067545700, 1053220757312121),
  ([6,6,5,1], 791355639298893280901, 702943256769900),
  ([6,6,4,2], 13207151442434889760904, 702148976732580),
  ([6,6,4,1,1], 13207151442434889760904, 702148976723760),
  ([6,6,3,3], 1346846741125318593205, 702147179728140),
  ([6,6,3,2,1], 32858777628432008883, 702147171736779)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_15_ok : b18_15.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_16 : List Cert := [
  ([6,6,3,1,1,1], 39978607442434889760904, 702147257511720),
  ([6,6,2,2,2], 14419722485817792344485, 702147171931260),
  ([6,6,2,2,1,1], 40009737042434889760904, 702147257502900),
  ([6,6,2,1,1,1,1], 53087449323625292816466, 7374137471642220),
  ([6,6,1,1,1,1,1,1], 889987922434886425626, 3251294069993150901),
  ([6,5,5,2], 13212065997394051521665, 352665756236940),
  ([6,5,5,1,1], 662082191948931681645, 352665756228120),
  ([6,5,4,3], 26873119355396102561285, 351871480274460),
  ([6,5,4,2,1], 37687736348425608885, 351871476181539),
  ([6,5,4,1,1,1], 26873119355396102561285, 17515684302360),
  ([6,5,3,3,1], 658645197367305921625, 351869679168720),
  ([6,5,3,2,2], 1343496397368512656465, 351868041832740)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_16_ok : b18_16.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_17 : List Cert := [
  ([6,5,3,2,1,1], 39323242936348425608885, 17515680209439),
  ([6,5,3,1,1,1,1], 80642130360834825760885, 7373343191604900),
  ([6,5,2,2,2,1], 27559527035396102561285, 16757507894280),
  ([6,5,2,2,1,1,1], 80643686840834825760885, 7373343191596080),
  ([6,5,2,1,1,1,1,1], 95784141036545545920485, 3251293275713104320),
  ([6,5,1,1,1,1,1,1,1], 109646811167769865928085, 1433819983517698432641),
  ([6,4,4,4], 1410908386329798890080, 351079001316420),
  ([6,4,4,3,1], 1312363131394758426024, 351077200201860),
  ([6,4,4,2,2], 688132731394755217304, 350355119670681),
  ([6,4,4,2,1,1], 26216046828034819217665, 17513883196620),
  ([6,4,4,1,1,1,1], 53741326366772806409286, 7373341394600460),
  ([6,4,3,3,2], 39324962836532678409304, 350353408237440)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_17_ok : b18_17.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_18 : List Cert := [
  ([6,4,3,3,1,1], 52432162836532675217665, 17512245860640),
  ([6,4,3,2,2,1], 41287762145308425608885, 16757503801359),
  ([6,4,3,2,1,1,1], 81264722145308364808865, 7373341386609099),
  ([6,4,3,1,1,1,1,1], 95815274516994764960865, 3251293273912025040),
  ([6,4,2,2,2,2], 54494904340994889760904, 33437384788380),
  ([6,4,2,2,2,1,1], 80709304340994825760885, 7372585015196820),
  ([6,4,2,2,1,1,1,1], 95815352340994764960865, 3251293273908126600),
  ([6,4,2,1,1,1,1,1,1], 109648445451265485120465, 1433819983515897344100),
  ([6,4,1,1,1,1,1,1,1,1], 123447222477849805128065, 632314612380231427133661),
  ([6,3,3,3,3], 26347364373070083217703, 350391231096801),
  ([6,3,3,3,2,1], 27561246926340102561285, 16755788673420),
  ([6,3,3,3,1,1,1], 53742800907804483217286, 7373339757247281)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_18_ok : b18_18.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_19 : List Cert := [
  ([6,3,3,2,2,2], 54494904525826889760904, 33437384779560),
  ([6,3,3,2,2,1,1], 80709304525826825760885, 7372585015188000),
  ([6,3,3,2,1,1,1,1], 95815352525826764960865, 3251293273908117780),
  ([6,3,3,1,1,1,1,1,1], 66889347278849475225648, 1433819983515893251620),
  ([6,3,2,2,2,2,1], 68916191232513545920486, 7389264896165760),
  ([6,3,2,2,2,1,1,1], 95785951232513545920485, 3251292517536696240),
  ([6,3,2,2,1,1,1,1,1], 109648453632513485120465, 1433819983515893445660),
  ([6,3,2,1,1,1,1,1,1,1], 123447226368513421280445, 632314612380231423040740),
  ([6,3,1,1,1,1,1,1,1,1,1], 137244361328665741288045, 278850744059331780060245961),
  ([6,2,2,2,2,2,2], 43324301324805440177324, 14745092407552401),
  ([6,2,2,2,2,2,1,1], 95196209572352265928086, 3251309197417674441),
  ([6,2,2,2,2,1,1,1,1], 109646897572352265928085, 1433819982759522024561)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_19_ok : b18_19.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_20 : List Cert := [
  ([6,2,2,2,1,1,1,1,1,1], 123447222692352205128065, 632314612380231423235221),
  ([6,2,2,1,1,1,1,1,1,1,1], 137244361329152141288045, 278850744059331780060237141),
  ([6,2,1,1,1,1,1,1,1,1,1,1], 151041418066944077296025, 122973178130164964729063849541),
  ([6,1,1,1,1,1,1,1,1,1,1,1,1], 54462105912022144177285, 54231171555402749095239657112422),
  ([5,5,5,3], 724512778808512008883, 2388259778819),
  ([5,5,5,2,1], 37847286785545609662, 2388255659879),
  ([5,5,5,1,1,1], 26876477676111376480444, 19068136858580),
  ([5,5,4,4], 26252087932957568512801, 1595780820779),
  ([5,5,4,3,1], 658719160834764817281, 1593979697399),
  ([5,5,4,2,2], 13108920760398342560864, 81049764479),
  ([5,5,4,2,1,1], 26216046827549580976065, 16721404229759),
  ([5,5,4,1,1,1,1], 39357649358364179544024, 7372548915642419)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_20_ok : b18_20.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_21 : List Cert := [
  ([5,5,3,3,2], 13112201236509580960883, 75903602738),
  ([5,5,3,3,1,1], 688373985794768009244, 16717961721578),
  ([5,5,3,2,2,1], 13174374850588425920465, 16755706788539),
  ([5,5,3,2,1,1,1], 13205995746817424008864, 7372548911532299),
  ([5,5,3,1,1,1,1,1], 67731538146305491688804, 3251292481433066999),
  ([5,5,2,2,2,2], 40634122476569932816485, 33435587783939),
  ([5,5,2,2,2,1,1], 17075568670748432320464, 7372583218192379),
  ([5,5,2,2,1,1,1,1], 39357755453469580976065, 3251292481433058179),
  ([5,5,2,1,1,1,1,1,1], 3378970635265497617226, 1433819982723418386059),
  ([5,5,1,1,1,1,1,1,1,1], 83335741696052697944029, 632314612379438948175620),
  ([5,4,4,4,1], 100118938137737616464, 38166703538),
  ([5,4,4,3,2], 13140135958018764817281, 75903796778)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_21_ok : b18_21.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_22 : List Cert := [
  ([5,4,4,3,1,1], 2624799141405446416465, 16717961915618),
  ([5,4,4,2,2,1], 13177655318530633616485, 16755699008858),
  ([5,4,4,2,1,1,1], 66846810123777427208864, 7372545387536138),
  ([5,4,4,1,1,1,1,1], 67043414040116489760864, 3251292479636062559),
  ([5,4,3,3,3], 40635600908289545609662, 113726461658),
  ([5,4,3,3,2,1], 41292599307265420808885, 16755784580498),
  ([5,4,3,3,1,1,1], 16387301387777478409244, 7372545473107778),
  ([5,4,3,2,2,2], 42762244107265420808883, 33435579792578),
  ([5,4,3,2,2,1,1], 81395716107265417608865, 7372583210201018),
  ([5,4,3,2,1,1,1,1], 95846404107265417608864, 3251292477908850338),
  ([5,4,3,1,1,1,1,1,1], 109650002125849737760864, 1433819982721617306779),
  ([5,4,2,2,2,2,1], 68950511617049737760866, 7389263095086479)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_22_ok : b18_22.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_23 : List Cert := [
  ([5,4,2,2,2,1,1,1], 95820271617049737760865, 3251292515735616959),
  ([5,4,2,2,1,1,1,1,1], 109650006017049737760864, 1433819982719898085919),
  ([5,4,2,1,1,1,1,1,1,1], 123447304192563273920464, 632314612379437147087079),
  ([5,4,1,1,1,1,1,1,1,1,1], 137244365219892489928064, 278850744059330985784283480),
  ([5,3,3,3,3,1], 26876563478604995209645, 16793607448679),
  ([5,3,3,3,2,2], 54495072266291344160904, 33435665567519),
  ([5,3,3,3,2,1,1], 80709472266291340960885, 7372583295975959),
  ([5,3,3,3,1,1,1,1], 14593237616797504160864, 3251292477994625279),
  ([5,3,3,2,2,2,1], 68950511626291337760866, 7389263091188039),
  ([5,3,3,2,2,1,1,1], 95820271626291337760865, 3251292515731718519),
  ([5,3,3,2,1,1,1,1,1], 109650006026291337760864, 1433819982719894187479),
  ([5,3,3,1,1,1,1,1,1,1], 31655547495143692809247, 632314612379437139299460)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_23_ok : b18_23.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_24 : List Cert := [
  ([5,3,2,2,2,2,2], 43458978201625677120483, 14745090606463859),
  ([5,3,2,2,2,2,1,1], 95197929881625673920466, 3251309195616585899),
  ([5,3,2,2,2,1,1,1,1], 109648617881625673920465, 1433819982757720936019),
  ([5,3,2,2,1,1,1,1,1,1], 123447304601625673920464, 632314612379435427866219),
  ([5,3,2,1,1,1,1,1,1,1,1], 137244365414425670880444, 278850744059330985780190559),
  ([5,3,1,1,1,1,1,1,1,1,1,1], 151041418271233286888044, 122973178130164963934783812220),
  ([5,2,2,2,2,2,2,1], 82747736494617609928067, 3258665023127972540),
  ([5,2,2,2,2,2,1,1,1], 109617496494617609928066, 1433819999437601914220),
  ([5,2,2,2,2,1,1,1,1,1], 123447230894617609928065, 632314612379473250725580),
  ([5,2,2,2,1,1,1,1,1,1,1], 137244365230617609928064, 278850744059330984065062620),
  ([5,2,2,1,1,1,1,1,1,1,1,1], 151041418271257606888044, 122973178130164963934783803400),
  ([5,2,1,1,1,1,1,1,1,1,1,1,1], 164838470913587203696024, 54231171555402749094445377065840)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_24_ok : b18_24.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_25 : List Cert := [
  ([5,1,1,1,1,1,1,1,1,1,1,1,1,1], 40666204472022160008864, 23915946655932612350649617005996361),
  ([4,4,4,4,2], 26281587324954890241222, 75989562898),
  ([4,4,4,4,1,1], 53839626680346890400823, 16718047681738),
  ([4,4,4,3,3], 727454138369418240443, 113726656138),
  ([4,4,4,3,2,1], 27561247139918090241285, 16755784774978),
  ([4,4,4,3,1,1,1], 55743291413146886896460, 7372545473302258),
  ([4,4,4,2,2,2], 65573863649408073936081, 33435579987058),
  ([4,4,4,2,2,1,1], 52465021153410572960466, 7372583210395498),
  ([4,4,4,2,1,1,1,1], 82018394134042887536404, 3251292477909044818),
  ([4,4,4,1,1,1,1,1,1], 14426718618267008480444, 1433819982719808607018),
  ([4,4,3,3,3,1], 39461114685492617601641, 16793607439858),
  ([4,4,3,3,2,2], 54495072266292487200904, 33435665558698)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_25_ok : b18_25.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_26 : List Cert := [
  ([4,4,3,3,2,1,1], 80709472266292487040885, 7372583295967138),
  ([4,4,3,3,1,1,1,1], 80838901976193289920824, 3251292477994616458),
  ([4,4,3,2,2,2,1], 68950511626292486880866, 7389263091179218),
  ([4,4,3,2,2,1,1,1], 95820271626292486880865, 3251292515731709698),
  ([4,4,3,2,1,1,1,1,1], 109650006026292486880864, 1433819982719894178658),
  ([4,4,3,1,1,1,1,1,1,1], 66858931405414471688803, 632314612379435338202098),
  ([4,4,2,2,2,2,2], 15897726998016084008046, 14745090602371378),
  ([4,4,2,2,2,2,1,1], 53087519807616074728043, 3251309195612493418),
  ([4,4,2,2,2,1,1,1,1], 16387289356492871528064, 1433819982757716843538),
  ([4,4,2,2,1,1,1,1,1,1], 26347614280398090400449, 632314612379435423773738),
  ([4,4,2,1,1,1,1,1,1,1,1], 134396331653172487520826, 278850744059330983983177739),
  ([4,4,1,1,1,1,1,1,1,1,1,1], 135054984227380487040827, 122973178130164963932986807779)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_26_ok : b18_26.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_27 : List Cert := [
  ([4,3,3,3,3,2], 15768224359938567200901, 33473488417618),
  ([4,3,3,3,3,1,1], 757358858322176480482, 7372621118826058),
  ([4,3,3,3,2,2,1], 68916195738625283840486, 7389263176944898),
  ([4,3,3,3,2,1,1,1], 95785955738625283840485, 3251292515817475378),
  ([4,3,3,3,1,1,1,1,1], 13183140076037258881245, 1433819982719979944338),
  ([4,3,3,2,2,2,2], 43458978202625283840483, 14745090602565418),
  ([4,3,3,2,2,2,1,1], 95197929882625283680466, 3251309195612687458),
  ([4,3,3,2,2,1,1,1,1], 109648617882625283680465, 1433819982757717037578),
  ([4,3,3,2,1,1,1,1,1,1], 123447304602625283680464, 632314612379435423967778),
  ([4,3,3,1,1,1,1,1,1,1,1], 19890595717150848480446, 278850744059330983975398058),
  ([4,3,2,2,2,2,2,1], 82747736709121283520447, 3258665023123879618),
  ([4,3,2,2,2,2,1,1,1], 109617496709121283520446, 1433819999437597821298)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_27_ok : b18_27.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_28 : List Cert := [
  ([4,3,2,2,2,1,1,1,1,1], 123447231109121283520445, 632314612379473246632658),
  ([4,3,2,2,1,1,1,1,1,1,1], 137244365445121283520444, 278850744059330984060969698),
  ([4,3,2,1,1,1,1,1,1,1,1,1], 151041418280961283520443, 122973178130164963932978816418),
  ([4,3,1,1,1,1,1,1,1,1,1,1,1], 164838470914073664328043, 54231171555402749094443575986559),
  ([4,2,2,2,2,2,2,2], 17696851007620102880542, 6502584955645397119),
  ([4,2,2,2,2,2,2,1,1], 108994986835482880328047, 1433827355265109216759),
  ([4,2,2,2,2,2,1,1,1,1], 123445674835482880328046, 632314612396153127619679),
  ([4,2,2,2,2,1,1,1,1,1,1], 137244361555482880328045, 278850744059331021883837879),
  ([4,2,2,2,1,1,1,1,1,1,1,1], 151041418272282880328044, 122973178130164963933064591359),
  ([4,2,2,1,1,1,1,1,1,1,1,1,1], 164838470914074880328043, 54231171555402749094443572088119),
  ([4,2,1,1,1,1,1,1,1,1,1,1,1,1], 178635523545704960176023, 23915946655932612350649615204907819),
  ([4,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 26893814072022160640443, 10546932475266282046636480303563267580)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_28_ok : b18_28.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_29 : List Cert := [
  ([3,3,3,3,3,3], 42110419170817424009700, 50153369395818),
  ([3,3,3,3,3,2,1], 55155352187444483240106, 7389300999804258),
  ([3,3,3,3,3,1,1,1], 52496315187714886937226, 3251292553640334738),
  ([3,3,3,3,2,2,2], 28380799224321545608860, 14745090688331538),
  ([3,3,3,3,2,2,1,1], 95196209787444483232086, 3251309195698453578),
  ([3,3,3,3,2,1,1,1,1], 109646897787444483232085, 1433819982757802803698),
  ([3,3,3,3,1,1,1,1,1,1], 13212254836275587720049, 632314612379435509733898),
  ([3,3,3,2,2,2,2,1], 82747736494644483224067, 3258665023124074098),
  ([3,3,3,2,2,2,1,1,1], 109617496494644483224066, 1433819999437598015778),
  ([3,3,3,2,2,1,1,1,1,1], 123447230894644483224065, 632314612379473246827138),
  ([3,3,3,2,1,1,1,1,1,1,1], 137244365230644483224064, 278850744059330984061164178),
  ([3,3,3,1,1,1,1,1,1,1,1,1], 28876834933250755256826, 122973178130164963932979010898)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_29_ok : b18_29.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_30 : List Cert := [
  ([3,3,2,2,2,2,2,2], 885257279620099544022, 6502584955645388298),
  ([3,3,2,2,2,2,2,1,1], 108994986835482883216047, 1433827355265109207938),
  ([3,3,2,2,2,2,1,1,1,1], 123445674835482883216046, 632314612396153127610858),
  ([3,3,2,2,2,1,1,1,1,1,1], 137244361555482883216045, 278850744059331021883829058),
  ([3,3,2,2,1,1,1,1,1,1,1,1], 151041418272282883216044, 122973178130164963933064582538),
  ([3,3,2,1,1,1,1,1,1,1,1,1,1], 164838470914074883216043, 54231171555402749094443572079298),
  ([3,3,1,1,1,1,1,1,1,1,1,1,1,1], 47424272517734912208402, 23915946655932612350649615200815338),
  ([3,2,2,2,2,2,2,2,1], 96544789341775488008028, 1437071275197630716178),
  ([3,2,2,2,2,2,2,1,1,1], 123414549341775488008027, 632314619751980638997058),
  ([3,2,2,2,2,2,1,1,1,1,1], 137244283741775488008026, 278850744059347701764806818),
  ([3,2,2,2,2,1,1,1,1,1,1,1], 151041418077775488008025, 122973178130164963970887441458),
  ([3,2,2,2,1,1,1,1,1,1,1,1,1], 164838470913615488008024, 54231171555402749094443657844978)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_30_ok : b18_30.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_31 : List Cert := [
  ([3,2,2,1,1,1,1,1,1,1,1,1,1,1], 178635523545705088008023, 23915946655932612350649615201009378),
  ([3,2,1,1,1,1,1,1,1,1,1,1,1,1,1], 192432576177285312008022, 10546932475266282046636480303559174658),
  ([3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 13622774072022160664022, 4651197221592430382566687813869595838079),
  ([2,2,2,2,2,2,2,2,2], 97201791848041155520560, 2867639965439616044498),
  ([2,2,2,2,2,2,2,2,1,1], 97858790248041155520540, 632317863671913160505738),
  ([2,2,2,2,2,2,2,1,1,1,1], 85505258344041155520520, 278850744066703529276193458),
  ([2,2,2,2,2,2,1,1,1,1,1,1], 73088070514281155520500, 122973178130164980650768419658),
  ([2,2,2,2,2,1,1,1,1,1,1,1,1], 60670723544706755520480, 54231171555402749094481480704338),
  ([2,2,2,2,1,1,1,1,1,1,1,1,1,1], 48253376177282819520460, 23915946655932612350649615286775498),
  ([2,2,2,1,1,1,1,1,1,1,1,1,1,1,1], 35836028808864259680440, 10546932475266282046636480303559369138),
  ([2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 23418681440443213280820, 4651197221592430382566687813869595829258),
  ([2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 11001334072022160664801, 2051177974722261798711909325916491760507858)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_31_ok : b18_31.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b18_32 : List Cert := [
  ([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 233823734072022160664820, 904569486852517453231952012729172866383964938)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18_32_ok : b18_32.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d18 : List Cert := b18_0 ++ b18_1 ++ b18_2 ++ b18_3 ++ b18_4 ++ b18_5 ++ b18_6 ++ b18_7 ++ b18_8 ++ b18_9 ++ b18_10 ++ b18_11 ++ b18_12 ++ b18_13 ++ b18_14 ++ b18_15 ++ b18_16 ++ b18_17 ++ b18_18 ++ b18_19 ++ b18_20 ++ b18_21 ++ b18_22 ++ b18_23 ++ b18_24 ++ b18_25 ++ b18_26 ++ b18_27 ++ b18_28 ++ b18_29 ++ b18_30 ++ b18_31 ++ b18_32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d18_shape : d18.map (fun z => z.1) = parts 20 18 18 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d18_ok : d18.all (fun z => decide (good z)) = true := by
  unfold d18
  exact appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (b18_0_ok) b18_1_ok) b18_2_ok) b18_3_ok) b18_4_ok) b18_5_ok) b18_6_ok) b18_7_ok) b18_8_ok) b18_9_ok) b18_10_ok) b18_11_ok) b18_12_ok) b18_13_ok) b18_14_ok) b18_15_ok) b18_16_ok) b18_17_ok) b18_18_ok) b18_19_ok) b18_20_ok) b18_21_ok) b18_22_ok) b18_23_ok) b18_24_ok) b18_25_ok) b18_26_ok) b18_27_ok) b18_28_ok) b18_29_ok) b18_30_ok) b18_31_ok) b18_32_ok

private def b19_0 : List Cert := [
  ([19], 290464265927977839335160, 8377218017741164134381107589884869915581899290837),
  ([18,1], 1416013296398891966741, 18995959223902866517870992267312630194063263695),
  ([17,2], 13833360664819944598320, 43074737469167497772950095844246326970674254),
  ([17,1,1], 262182032664819944598322, 43074737469167497772950095844246326970665434),
  ([16,3], 524981392664819944598040, 97675141653441038033900444091261516498493),
  ([16,2,1], 1170934072022160664022, 97675141653441038033900444091261512405572),
  ([16,1,1,1], 537397019713240997229903, 97675141653441038033900444091261512600053),
  ([15,4], 563644355864819944592860, 221485581980591922979366086376547840412),
  ([15,3,1], 26271222072022160656023, 221485581980591922979366086374746751871),
  ([15,2,2], 262188400993034661165283, 221485581980591922979366086374742659391),
  ([15,2,1,1], 524344822072022160656023, 221485581980591922979366086374742853431),
  ([15,1,1,1,1], 813301850780862049861484, 221485581980591922979366086374828619552)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_0_ok : b19_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_1 : List Cert := [
  ([14,5], 566232782104819944497280, 502234879774584859363642715302332011),
  ([14,4,1], 40635074872022160496024, 502234879774584859363641921022285430),
  ([14,3,2], 262803753272022160648043, 502234879774584859363641919221206150),
  ([14,3,1,1], 262803753272022160648043, 502234879774584859363641919217307710),
  ([14,2,2,1], 275255593272022160648043, 502234879774584859363641919217298890),
  ([14,2,1,1,1], 812649154872022160496024, 502234879774584859363641919303064570),
  ([14,1,1,1,1,1], 1089241092538531102493065, 502234879774584859363641957125923931),
  ([13,6], 566394967320819942745700, 1138854602663457731334388595333290),
  ([13,5,1], 54460549432022157296025, 1138854602663457730984111094791069),
  ([13,4,2], 264143063352022160488044, 1138854602663457730983316814753749),
  ([13,4,1,1], 264143063352022160488044, 1138854602663457730983316814744929),
  ([13,3,3], 537428158683699851562964, 1138854602663457730983315017749309)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_1_ok : b19_1.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_2 : List Cert := [
  ([13,3,2,1], 657213752022160640443, 1138854602663457730983315009757948),
  ([13,3,1,1,1], 799572183352022160488044, 1138854602663457730983315095532889),
  ([13,2,2,2], 288394475328794251560964, 1138854602663457730983315009952429),
  ([13,2,2,1,1], 800194775352022160488044, 1138854602663457730983315095524069),
  ([13,2,1,1,1,1], 1089208453432022157296025, 1138854602663457730983352918382989),
  ([13,1,1,1,1,1,1], 1365182054626925275124646, 1138854602663457731000032799361190),
  ([12,7], 566404714776819910914120, 2582436740733619066043875932249),
  ([12,6,1], 68259027256022093296026, 2582436740733464593666136812788),
  ([12,5,2], 264865392952022157288045, 2582436740733464243388636279828),
  ([12,5,1,1], 264865392952022157288045, 2582436740733464243388636271008),
  ([12,4,3], 537462389048022160328064, 2582436740733464242594360317348),
  ([12,4,2,1], 753756472022160480444, 2582436740733464242594356224427)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_2_ok : b19_2.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_3 : List Cert := [
  ([12,4,1,1,1], 537462389048022160328064, 2582436740733464242592641096488),
  ([12,3,3,1], 26247259147428545155670, 2582436740733464242592559211608),
  ([12,3,2,2], 262209704401595427224490, 2582436740733464242592551431927),
  ([12,3,2,1,1], 786464860472022160480444, 2582436740733464242592637003567),
  ([12,3,1,1,1,1], 1088554608952022157288045, 2582436740733464242630459871748),
  ([12,2,2,2,1], 551190542648022160328064, 2582436740733464242592637198048),
  ([12,2,2,1,1,1], 1088585738552022157288045, 2582436740733464242630459862928),
  ([12,2,1,1,1,1,1], 1365180422456022093296026, 2582436740733464259310340840688),
  ([12,1,1,1,1,1,1,1], 1641123102731346260556227, 2582436740733471615137852227329),
  ([11,8], 566405284059379338282540, 5855865693523092697751744888),
  ([11,7,1], 82056151352020813296027, 5855865625400774114800062587),
  ([11,6,2], 265556869636822093288046, 5855865625246301737060952387)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_3_ok : b19_3.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_4 : List Cert := [
  ([11,6,1,1], 265556869636822093288046, 5855865625246301737060943567),
  ([11,5,3], 537529631441622157128065, 5855865625245951459564494267),
  ([11,5,2,1], 791351812822157280445, 5855865625245951459560401346),
  ([11,5,1,1,1], 537529631441622157128065, 5855865625245951459560595827),
  ([11,4,4], 288459993313905952522928, 5855865625245950667085536227),
  ([11,4,3,1], 26250449617622160320464, 5855865625245950665284447686),
  ([11,4,2,2], 13762654721588801354924, 5855865625245950665276660067),
  ([11,4,2,1,1], 524324049617622160320464, 5855865625245950663565226826),
  ([11,4,1,1,1,1], 1075449119441622157128065, 5855865625245950701388086187),
  ([11,3,3,2], 262802645299433178410487, 5855865625245950663475562706),
  ([11,3,3,1,1], 13767479709441422106186, 5855865625245950663561134346),
  ([11,3,2,2,1], 550504043217622160320464, 5855865625245950663561328386)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_4_ok : b19_4.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_5 : List Cert := [
  ([11,3,2,1,1,1], 1087899243012822157280445, 5855865625245950701383993266),
  ([11,3,1,1,1,1,1], 1365147730436822093288046, 5855865625245967381264980287),
  ([11,2,2,2,2], 524388118753905952522928, 5855865625245950663647094507),
  ([11,2,2,2,1,1], 1076135527121622157128065, 5855865625245950701384187747),
  ([11,2,2,1,1,1,1], 1365149286916822093288046, 5855865625245967381264971467),
  ([11,2,1,1,1,1,1,1], 1641123021112020813296027, 5855865625253323208776357667),
  ([11,1,1,1,1,1,1,1,1], 1917064155136567313019808, 5855865628497243141297866348),
  ([10,9], 566405316618985165650960, 13308717079605258062515207),
  ([10,8,1], 95853207567035213296028, 13278675137110176370620466),
  ([10,7,2], 266246803481300813288047, 13278607014791593418947426),
  ([10,7,1,1], 266246803481300813288047, 13278607014791593418938606),
  ([10,6,3], 537565761571542093128066, 13278606860319215683912066)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_5_ok : b19_5.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_6 : List Cert := [
  ([10,6,2,1], 825999590102093280446, 13278606860319215679819145),
  ([10,6,1,1,1], 537565761571542093128066, 13278606860319215680013626),
  ([10,5,4], 813306843181782153928085, 13278606859968939984458386),
  ([10,5,3,1], 26253885680342157120465, 13278606859968938183369845),
  ([10,5,2,2], 13769118333491415691686, 13278606859968938179277365),
  ([10,5,2,1,1], 524327485680342157120465, 13278606859968938179471405),
  ([10,5,1,1,1,1], 813306843181782153928085, 13278606859968181808050306),
  ([10,4,4,1], 14422847716889738921729, 13278606859968145704411805),
  ([10,4,3,2], 262802719165142160160864, 13278606859968143903332525),
  ([10,4,3,1,1], 262802719165142160160864, 13278606859968142184111665),
  ([10,4,2,2,1], 275254559165142160160864, 13278606859968142180213225),
  ([10,4,2,1,1,1], 1074792202480342157120465, 13278606859968180006961765)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_6_ok : b19_6.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_7 : List Cert := [
  ([10,4,1,1,1,1,1], 1364492455971542093128066, 13278606859984859887939966),
  ([10,3,3,3], 14483542426757577762588, 13278606859968142094632765),
  ([10,3,3,2,1], 275284132285142160160864, 13278606859968142180204405),
  ([10,3,3,1,1,1], 288360288298726732979327, 13278606859968180002869285),
  ([10,3,2,2,2], 800850084078158087106549, 13278606859968142265970085),
  ([10,3,2,2,1,1], 1076101202160342157120465, 13278606859968180003063325),
  ([10,3,2,1,1,1,1], 1365114962150102093280446, 13278606859984859883847045),
  ([10,3,1,1,1,1,1,1], 1641121386521300813288047, 13278606867340687395242506),
  ([10,2,2,2,2,1], 827131576365782153928085, 13278606859968180088829446),
  ([10,2,2,2,1,1,1], 1364526776355542093128066, 13278606859984859884041526),
  ([10,2,2,1,1,1,1,1], 1641121464345300813288047, 13278606867340687395233686),
  ([10,2,1,1,1,1,1,1,1], 1917064151055035213296028, 13278610111260619916741926)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_7_ok : b19_7.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_8 : List Cert := [
  ([10,1,1,1,1,1,1,1,1,1], 2193005207756828365650969, 662424832016551306279027),
  ([9,9,1], 2105865841715405650961, 60220439274231936934425),
  ([9,8,2], 266936660174011213288048, 30178496779150245048945),
  ([9,8,1,1], 266936660174011213288048, 30178496779150245040125),
  ([9,7,3], 537600336078548813128067, 30110374460567297450745),
  ([9,7,2,1], 860499979476813280447, 30110374460567293357824),
  ([9,7,1,1,1], 537600336078548813128067, 30110374460567293552305),
  ([9,6,4], 813310206159062089928086, 30110219988191359419825),
  ([9,6,3,1], 26255695883990093120466, 30110219988189558331284),
  ([9,6,2,2], 262180049952955139683245, 30110219988189554238804),
  ([9,6,2,1,1], 524329295883990093120466, 30110219988189554432844),
  ([9,6,1,1,1,1], 813310206159062089928086, 30110219988189640198965)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_8_ok : b19_8.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_9 : List Cert := [
  ([9,5,5], 1063714824439353812512141, 30110219638708138924185),
  ([9,5,4,1], 40634212364502153920485, 30110219637913858877604),
  ([9,5,3,2], 262802968598230156960865, 30110219637912057798324),
  ([9,5,3,1,1], 262802968598230156960865, 30110219637912053899884),
  ([9,5,2,2,1], 275254808598230156960865, 30110219637912053891064),
  ([9,5,2,1,1,1], 812648292364502153920485, 30110219637155682469524),
  ([9,5,1,1,1,1,1], 1351385342159062089928086, 30110219653835563447725),
  ([9,4,4,2], 263487737887750809786844, 30110219637119578840284),
  ([9,4,4,1,1], 264143012261407129618067, 30110219637119578831464),
  ([9,4,3,3], 524945166971066009920464, 30110219637117781835844),
  ([9,4,3,2,1], 657162467030160008864, 30110219637116054623623),
  ([9,4,3,1,1,1], 1061716135958230156960865, 30110219637153881390244)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_9_ok : b19_9.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_10 : List Cert := [
  ([9,4,2,2,2], 15075086358126089976565, 30110219637116140398564),
  ([9,4,2,2,1,1], 1062338727958230156960865, 30110219637153877491804),
  ([9,4,2,1,1,1,1], 1364459610123990093120466, 30110219653833762359184),
  ([9,4,1,1,1,1,1,1], 1641088622798548813128067, 30110227009661273745825),
  ([9,3,3,3,1], 525633139107871129618067, 30110219637116054818104),
  ([9,3,3,2,2], 288456954081281561946925, 30110219637116140389744),
  ([9,3,3,2,1,1], 1062340206614230156960865, 30110219637153877482984),
  ([9,3,3,1,1,1,1], 14549086415464969802966, 30110219653833758266704),
  ([9,3,2,2,2,1], 827129860108502153920485, 30110219637153963248664),
  ([9,3,2,2,1,1,1], 1364525060107990093120466, 30110219653833758460744),
  ([9,3,2,1,1,1,1,1], 1641119748107476813280447, 30110227009661269652904),
  ([9,3,1,1,1,1,1,1,1], 1917064069326011213288048, 1502097124754084603985)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_10_ok : b19_10.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_11 : List Cert := [
  ([9,2,2,2,2,2], 264241406198840340489345, 30110219637191786108025),
  ([9,2,2,2,2,1,1], 1352076578818262089928086, 30110219653833844226865),
  ([9,2,2,2,1,1,1,1], 1641090338817748813128067, 30110227009661269847385),
  ([9,2,2,1,1,1,1,1,1], 1917064073217211213288048, 1502097124754084595165),
  ([9,2,1,1,1,1,1,1,1,1], 2455149207552699213296028, 632382889521469614384285),
  ([9,1,1,1,1,1,1,1,1,1,1], 1917064155243009418282548, 278850812336473018251580686),
  ([8,8,3], 14488720660507018282540, 136554284068557238304),
  ([8,8,2,1], 732877619798160640462, 136554284068553145383),
  ([8,8,1,1,1], 537397024022123523562543, 136554284068553339864),
  ([8,7,4], 813312012707950409928087, 68431965487406644544),
  ([8,7,3,1], 26257424794196813120467, 68431965485605556003),
  ([8,7,2,2], 262178829517931540328903, 68431965485601463523)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_11_ok : b19_11.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_12 : List Cert := [
  ([8,7,2,1,1], 524331024794196813120467, 68431965485601657563),
  ([8,7,1,1,1,1], 813312012707950409928087, 68431965485687423684),
  ([8,6,5], 1089241428387977225928106, 68277493903947571664),
  ([8,6,4,1], 40634380698223689920486, 68277493109667525083),
  ([8,6,3,2], 262803062989910092960866, 68277493107866445803),
  ([8,6,3,1,1], 262803062989910092960866, 68277493107862547363),
  ([8,6,2,2,1], 275254902989910092960866, 68277493107862538543),
  ([8,6,2,1,1,1], 812648460698223689920486, 68277493107948304223),
  ([8,6,1,1,1,1,1], 1089241428387977225928106, 68277159548151599564),
  ([8,5,5,1], 28187116350542096497746, 68277143626447029443),
  ([8,5,4,2], 264143024333935753760885, 68277142832166992123),
  ([8,5,4,1,1], 264143024333935753760885, 68277142832166983303)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_12_ok : b19_12.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_13 : List Cert := [
  ([8,5,3,3], 288424034335284625168083, 68277142830369987683),
  ([8,5,3,2,1], 657178635350156808865, 68277142830361996322),
  ([8,5,3,1,1,1], 799572144333935753760885, 68277142073990584043),
  ([8,5,2,2,2], 14419726358610310410067, 68277142828732634504),
  ([8,5,2,2,1,1], 800194736333935753760885, 68277142073990575223),
  ([8,5,2,1,1,1,1], 1351352414618223689920486, 68277158753871552983),
  ([8,5,1,1,1,1,1,1], 1640433267107950409928087, 3406115930952766004),
  ([8,4,4,3], 26874765733381251226146, 68277142037891029643),
  ([8,4,4,2,1], 660365517907459224946, 68277142037886919523),
  ([8,4,4,1,1,1], 537460830219372877784807, 68277142072193579603),
  ([8,4,3,3,1], 26247258123341059546545, 68277142034362923362),
  ([8,4,3,2,2], 14418014219832448809327, 68277142034448495002)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_13_ok : b19_13.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_14 : List Cert := [
  ([8,4,3,2,1,1], 1048608858123350156808865, 68277142072185588242),
  ([8,4,3,1,1,1,1], 1363805806797910092960866, 68277158752070473703),
  ([8,4,2,2,2,1], 826441736397935753760885, 68277142072271363183),
  ([8,4,2,2,1,1,1], 1363836936397910092960866, 68277158752066575263),
  ([8,4,2,1,1,1,1,1], 1641086980506196813120467, 3406115929151677463),
  ([8,4,1,1,1,1,1,1,1], 2179206431139924813128067, 1433974806171137005784),
  ([8,3,3,3,2], 800197845627392259546545, 68277142034448689483),
  ([8,3,3,3,1,1], 537434611732556941770067, 68277142072185782723),
  ([8,3,3,2,2,1], 826441810330735753760885, 68277142072271354363),
  ([8,3,3,2,1,1,1], 1363837010330710092960866, 68277158752066566443),
  ([8,3,3,1,1,1,1,1], 66261893939872131249287, 3406115929147584983),
  ([8,3,2,2,2,2], 28314927104595210248927, 68277142110094213283)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_14_ok : b19_14.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_15 : List Cert := [
  ([8,3,2,2,2,1,1], 1352076493005423689920486, 68277158752152332123),
  ([8,3,2,2,1,1,1,1], 1641090253005396813120467, 3406115929147779023),
  ([8,3,2,1,1,1,1,1,1], 2179207987405371213280447, 1433974806171132912863),
  ([8,3,1,1,1,1,1,1,1,1], 2468256403466299213288047, 632314767202886662711244),
  ([8,2,2,2,2,2,1], 1103072628940937225928106, 68277158789975191484),
  ([8,2,2,2,2,1,1,1], 1640467828940910409928087, 3406115929233545144),
  ([8,2,2,2,1,1,1,1,1], 2179206516940884813128067, 1433974806171133107344),
  ([8,2,2,1,1,1,1,1,1,1], 2468256403660859213288047, 632314767202886662702424),
  ([8,2,1,1,1,1,1,1,1,1,1], 2744852820377633613296027, 278850744214154435299898384),
  ([8,1,1,1,1,1,1,1,1,1,1,1], 1641123105080012870914127, 122973178130319787384303511225),
  ([7,7,5], 838897030381569351249280, 309647698735008823),
  ([7,7,4,1], 40634311290912393920504, 309646904454962242)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_15_ok : b19_15.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_16 : List Cert := [
  ([7,7,3,2], 262802908170296720160883, 309646902653882962),
  ([7,7,3,1,1], 262802908170296720160883, 309646902649984522),
  ([7,7,2,2,1], 275254748170296720160883, 309646902649975702),
  ([7,7,2,1,1,1], 812648391290912393920504, 309646902735741382),
  ([7,7,1,1,1,1,1], 1089241092538504064177285, 309646940558600743),
  ([7,6,6], 539531694491166784977703, 155525598496431583),
  ([7,6,5,1], 54460514938912265920506, 155175320995889362),
  ([7,6,4,2], 264143032944696649760886, 155174526715852042),
  ([7,6,4,1,1], 264143032944696649760886, 155174526715843222),
  ([7,6,3,3], 288424034938912256809322, 155174524918847602),
  ([7,6,3,2,1], 657183539767372808866, 155174524910856241),
  ([7,6,3,1,1,1], 799572152944696649760886, 155174524996631182)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_16_ok : b19_16.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_17 : List Cert := [
  ([7,6,2,2,2], 288394461195347347400083, 155174524911050722),
  ([7,6,2,2,1,1], 800194744944696649760886, 155174524996622362),
  ([7,6,2,1,1,1,1], 1089208418938912265920506, 7724414972184442),
  ([7,6,1,1,1,1,1,1], 1889470071419398665928106, 3251644347493693123),
  ([7,5,5,2], 15827034339405184808883, 154825043495356402),
  ([7,5,5,1,1], 13867426621495306400826, 154825043495347582),
  ([7,5,4,3], 537462387107922310561285, 154824249219393922),
  ([7,5,4,2,1], 753754726968713608885, 154824249215301001),
  ([7,5,4,1,1,1], 537462387107922310561285, 154823491042985842),
  ([7,5,3,3,1], 13172904141906048682423, 154824247418288182),
  ([7,5,3,2,2], 26869927957098246586124, 154824245780952202),
  ([7,5,3,2,1,1], 786464858726968713608885, 154823491038892921)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_17_ok : b19_17.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_18 : List Cert := [
  ([7,5,3,1,1,1,1], 1350698607216696649760886, 7723620692147122),
  ([7,5,2,2,2,1], 551190540707922310561285, 154823489323764982),
  ([7,5,2,2,1,1,1], 1350729736816696649760886, 7723620692138302),
  ([7,5,2,1,1,1,1,1], 1902575620730911049920486, 3251643553213646542),
  ([7,5,1,1,1,1,1,1,1], 2192280863355397449928086, 1433820333795198974863),
  ([7,4,4,4], 564265050758145293002462, 154823456740435882),
  ([7,4,4,3,1], 720986748417411234465, 154823454939321322),
  ([7,4,4,2,2], 13762654627895235240886, 154823451496813141),
  ([7,4,4,2,1,1], 524320936765495168832466, 154823489241880102),
  ([7,4,4,1,1,1,1], 537559130737669315217706, 7723618895142682),
  ([7,4,3,3,2], 26935308493853635218485, 154823451497007181),
  ([7,4,3,3,1,1], 262180209459767171241666, 154823489234100421)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_18_ok : b19_18.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_19 : List Cert := [
  ([7,4,3,2,2,1], 825755242906168713608885, 154823489319672061),
  ([7,4,3,2,1,1,1], 1363150442906167372808866, 7723618887151321),
  ([7,4,3,1,1,1,1,1], 1903198290339895372960866, 3251643551412567262),
  ([7,4,2,2,2,2], 41980891146296326585706, 154506609403954423),
  ([7,4,2,2,2,1,1], 1352042086819896649760886, 7723618972926262),
  ([7,4,2,2,1,1,1,1], 1903199846819895372960866, 3251643551408668822),
  ([7,4,2,1,1,1,1,1,1], 2192313549025309773120466, 1433820333793397886322),
  ([7,4,1,1,1,1,1,1,1,1], 2468911681556996173128066, 632314612730508927675883),
  ([7,3,3,3,3], 301467410464308608186485, 154822770771304804),
  ([7,3,3,3,2,1], 551224938526802310561285, 154823489319866542),
  ([7,3,3,3,1,1,1], 577439338547255177609706, 7723618887345802),
  ([7,3,3,2,2,2], 15830548705868992648925, 154506609403945603)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_19_ok : b19_19.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_20 : List Cert := [
  ([7,3,3,2,2,1,1], 1352042090516536649760886, 7723618972917442),
  ([7,3,3,2,1,1,1,1], 1903199850516535372960866, 3251643551408660002),
  ([7,3,3,1,1,1,1,1,1], 290554183967238406593306, 1433820333793393793842),
  ([7,3,2,2,2,2,1], 1103072624650272265920506, 7390059176212342),
  ([7,3,2,2,2,1,1,1], 1902611824650271049920486, 3251643551494425682),
  ([7,3,2,2,1,1,1,1,1], 2192313712650269773120466, 1433820333793393987882),
  ([7,3,2,1,1,1,1,1,1,1], 2468911759370268493280446, 632314612730508923582962),
  ([7,3,1,1,1,1,1,1,1,1,1], 2744885588173314893288046, 278850744059682057560788183),
  ([7,2,2,2,2,2,2], 1129319879066240003545725, 14745886687598983),
  ([7,2,2,2,2,2,1,1], 1890161631447046665928106, 3251309991697721023),
  ([7,2,2,2,2,1,1,1,1], 2192282591447045449928086, 1433820333793479754003),
  ([7,2,2,2,1,1,1,1,1,1], 2468911685847044173128066, 632314612730508923777443)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_20_ok : b19_20.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_21 : List Cert := [
  ([7,2,2,1,1,1,1,1,1,1,1], 2744885588183042893288046, 278850744059682057560779363),
  ([7,2,1,1,1,1,1,1,1,1,1,1], 3020828279418881613296026, 122973178130165315006564391763),
  ([7,1,1,1,1,1,1,1,1,1,1,1,1], 1365182105912021763545706, 54231171555402749445517157654644),
  ([6,6,6,1], 2787095144577414881701, 1053220757312121),
  ([6,6,5,2], 263587443139076172961302, 702943256779161),
  ([6,6,5,1,1], 263587443139076172961302, 702943256770341),
  ([6,6,4,3], 537462387528196166561304, 702148980816681),
  ([6,6,4,2,1], 753754961948489608904, 702148976723760),
  ([6,6,4,1,1,1], 537462387528196166561304, 702147261595821),
  ([6,6,3,3,1], 13172904346244099840903, 702147179710941),
  ([6,6,3,2,2], 14418010726968643521703, 702147171931260),
  ([6,6,3,2,1,1], 786464858961948489608904, 702147257502900)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_21_ok : b19_21.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_22 : List Cert := [
  ([6,6,3,1,1,1,1], 15828591248385670561285, 7374137471651481),
  ([6,6,2,2,2,1], 551190541128196166561304, 702147257697381),
  ([6,6,2,2,1,1,1], 40016290641948483856066, 7374137471642661),
  ([6,6,2,1,1,1,1,1], 290455573300788938248046, 3251294069993150901),
  ([6,6,1,1,1,1,1,1,1], 1127886283366968646592068, 1433819984311978479222),
  ([6,5,5,3], 537398571868748938432041, 352665760321041),
  ([6,5,5,2,1], 660443965546368649245, 352665756228120),
  ([6,5,5,1,1,1], 263494206054991629296025, 19068136858581),
  ([6,5,4,4], 301536219137053706432041, 351873281363001),
  ([6,5,4,3,1], 26250449530909702409285, 351871480274460),
  ([6,5,4,2,2], 13764207207453696186082, 351871472486841),
  ([6,5,4,2,1,1], 524324049530909702409285, 17515684302360)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_22_ok : b19_22.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_23 : List Cert := [
  ([6,5,4,1,1,1,1], 1599737119355396102561285, 7373343195689001),
  ([6,5,3,3,2], 262802645197367296178083, 351866322621141),
  ([6,5,3,3,1,1], 13143327334991616192865, 17515676514741),
  ([6,5,3,2,2,1], 550504043130909702409285, 16757507894280),
  ([6,5,3,2,1,1,1], 1612187242936348425608885, 7373343191596080),
  ([6,5,3,1,1,1,1,1], 1915650130360834825760885, 3251293275713113581),
  ([6,5,2,2,2,2], 1076135527035396166561304, 33437388872481),
  ([6,5,2,2,2,1,1], 1600423527035396102561285, 7372585019280921),
  ([6,5,2,2,1,1,1,1], 1915651686840834825760885, 3251293275713104761),
  ([6,5,2,1,1,1,1,1,1], 2192936141036545545920485, 1433819983517698432641),
  ([6,5,1,1,1,1,1,1,1,1], 2468942811167769865928085, 632314612380233228222202),
  ([6,4,4,4,1], 2033336955929798426024, 351079001290401)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_23_ok : b19_23.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_24 : List Cert := [
  ([6,4,4,3,2], 13143335526428355217285, 350353404348261),
  ([6,4,4,3,1,1], 262180134952988355217665, 17512241971461),
  ([6,4,4,2,2,1], 275254481551874752177285, 16757500106661),
  ([6,4,4,2,1,1,1], 263459639747585603232866, 7373341394583261),
  ([6,4,4,1,1,1,1,1], 540678558168065485288807, 3251293273916109141),
  ([6,4,3,3,3], 288363487242318336177703, 350391231096801),
  ([6,4,3,3,2,1], 550568018155549702409285, 16755788673420),
  ([6,4,3,3,1,1,1], 55738532259892675217666, 7373339757247281),
  ([6,4,3,2,2,2], 1089863762145308489608904, 33437384779560),
  ([6,4,3,2,2,1,1], 1614151762145308425608885, 7372585015188000),
  ([6,4,3,2,1,1,1,1], 1916272722145308364808865, 3251293273908117780),
  ([6,4,3,1,1,1,1,1,1], 2192967274516994764960865, 1433819983515897353361)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_24_ok : b19_24.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_25 : List Cert := [
  ([6,4,2,2,2,2,1], 1378322104340994825760886, 7389264896175021),
  ([6,4,2,2,2,1,1,1], 1915717304340994825760885, 3251292517536705501),
  ([6,4,2,2,1,1,1,1,1], 2192967352340994764960865, 1433819983515893454921),
  ([6,4,2,1,1,1,1,1,1,1], 2468944445451265485120465, 632314612380231427133661),
  ([6,4,1,1,1,1,1,1,1,1,1], 2744887222477849805128065, 278850744059331780064330062),
  ([6,3,3,3,3,1], 840895774741017859217285, 16793611532781),
  ([6,3,3,3,2,2], 1076137246926340166561304, 33435669651621),
  ([6,3,3,3,2,1,1], 1600425246926340102561285, 7372583300060061),
  ([6,3,3,3,1,1,1,1], 16580698339379398409667, 3251293272278755962),
  ([6,3,3,2,2,2,1], 1378322104525826825760886, 7389264896166201),
  ([6,3,3,2,2,1,1,1], 1915717304525826825760885, 3251292517536696681),
  ([6,3,3,2,1,1,1,1,1], 2192967352525826764960865, 1433819983515893446101)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_25_ok : b19_25.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_26 : List Cert := [
  ([6,3,3,1,1,1,1,1,1,1], 2110470807564313920177667, 632314612380231423041181),
  ([6,3,2,2,2,2,2], 1131254751232513609920504, 14745092407552401),
  ([6,3,2,2,2,2,1,1], 1903924191232513545920486, 3251309197417674441),
  ([6,3,2,2,2,1,1,1,1], 2192937951232513545920485, 1433819982759522024561),
  ([6,3,2,2,1,1,1,1,1,1], 2468944453632513485120465, 632314612380231423235221),
  ([6,3,2,1,1,1,1,1,1,1,1], 2744887226368513421280445, 278850744059331780060237141),
  ([6,3,1,1,1,1,1,1,1,1,1,1], 3020828361328665741288045, 122973178130164964729063858802),
  ([6,2,2,2,2,2,2,1], 1654953009572352265928087, 3258665024929061082),
  ([6,2,2,2,2,2,1,1,1], 2192348209572352265928086, 1433819999439403002762),
  ([6,2,2,2,2,1,1,1,1,1], 2468942897572352265928085, 632314612379475051814122),
  ([6,2,2,2,1,1,1,1,1,1,1], 2744887222692352205128065, 278850744059331780060431622),
  ([6,2,2,1,1,1,1,1,1,1,1,1], 3020828361329152141288045, 122973178130164964729063849982)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_26_ok : b19_26.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_27 : List Cert := [
  ([6,2,1,1,1,1,1,1,1,1,1,1,1], 3296769418066944077296025, 54231171555402749095239657112422),
  ([6,1,1,1,1,1,1,1,1,1,1,1,1,1], 1089242204472022144177285, 23915946655932612350650411286042943),
  ([5,5,5,4], 14521467106385923377280, 2390060867360),
  ([5,5,5,3,1], 13177733571074825617661, 2388259743980),
  ([5,5,5,2,2], 13762892216834765288082, 2388244379981),
  ([5,5,5,2,1,1], 13172830659585545776065, 19068136832561),
  ([5,5,5,1,1,1,1], 302779691059278227360864, 7372550716730960),
  ([5,5,4,4,1], 13177827338754764824482, 1595780785940),
  ([5,5,4,3,2], 13143249336348364977280, 75903797219),
  ([5,5,4,3,1,1], 262180212767234768009244, 16717961916059),
  ([5,5,4,2,2,1], 691409336348364976085, 16755699009299),
  ([5,5,4,2,1,1,1], 28182122947609808024826, 7372548915616400)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_27_ok : b19_27.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_28 : List Cert := [
  ([5,5,4,1,1,1,1,1], 53185908787715990424826, 3251292481437151100),
  ([5,5,3,3,3], 1061716214179868364961282, 113726462099),
  ([5,5,3,3,2,1], 524945249075228368161244, 16755784580939),
  ([5,5,3,3,1,1,1], 15075086376989584160866, 7372545473108219),
  ([5,5,3,2,2,2], 26873283389954768016504, 33435587766740),
  ([5,5,3,2,2,1,1], 39356170711092752160864, 7372583218175180),
  ([5,5,3,2,1,1,1,1], 800850247936514771209247, 3251292481433040980),
  ([5,5,3,1,1,1,1,1,1], 607551737907715993624824, 1433819982723418395320),
  ([5,5,2,2,2,2,1], 43294887956532813128083, 7389263099170580),
  ([5,5,2,2,2,1,1,1], 28837654784028435376067, 3251292515739701060),
  ([5,5,2,2,1,1,1,1,1], 290563719372829584320464, 1433819982723418386500),
  ([5,5,2,1,1,1,1,1,1,1], 1888913489952307289608869, 632314612379438948175620)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_28_ok : b19_28.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_29 : List Cert := [
  ([5,5,1,1,1,1,1,1,1,1,1], 2704777953505847065608864, 278850744059330987585372021),
  ([5,4,4,4,2], 526255886952450755216483, 75989562899),
  ([5,4,4,4,1,1], 262211432653875408009244, 16718047681739),
  ([5,4,4,3,3], 799572135958530825617661, 113726656139),
  ([5,4,4,3,2,1], 550568026123777484809285, 16755784774979),
  ([5,4,4,3,1,1,1], 1612251222047745420817225, 7372545473302259),
  ([5,4,4,2,2,2], 786597646358530819216503, 33435579987059),
  ([5,4,4,2,2,1,1], 1048676110359554755216485, 7372583210395499),
  ([5,4,4,2,1,1,1,1], 577372733667891273608866, 3251292477909044819),
  ([5,4,4,1,1,1,1,1,1], 576817152422937753616467, 1433819982721621390880),
  ([5,4,3,3,3,1], 576749908203522640009244, 16793607439859),
  ([5,4,3,3,2,2], 1089868599307265424008904, 33435665558699)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_29_ok : b19_29.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_30 : List Cert := [
  ([5,4,3,3,2,1,1], 1614156599307265420808885, 7372583295967139),
  ([5,4,3,3,1,1,1,1], 1066275643404801417608866, 3251292477994616459),
  ([5,4,3,2,2,2,1], 1379008516107265417608866, 7389263091179219),
  ([5,4,3,2,2,1,1,1], 1916403716107265417608865, 3251292515731709699),
  ([5,4,3,2,1,1,1,1,1], 2192998404107265417608864, 1433819982719894178659),
  ([5,4,3,1,1,1,1,1,1,1], 2468946002125849737760864, 632314612379437147096340),
  ([5,4,2,2,2,2,2], 869179478017049740960883, 14745090606473120),
  ([5,4,2,2,2,2,1,1], 1903958511617049737760866, 3251309195616595160),
  ([5,4,2,2,2,1,1,1,1], 2192972271617049737760865, 1433819982757720945280),
  ([5,4,2,2,1,1,1,1,1,1], 2468946006017049737760864, 632314612379435427875480),
  ([5,4,2,1,1,1,1,1,1,1,1], 2744887304192563273920464, 278850744059330985784283480),
  ([5,4,1,1,1,1,1,1,1,1,1,1], 3020828365219892489928064, 122973178130164963934787896321)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_30_ok : b19_30.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_31 : List Cert := [
  ([5,3,3,3,3,2], 578160562186317008161302, 33473488426880),
  ([5,3,3,3,3,1,1], 28219965645953545761666, 7372621118835320),
  ([5,3,3,3,2,2,1], 1378322272266291340960886, 7389263176954160),
  ([5,3,3,3,2,1,1,1], 1915717472266291340960885, 3251292515817484640),
  ([5,3,3,3,1,1,1,1,1], 578881376257153305608867, 1433819982719979953600),
  ([5,3,3,2,2,2,2], 869179478026291340960883, 14745090602574680),
  ([5,3,3,2,2,2,1,1], 1903958511626291337760866, 3251309195612696720),
  ([5,3,3,2,2,1,1,1,1], 2192972271626291337760865, 1433819982757717046840),
  ([5,3,3,2,1,1,1,1,1,1], 2468946006026291337760864, 632314612379435423977040),
  ([5,3,3,1,1,1,1,1,1,1,1], 383587451290369305761247, 278850744059330985776495861),
  ([5,3,2,2,2,2,2,1], 1654954729881625673920467, 3258665023127972540),
  ([5,3,2,2,2,2,1,1,1], 2192349929881625673920466, 1433819999437601914220)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_31_ok : b19_31.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_32 : List Cert := [
  ([5,3,2,2,2,1,1,1,1,1], 2468944617881625673920465, 632314612379473250725580),
  ([5,3,2,2,1,1,1,1,1,1,1], 2744887304601625673920464, 278850744059330984065062620),
  ([5,3,2,1,1,1,1,1,1,1,1,1], 3020828365414425670880444, 122973178130164963934783803400),
  ([5,3,1,1,1,1,1,1,1,1,1,1,1], 3296769418271233286888044, 54231171555402749094445377075101),
  ([5,2,2,2,2,2,2,2], 616759402550381004808943, 6502584955649481221),
  ([5,2,2,2,2,2,2,1,1], 2179899736494617609928067, 1433827355265113300861),
  ([5,2,2,2,2,2,1,1,1,1], 2468913496494617609928066, 632314612396153131703781),
  ([5,2,2,2,2,1,1,1,1,1,1], 2744887230894617609928065, 278850744059331021887921981),
  ([5,2,2,2,1,1,1,1,1,1,1,1], 3020828365230617609928064, 122973178130164963933068675461),
  ([5,2,2,1,1,1,1,1,1,1,1,1,1], 3296769418271257606888044, 54231171555402749094445377066281),
  ([5,2,1,1,1,1,1,1,1,1,1,1,1,1], 3572710470913587203696024, 23915946655932612350649617005996361),
  ([5,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 813325814072022160008864, 10546932475266282046636480305364356122)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_32_ok : b19_32.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_33 : List Cert := [
  ([4,4,4,4,3], 290331124328476352648860, 113812422259),
  ([4,4,4,4,2,1], 576720171633793290257201, 16755870541099),
  ([4,4,4,4,1,1,1], 1087963238636701568160462, 7372545559068379),
  ([4,4,4,3,3,1], 1051299024937524678416465, 16793607634339),
  ([4,4,4,3,2,2], 1076137247139918090401304, 33435665753179),
  ([4,4,4,3,2,1,1], 1600425247139918090241285, 7372583296161619),
  ([4,4,4,3,1,1,1,1], 542118732186190217600445, 3251292477994810939),
  ([4,4,4,2,2,2,1], 1061817553101952138576503, 7389263091373699),
  ([4,4,4,2,2,1,1,1], 290455732235932164008807, 3251292515731904179),
  ([4,4,4,2,1,1,1,1,1], 528259760149173824488045, 1433819982719894373139),
  ([4,4,4,1,1,1,1,1,1,1], 314781130773223687216408, 632314612379435338396579),
  ([4,4,3,3,3,2], 578160562186318090401302, 33473488418059)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_33_ok : b19_33.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_34 : List Cert := [
  ([4,4,3,3,3,1,1], 81364750951527872800482, 7372621118826499),
  ([4,4,3,3,2,2,1], 1378322272266292487040886, 7389263176945339),
  ([4,4,3,3,2,1,1,1], 1915717472266292487040885, 3251292515817475819),
  ([4,4,3,3,1,1,1,1,1], 345642026004993289920444, 1433819982719979944779),
  ([4,4,3,2,2,2,2], 869179478026292487040883, 14745090602565859),
  ([4,4,3,2,2,2,1,1], 1903958511626292486880866, 3251309195612687899),
  ([4,4,3,2,2,1,1,1,1], 2192972271626292486880865, 1433819982757717038019),
  ([4,4,3,2,1,1,1,1,1,1], 2468946006026292486880864, 632314612379435423968219),
  ([4,4,3,1,1,1,1,1,1,1,1], 1850084918487271687200830, 278850744059330983975398499),
  ([4,4,2,2,2,2,2,1], 540021907867162900000507, 3258665023123880059),
  ([4,4,2,2,2,2,1,1,1], 267422937765044496640485, 1433819999437597821739),
  ([4,4,2,2,2,1,1,1,1,1], 119511470705356871368083, 632314612379473246633099)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_34_ok : b19_34.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_35 : List Cert := [
  ([4,4,2,2,1,1,1,1,1,1,1], 1907360247818854471848062, 278850744059330984060970139),
  ([4,4,2,1,1,1,1,1,1,1,1,1], 897230448066689288160830, 122973178130164963932986790580),
  ([4,4,1,1,1,1,1,1,1,1,1,1,1], 411746498388994625920824, 54231171555402749094443580070660),
  ([4,3,3,3,3,3], 55804240486967363521701, 50153369395819),
  ([4,3,3,3,3,2,1], 1103107043738625284000506, 7389300999804259),
  ([4,3,3,3,3,1,1,1], 1089241592227874700801665, 3251292553640334739),
  ([4,3,3,3,2,2,2], 1131254755738625284000504, 14745090688331539),
  ([4,3,3,3,2,2,1,1], 1903924195738625283840486, 3251309195698453579),
  ([4,3,3,3,2,1,1,1,1], 2192937955738625283840485, 1433819982757802803699),
  ([4,3,3,3,1,1,1,1,1,1], 632718950636114049121246, 632314612379435509733899),
  ([4,3,3,2,2,2,2,1], 1654954729882625283680467, 3258665023124074099),
  ([4,3,3,2,2,2,1,1,1], 2192349929882625283680466, 1433819999437598015779)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_35_ok : b19_35.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_36 : List Cert := [
  ([4,3,3,2,2,1,1,1,1,1], 2468944617882625283680465, 632314612379473246827139),
  ([4,3,3,2,1,1,1,1,1,1,1], 2744887304602625283680464, 278850744059330984061164179),
  ([4,3,3,1,1,1,1,1,1,1,1,1], 2962300040202301505120830, 122973178130164963932979010899),
  ([4,3,2,2,2,2,2,2], 620832789340161283680462, 6502584955645388299),
  ([4,3,2,2,2,2,2,1,1], 2179899736709121283520447, 1433827355265109207939),
  ([4,3,2,2,2,2,1,1,1,1], 2468913496709121283520446, 632314612396153127610859),
  ([4,3,2,2,2,1,1,1,1,1,1], 2744887231109121283520445, 278850744059331021883829059),
  ([4,3,2,2,1,1,1,1,1,1,1,1], 3020828365445121283520444, 122973178130164963933064582539),
  ([4,3,2,1,1,1,1,1,1,1,1,1,1], 3296769418280961283520443, 54231171555402749094443572079299),
  ([4,3,1,1,1,1,1,1,1,1,1,1,1,1], 3572710470914073664328043, 23915946655932612350649615204917080),
  ([4,2,2,2,2,2,2,2,1], 1930895786835482880328048, 1437071275197630725440),
  ([4,2,2,2,2,2,2,1,1,1], 2468290986835482880328047, 632314619751980639006320)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_36_ok : b19_36.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_37 : List Cert := [
  ([4,2,2,2,2,2,1,1,1,1,1], 2744885674835482880328046, 278850744059347701764816080),
  ([4,2,2,2,2,1,1,1,1,1,1,1], 3020828361555482880328045, 122973178130164963970887450720),
  ([4,2,2,2,1,1,1,1,1,1,1,1,1], 3296769418272282880328044, 54231171555402749094443657854240),
  ([4,2,2,1,1,1,1,1,1,1,1,1,1,1], 3572710470914074880328043, 23915946655932612350649615201018640),
  ([4,2,1,1,1,1,1,1,1,1,1,1,1,1,1], 3848651523545704960176023, 10546932475266282046636480303563267580),
  ([4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 537910774072022160640443, 4651197221592430382566687813869599922181),
  ([3,3,3,3,3,3,1], 540216935026819904361603, 7405980880782459),
  ([3,3,3,3,3,2,2], 842894975203841420809280, 14745128511190899),
  ([3,3,3,3,3,2,1,1], 1890163352187444483240106, 3251309233521312939),
  ([3,3,3,3,3,1,1,1,1], 1328421363938898310432068, 1433819982795625663059),
  ([3,3,3,3,2,2,2,1], 1654953009787444483232087, 3258665023209840219),
  ([3,3,3,3,2,2,1,1,1], 2192348209787444483232086, 1433819999437683781899)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_37_ok : b19_37.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_38 : List Cert := [
  ([3,3,3,3,2,1,1,1,1,1], 2468942897787444483232085, 632314612379473332593259),
  ([3,3,3,3,1,1,1,1,1,1,1], 2704974164592643974408448, 278850744059330984146930299),
  ([3,3,3,2,2,2,2,2], 292989113592324102424440, 6502584955645582779),
  ([3,3,3,2,2,2,2,1,1], 2179899736494644483224067, 1433827355265109402419),
  ([3,3,3,2,2,2,1,1,1,1], 2468913496494644483224066, 632314612396153127805339),
  ([3,3,3,2,2,1,1,1,1,1,1], 2744887230894644483224065, 278850744059331021884023539),
  ([3,3,3,2,1,1,1,1,1,1,1,1], 3020828365230644483224064, 122973178130164963933064777019),
  ([3,3,3,1,1,1,1,1,1,1,1,1,1], 3290084341586433923552806, 54231171555402749094443572273779),
  ([3,3,2,2,2,2,2,2,1], 1930895786835482883216048, 1437071275197630716619),
  ([3,3,2,2,2,2,2,1,1,1], 2468290986835482883216047, 632314619751980638997499),
  ([3,3,2,2,2,2,1,1,1,1,1], 2744885674835482883216046, 278850744059347701764807259),
  ([3,3,2,2,2,1,1,1,1,1,1,1], 3020828361555482883216045, 122973178130164963970887441899)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_38_ok : b19_38.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_39 : List Cert := [
  ([3,3,2,2,1,1,1,1,1,1,1,1,1], 3296769418272282883216044, 54231171555402749094443657845419),
  ([3,3,2,1,1,1,1,1,1,1,1,1,1,1], 3572710470914074883216043, 23915946655932612350649615201009819),
  ([3,3,1,1,1,1,1,1,1,1,1,1,1,1,1], 3519294878049081987232023, 10546932475266282046636480303559175099),
  ([3,2,2,2,2,2,2,2,2], 109455545592402057776161, 2867639965439616044499),
  ([3,2,2,2,2,2,2,2,1,1], 2455840789341775488008028, 632317863671913160505739),
  ([3,2,2,2,2,2,2,1,1,1,1], 2744854549341775488008027, 278850744066703529276193459),
  ([3,2,2,2,2,2,1,1,1,1,1,1], 3020828283741775488008026, 122973178130164980650768419659),
  ([3,2,2,2,2,1,1,1,1,1,1,1,1], 3296769418077775488008025, 54231171555402749094481480704339),
  ([3,2,2,2,1,1,1,1,1,1,1,1,1,1], 3572710470913615488008024, 23915946655932612350649615286775499),
  ([3,2,2,1,1,1,1,1,1,1,1,1,1,1,1], 3848651523545705088008023, 10546932475266282046636480303559369139),
  ([3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 4124592576177285312008022, 4651197221592430382566687813869595829259),
  ([3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 273145334072022160664022, 2051177974722261798711909325916491760517120)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_39_ok : b19_39.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b19_40 : List Cert := [
  ([2,2,2,2,2,2,2,2,2,1], 2195009151848041155520560, 633748432362155145834059),
  ([2,2,2,2,2,2,2,2,1,1,1], 1972188390248041155520540, 278850747310623461797702139),
  ([2,2,2,2,2,2,2,1,1,1,1,1], 1723905258344041155520520, 122973178130172336478279806299),
  ([2,2,2,2,2,2,1,1,1,1,1,1,1], 1475558470514281155520500, 54231171555402749111161361682539),
  ([2,2,2,2,2,1,1,1,1,1,1,1,1,1], 1227211523544706755520480, 23915946655932612350649653109634859),
  ([2,2,2,2,1,1,1,1,1,1,1,1,1,1,1], 978864576177282819520460, 10546932475266282046636480303645135259),
  ([2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], 730517628808864259680440, 4651197221592430382566687813869596023739),
  ([2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 482170681440443213280820, 2051177974722261798711909325916491760508299),
  ([2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 233823734072022160664801, 904569486852517453231952012729172866383964939),
  ([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 4952415734072022160664820, 398915143701960196875290837613565234075328537659)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19_40_ok : b19_40.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d19 : List Cert := b19_0 ++ b19_1 ++ b19_2 ++ b19_3 ++ b19_4 ++ b19_5 ++ b19_6 ++ b19_7 ++ b19_8 ++ b19_9 ++ b19_10 ++ b19_11 ++ b19_12 ++ b19_13 ++ b19_14 ++ b19_15 ++ b19_16 ++ b19_17 ++ b19_18 ++ b19_19 ++ b19_20 ++ b19_21 ++ b19_22 ++ b19_23 ++ b19_24 ++ b19_25 ++ b19_26 ++ b19_27 ++ b19_28 ++ b19_29 ++ b19_30 ++ b19_31 ++ b19_32 ++ b19_33 ++ b19_34 ++ b19_35 ++ b19_36 ++ b19_37 ++ b19_38 ++ b19_39 ++ b19_40

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d19_shape : d19.map (fun z => z.1) = parts 20 19 19 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d19_ok : d19.all (fun z => decide (good z)) = true := by
  unfold d19
  exact appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (b19_0_ok) b19_1_ok) b19_2_ok) b19_3_ok) b19_4_ok) b19_5_ok) b19_6_ok) b19_7_ok) b19_8_ok) b19_9_ok) b19_10_ok) b19_11_ok) b19_12_ok) b19_13_ok) b19_14_ok) b19_15_ok) b19_16_ok) b19_17_ok) b19_18_ok) b19_19_ok) b19_20_ok) b19_21_ok) b19_22_ok) b19_23_ok) b19_24_ok) b19_25_ok) b19_26_ok) b19_27_ok) b19_28_ok) b19_29_ok) b19_30_ok) b19_31_ok) b19_32_ok) b19_33_ok) b19_34_ok) b19_35_ok) b19_36_ok) b19_37_ok) b19_38_ok) b19_39_ok) b19_40_ok

private def b20_0 : List Cert := [
  ([20], 5809285318559556786703580, 3694353145823853383262068447139227632771617587260019),
  ([19,1], 28320265927977839335161, 8377218017741164134381107589884869915581899290837),
  ([18,2], 276667213296398891966740, 18995959223902866517870992267312630194063272956),
  ([18,1,1], 5243640653296398891966742, 18995959223902866517870992267312630194063264136),
  ([17,3], 10499627853296398891966440, 43074737469167497772950095844246326974758355),
  ([17,2,1], 24108534072022160664022, 43074737469167497772950095844246326970665434),
  ([17,1,1,1], 10747940394264819944598323, 43074737469167497772950095844246326970859915),
  ([16,4], 11272887117296398891960860, 97675141653441038033900444091263317587034),
  ([16,3,1], 525458934072022160656023, 97675141653441038033900444091261516498493),
  ([16,2,2], 5243670647825617073656253, 97675141653441038033900444091261512406013),
  ([16,2,1,1], 10486930934072022160656023, 97675141653441038033900444091261512600053),
  ([16,1,1,1,1], 16266037015617240997229904, 97675141653441038033900444091261598366174)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_0_ok : b20_0.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_1 : List Cert := [
  ([15,5], 11324655642096398891857280, 221485581980591922979366087170827886993),
  ([15,4,1], 812703222072022160496024, 221485581980591922979366086376547840412),
  ([15,3,2], 5256076790072022160648043, 221485581980591922979366086374746761132),
  ([15,3,1,1], 5256076790072022160648043, 221485581980591922979366086374742862692),
  ([15,2,2,1], 5505113590072022160648043, 221485581980591922979366086374742853872),
  ([15,2,1,1,1], 16252984822072022160496024, 221485581980591922979366086374828619552),
  ([15,1,1,1,1,1], 21784821850770622049861485, 221485581980591922979366086412651478913),
  ([14,6], 11327899346416398889945700, 502234879774584859363992992802874232),
  ([14,5,1], 1089211074872022157296025, 502234879774584859363642715302332011),
  ([14,4,2], 5282861353272022160488044, 502234879774584859363641921022294691),
  ([14,4,1,1], 5282861353272022160488044, 502234879774584859363641921022285871),
  ([14,3,3], 10747971852117325511600644, 502234879774584859363641919225290251)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_1_ok : b20_1.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_2 : List Cert := [
  ([14,3,2,1], 13144361272022160640443, 502234879774584859363641919217298890),
  ([14,3,1,1,1], 15991443753272022160488044, 502234879774584859363641919303073831),
  ([14,2,2,2], 537463084884787911600524, 502234879774584859363641919217493371),
  ([14,2,2,1,1], 16003895593272022160488044, 502234879774584859363641919303065011),
  ([14,2,1,1,1,1], 21784169154872022157296025, 502234879774584859363641957125923931),
  ([14,1,1,1,1,1,1], 27303641092538505502493066, 502234879774584859363658637006902132),
  ([13,7], 11328094295536398854914120, 1138854602663457885806766334452751),
  ([13,6,1], 1365180549432022093296026, 1138854602663457731334388595333290),
  ([13,5,2], 5297307863352022157288045, 1138854602663457730984111094800330),
  ([13,5,1,1], 5297307863352022157288045, 1138854602663457730984111094791510),
  ([13,4,3], 10749247785272022160328064, 1138854602663457730983316818837850),
  ([13,4,2,1], 15075133752022160480444, 1138854602663457730983316814744929)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_2_ok : b20_2.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_3 : List Cert := [
  ([13,4,1,1,1], 10749247785272022160328064, 1138854602663457730983315099616990),
  ([13,3,3,1], 263458092525812627362212, 1138854602663457730983315017732110),
  ([13,3,2,2], 5244194096755789520420149, 1138854602663457730983315009952429),
  ([13,3,2,1,1], 15729297213752022160480444, 1138854602663457730983315095524069),
  ([13,3,1,1,1,1], 21771092183352022157288045, 1138854602663457730983352918392250),
  ([13,2,2,2,1], 11023810857272022160328064, 1138854602663457730983315095718550),
  ([13,2,2,1,1,1], 21771714775352022157288045, 1138854602663457730983352918383430),
  ([13,2,1,1,1,1,1], 27303608453432022093296026, 1138854602663457731000032799361190),
  ([13,1,1,1,1,1,1,1], 32822462054626925211124647, 1138854602663457738355860310747831),
  ([12,8], 11328105681187598218282540, 2582436740801741384626827614550),
  ([12,7,1], 1641123027256020813296027, 2582436740733619066043875932249),
  ([12,6,2], 5311137392952022093288046, 2582436740733464593666136822049)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_3_ok : b20_3.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_4 : List Cert := [
  ([12,6,1,1], 5311137392952022093288046, 2582436740733464593666136813229),
  ([12,5,3], 10750592629048022157128065, 2582436740733464243388640363929),
  ([12,5,2,1], 15827036472022157280445, 2582436740733464243388636271008),
  ([12,5,1,1,1], 10750592629048022157128065, 2582436740733464243388636465489),
  ([12,4,4], 16266037016658487383114411, 2582436740733464242596161405889),
  ([12,4,3,1], 525008992568022160320464, 2582436740733464242594360317348),
  ([12,4,2,2], 275253092599509064200207, 2582436740733464242594352529729),
  ([12,4,2,1,1], 10486480992568022160320464, 2582436740733464242592641096488),
  ([12,4,1,1,1,1], 21508982389048022157128065, 2582436740733464242630463955849),
  ([12,3,3,2], 5256052904850464163265350, 2582436740733464242592551432368),
  ([12,3,3,1,1], 5256052830222083108194069, 2582436740733464242592637004008),
  ([12,3,2,2,1], 11010080864568022160320464, 2582436740733464242592637198048)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_4_ok : b20_4.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_5 : List Cert := [
  ([12,3,2,1,1,1], 21757984860472022157280445, 2582436740733464242630459862928),
  ([12,3,1,1,1,1,1], 27302954608952022093288046, 2582436740733464259310340849949),
  ([12,2,2,2,2], 537495320668733463066131, 2582436740733464242592722964169),
  ([12,2,2,2,1,1], 21522710542648022157128065, 2582436740733464242630460057409),
  ([12,2,2,1,1,1,1], 27302985738552022093288046, 2582436740733464259310340841129),
  ([12,2,1,1,1,1,1,1], 32822460422456020813296027, 2582436740733471615137852227329),
  ([12,1,1,1,1,1,1,1,1], 38341283102731346260396228, 2582436740736715535070373736010),
  ([11,9], 11328106332379906765650960, 5855895735465587779443639629),
  ([11,8,1], 1917064151351995213296028, 5855865693523092697751744888),
  ([11,7,2], 5324936069636820813288047, 5855865625400774114800071848),
  ([11,7,1,1], 5324936069636820813288047, 5855865625400774114800063028),
  ([11,6,3], 10751315231441622093128066, 5855865625246301737065036488)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_5_ok : b20_5.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_6 : List Cert := [
  ([11,6,2,1], 16519991812822093280446, 5855865625246301737060943567),
  ([11,6,1,1,1], 10751315231441622093128066, 5855865625246301737061138048),
  ([11,5,4], 16266136863646422153928085, 5855865625245951461365582808),
  ([11,5,3,1], 525077713617622157120465, 5855865625245951459564494267),
  ([11,5,2,2], 5243571421875201808689382, 5855865625245951459560401787),
  ([11,5,2,1,1], 10486549713617622157120465, 5855865625245951459560595827),
  ([11,5,1,1,1,1], 16266136863646422153928085, 5855865625245950703189174728),
  ([11,4,4,1], 537498423719641885760865, 5855865625245950667085536227),
  ([11,4,3,2], 5256054383313622160160864, 5855865625245950665284456947),
  ([11,4,3,1,1], 5256054383313622160160864, 5855865625245950663565236087),
  ([11,4,2,2,1], 5505091183313622160160864, 5855865625245950663561337647),
  ([11,4,2,1,1,1], 21495844049617622157120465, 5855865625245950701388086187)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_6_ok : b20_6.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_7 : List Cert := [
  ([11,4,1,1,1,1,1], 27289849119441622093128066, 5855865625245967381269064388),
  ([11,3,3,3], 10498903335019059597290167, 5855865625245950663475757187),
  ([11,3,3,2,1], 5505682645713622160160864, 5855865625245950663561328827),
  ([11,3,3,1,1,1], 15741783327561984084346169, 5855865625245950701383993707),
  ([11,3,2,2,2], 16254926856399524299208984, 5855865625245950663647094507),
  ([11,3,2,2,1,1], 21522024043217622157120465, 5855865625245950701384187747),
  ([11,3,2,1,1,1,1], 27302299243012822093280446, 5855865625245967381264971467),
  ([11,3,1,1,1,1,1,1], 32822427730436820813288047, 5855865625253323208776366928),
  ([11,2,2,2,2,1], 16542631527326422153928085, 5855865625245950701469953868),
  ([11,2,2,2,1,1,1], 27290535527121622093128066, 5855865625245967381265165948),
  ([11,2,2,1,1,1,1,1], 32822429286916820813288047, 5855865625253323208776358108),
  ([11,2,1,1,1,1,1,1,1], 38341283021111995213296028, 5855865628497243141297866348)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_7_ok : b20_7.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_8 : List Cert := [
  ([11,1,1,1,1,1,1,1,1,1], 43860104155136567313019409, 5855867059065933383283194669),
  ([10,10], 11328106369034807313019380, 26557213719936284188095988),
  ([10,9,1], 2193005207566523213296029, 13308717079605258062515207),
  ([10,8,2], 5338733203481275213288048, 13278675137110176370629727),
  ([10,8,1,1], 5338733203481275213288048, 13278675137110176370620907),
  ([10,7,3], 10752006721571540813128067, 13278607014791593423031527),
  ([10,7,2,1], 17209999590100813280447, 13278607014791593418938606),
  ([10,7,1,1,1], 10752006721571540813128067, 13278607014791593419133087),
  ([10,6,4], 16266204123181782089928086, 13278606860319217485000607),
  ([10,6,3,1], 525113917680342093120466, 13278606860319215683912066),
  ([10,6,2,2], 5243537417043462685168567, 13278606860319215679819586),
  ([10,6,2,1,1], 10486585917680342093120466, 13278606860319215680013626)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_8_ok : b20_8.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_9 : List Cert := [
  ([10,6,1,1,1,1], 16266204123181782089928086, 13278606860319215765779747),
  ([10,5,5], 16266168165171232138937786, 13278606859969734264504967),
  ([10,5,4,1], 812684247290582153920485, 13278606859968939984458386),
  ([10,5,3,2], 5256059371965142156960865, 13278606859968938183379106),
  ([10,5,3,1,1], 5256059371965142156960865, 13278606859968938179480666),
  ([10,5,2,2,1], 5505096171965142156960865, 13278606859968938179471846),
  ([10,5,2,1,1,1], 16252965847290582153920485, 13278606859968181808050306),
  ([10,5,1,1,1,1,1], 27027706843181782089928086, 13278606859984861689028507),
  ([10,4,4,2], 275321655933526147904980, 13278606859968145704421066),
  ([10,4,4,1,1], 264146207160551956520867, 13278606859968145704412246),
  ([10,4,3,3], 289670926950486285771645, 13278606859968143907416626),
  ([10,4,3,2,1], 13143249341142160008864, 13278606859968142180204405)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_9_ok : b20_9.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_10 : List Cert := [
  ([10,4,3,1,1,1], 21234322719165142156960865, 13278606859968180006971026),
  ([10,4,2,2,2], 276660228540136064499304, 13278606859968142265979346),
  ([10,4,2,2,1,1], 21246774559165142156960865, 13278606859968180003072586),
  ([10,4,2,1,1,1,1], 27289192202480342093120466, 13278606859984859887939966),
  ([10,4,1,1,1,1,1,1], 32821772455971540813128067, 13278606867340687399326607),
  ([10,3,3,3,1], 5506401894840348436523667, 13278606859968142180398886),
  ([10,3,3,2,2], 288360288890966285768985, 13278606859968142265970526),
  ([10,3,3,2,1,1], 21246804132285142156960865, 13278606859968180003063766),
  ([10,3,3,1,1,1,1], 6294734688278222465458087, 13278606859984859883847486),
  ([10,3,2,2,2,1], 16542597202170582153920485, 13278606859968180088829446),
  ([10,3,2,2,1,1,1], 27290501202160342093120466, 13278606859984859884041526),
  ([10,3,2,1,1,1,1,1], 32822394962150100813280447, 13278606867340687395233686)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_10_ok : b20_10.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_11 : List Cert := [
  ([10,3,1,1,1,1,1,1,1], 38341281386521275213288048, 13278610111260619916751187),
  ([10,2,2,2,2,2], 6317675569981472138937786, 13278606859968217911688807),
  ([10,2,2,2,2,1,1], 27041531576365782089928086, 13278606859984859969807647),
  ([10,2,2,2,1,1,1,1], 32821806776355540813128067, 13278606867340687395428167),
  ([10,2,2,1,1,1,1,1,1], 38341281464345275213288048, 13278610111260619916742367),
  ([10,2,1,1,1,1,1,1,1,1], 43860104151054523213296029, 662424832016551306279027),
  ([10,1,1,1,1,1,1,1,1,1,1], 43860104155238428365650969, 278880854278968099943475428),
  ([9,9,2], 277357065850881485650962, 60220439274231936943686),
  ([9,9,1,1], 5243675145852492877650962, 60220439274231936934866),
  ([9,8,3], 10752696656078523213128068, 30178496779150249133046),
  ([9,8,2,1], 17899859979451213280448, 30178496779150245040125),
  ([9,8,1,1,1], 10752696656078523213128068, 30178496779150245234606)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_11_ok : b20_11.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_12 : List Cert := [
  ([9,7,4], 16266240254159060809928087, 30110374460569098539286),
  ([9,7,3,1], 525148495883988813120467, 30110374460567297450745),
  ([9,7,2,2], 275456004732987404962143, 30110374460567293358265),
  ([9,7,2,1,1], 10486620495883988813120467, 30110374460567293552305),
  ([9,7,1,1,1,1], 16266240254159060809928087, 30110374460567379318426),
  ([9,6,5], 21784828567759574025928106, 30110219988985639466406),
  ([9,6,4,1], 812687613964502089920486, 30110219988191359419825),
  ([9,6,3,2], 5256061259798230092960866, 30110219988189558340545),
  ([9,6,3,1,1], 5256061259798230092960866, 30110219988189554442105),
  ([9,6,2,2,1], 5505098059798230092960866, 30110219988189554433285),
  ([9,6,2,1,1,1], 16252969213964502089920486, 30110219988189640198965),
  ([9,6,1,1,1,1,1], 21784828567759574025928106, 30110219654629843494306)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_12_ok : b20_12.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_13 : List Cert := [
  ([9,5,5,1], 264182346547773450594027, 30110219638708138924185),
  ([9,5,4,2], 5282860486678742153760885, 30110219637913858886865),
  ([9,5,4,1,1], 5282860486678742153760885, 30110219637913858878045),
  ([9,5,3,3], 289670766829644941002928, 30110219637912061882425),
  ([9,5,3,2,1], 13143572707030156808865, 30110219637912053891064),
  ([9,5,3,1,1,1], 15991442886678742153760885, 30110219637155682478785),
  ([9,5,2,2,2], 288394534944931971258083, 30110219637910424529246),
  ([9,5,2,2,1,1], 16003894726678742153760885, 30110219637155682469965),
  ([9,5,2,1,1,1,1], 27027048292364502089920486, 30110219653835563447725),
  ([9,5,1,1,1,1,1,1], 32808665342159060809928087, 30110227009663074834366),
  ([9,4,4,3], 539394216376524881137723, 30110219637119582924385),
  ([9,4,4,2,1], 13174624287897681153248, 30110219637119578814265)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_13_ok : b20_13.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_14 : List Cert := [
  ([9,4,4,1,1,1], 10749216608667804425640548, 30110219637153885474345),
  ([9,4,3,3,1], 26902692261555280353328, 30110219637116054818104),
  ([9,4,3,2,2], 537400197346819094585725, 30110219637116140389744),
  ([9,4,3,2,1,1], 20972177162467030156808865, 30110219637153877482984),
  ([9,4,3,1,1,1,1], 27276116135958230092960866, 30110219653833762368445),
  ([9,4,2,2,2,1], 16528834727958742153760885, 30110219637153963257925),
  ([9,4,2,2,1,1,1], 27276738727958230092960866, 30110219653833758470005),
  ([9,4,2,1,1,1,1,1], 32821739610123988813120467, 30110227009661273745825),
  ([9,4,1,1,1,1,1,1,1], 38341248622798523213128068, 1502097124754088688086),
  ([9,3,3,3,2], 10762977370523212881137728, 30110219637116140584225),
  ([9,3,3,3,1,1], 11561207410709020425642548, 30110219637153877677465),
  ([9,3,3,2,2,1], 16528836206614742153760885, 30110219637153963249105)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_14_ok : b20_14.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_15 : List Cert := [
  ([9,3,3,2,1,1,1], 27276740206614230092960866, 30110219653833758461185),
  ([9,3,3,1,1,1,1,1], 17055090286605447690248948, 30110227009661269653345),
  ([9,3,2,2,2,2], 5269884121120844941002928, 30110219637191786108025),
  ([9,3,2,2,2,1,1], 27041529860108502089920486, 30110219653833844226865),
  ([9,3,2,2,1,1,1,1], 32821805060107988813120467, 30110227009661269847385),
  ([9,3,2,1,1,1,1,1,1], 38341279748107451213280448, 1502097124754084595165),
  ([9,3,1,1,1,1,1,1,1,1], 49102984069326011213288048, 632382889521469614393546),
  ([9,2,2,2,2,2,1], 22061452578818774025928106, 30110219653871667086226),
  ([9,2,2,2,2,1,1,1], 32809356578818260809928087, 30110227009661355613506),
  ([9,2,2,2,1,1,1,1,1], 38341250338817723213128068, 1502097124754084789646),
  ([9,2,2,1,1,1,1,1,1,1], 49102984073217211213288048, 632382889521469614384726),
  ([9,2,1,1,1,1,1,1,1,1,1], 54883949207552699213296028, 278850812336473018251580686)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_15_ok : b20_15.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_16 : List Cert := [
  ([9,1,1,1,1,1,1,1,1,1,1,1], 38341283105079809418282548, 122973178198442105967255193527),
  ([8,8,4], 15743130445240347021650860, 136554284070358326845),
  ([8,8,3,1], 525053645210223760320483, 136554284068557238304),
  ([8,8,2,2], 5243702726700706816330123, 136554284068553145824),
  ([8,8,2,1,1], 10486525645210223760320483, 136554284068553339864),
  ([8,8,1,1,1,1], 16266037015830662403546544, 136554284068639105985),
  ([8,7,5], 21784831930787975945928107, 68431966281686691125),
  ([8,7,4,1], 812689420698222409920487, 68431965487406644544),
  ([8,7,3,2], 5256062992589908812960867, 68431965485605565264),
  ([8,7,3,1,1], 5256062992589908812960867, 68431965485601666824),
  ([8,7,2,2,1], 5505099792589908812960867, 68431965485601658004),
  ([8,7,2,1,1,1], 16252971020698222409920487, 68431965485687423684)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_16_ok : b20_16.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_17 : List Cert := [
  ([8,7,1,1,1,1,1], 21784831930787975945928107, 68431965523510283045),
  ([8,6,6], 11850876522958438743064826, 68277844181448113885),
  ([8,6,5,1], 1089210298778249225920506, 68277493903947571664),
  ([8,6,4,2], 5282860658893935689760886, 68277493109667534344),
  ([8,6,4,1,1], 5282860658893935689760886, 68277493109667525524),
  ([8,6,3,3], 5269161821205098384217720, 68277493107870529904),
  ([8,6,3,2,1], 13143670795350092808866, 68277493107862538543),
  ([8,6,3,1,1,1], 15991443058893935689760886, 68277493107948313484),
  ([8,6,2,2,2], 10749247492549204550426087, 68277493107862733024),
  ([8,6,2,2,1,1], 16003894898893935689760886, 68277493107948304664),
  ([8,6,2,1,1,1,1], 21784168378778249225920506, 68277159548151599564),
  ([8,6,1,1,1,1,1,1], 32546521428387975945928107, 3406116725232812585)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_17_ok : b20_17.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_18 : List Cert := [
  ([8,5,5,2], 275356234138222276057640, 68277143626447038704),
  ([8,5,5,1,1], 277876175093811287058066, 68277143626447029884),
  ([8,5,4,3], 10749247742158447750561285, 68277142832171076224),
  ([8,5,4,2,1], 15075094539375753608885, 68277142832166983303),
  ([8,5,4,1,1,1], 10749247742158447750561285, 68277142073994668144),
  ([8,5,3,3,1], 263458086953549188337304, 68277142830369970484),
  ([8,5,3,2,2], 10486417170444371456178467, 68277142828732634504),
  ([8,5,3,2,1,1], 15729297174539375753608885, 68277142073990575223),
  ([8,5,3,1,1,1,1], 27013972144333935689760886, 68277158753871562244),
  ([8,5,2,2,2,1], 11023810814158447750561285, 68277142072275447284),
  ([8,5,2,2,1,1,1], 27014594736333935689760886, 68277158753871553424),
  ([8,5,2,1,1,1,1,1], 32808632414618222409920487, 3406115930952766004)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_18_ok : b20_18.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_19 : List Cert := [
  ([8,5,1,1,1,1,1,1,1], 43583473267107950409928087, 1433974806172938094325),
  ([8,4,4,4], 10749906370591769686746124, 68277142039692118184),
  ([8,4,4,3,1], 524948365517907222744524, 68277142037891003624),
  ([8,4,4,2,2], 275284144139828801137286, 68277142034448495443),
  ([8,4,4,2,1,1], 5244192534938214615048906, 68277142072193562404),
  ([8,4,4,1,1,1,1], 26241271578849357143057226, 68277158752074557804),
  ([8,4,3,3,2], 787778846731828801137286, 68277142034448689483),
  ([8,4,3,3,1,1], 262868185099366487058066, 68277142072185782723),
  ([8,4,3,2,2,1], 16515104858123375753608885, 68277142072271354363),
  ([8,4,3,2,1,1,1], 27263008858123350092808866, 68277158752066566443),
  ([8,4,3,1,1,1,1,1], 32821085806797908812960867, 3406115929151686724),
  ([8,4,2,2,2,2], 15744439095308345859696127, 68277142110094222544)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_19_ok : b20_19.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_20 : List Cert := [
  ([8,4,2,2,2,1,1], 27040841736397935689760886, 68277158752152341384),
  ([8,4,2,2,1,1,1,1], 32821116936397908812960867, 3406115929147788284),
  ([8,4,2,1,1,1,1,1,1], 43584126980506196813120467, 1433974806171137005784),
  ([8,4,1,1,1,1,1,1,1,1], 49365126431139924813128067, 632314767202886666795345),
  ([8,3,3,3,3], 16253586649313875203546544, 68277142034534455604),
  ([8,3,3,3,2,1], 11024498770536047750561285, 68277142072271548844),
  ([8,3,3,3,1,1,1], 27302364856750594902409286, 68277158752066760924),
  ([8,3,3,2,2,2], 16829646529126963590593307, 68277142110094213724),
  ([8,3,3,2,2,1,1], 27040841810330735689760886, 68277158752152332564),
  ([8,3,3,2,1,1,1,1], 32821117010330708812960867, 3406115929147779464),
  ([8,3,3,1,1,1,1,1,1], 12336504837335123209777728, 1433974806171132913304),
  ([8,3,2,2,2,2,1], 22061452493005449225920506, 68277158789975191484)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_20_ok : b20_20.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_21 : List Cert := [
  ([8,3,2,2,2,1,1,1], 32809356493005422409920487, 3406115929233545144),
  ([8,3,2,2,1,1,1,1,1], 43584130253005396813120467, 1433974806171133107344),
  ([8,3,2,1,1,1,1,1,1,1], 49365127987405371213280447, 632314767202886662702424),
  ([8,3,1,1,1,1,1,1,1,1,1], 54897056403466299213288047, 278850744214154435299907645),
  ([8,2,2,2,2,2,2], 11850876609537638480664927, 68137414747139823506),
  ([8,2,2,2,2,2,1,1], 32560352628940935945928107, 3406115967056404505),
  ([8,2,2,2,2,1,1,1,1], 43583507828940910409928087, 1433974806171218873465),
  ([8,2,2,2,1,1,1,1,1,1], 49365126516940884813128067, 632314767202886662896905),
  ([8,2,2,1,1,1,1,1,1,1,1], 54897056403660859213288047, 278850744214154435299898825),
  ([8,2,1,1,1,1,1,1,1,1,1,1], 60416532820377633613296027, 122973178130319787384303511225),
  ([8,1,1,1,1,1,1,1,1,1,1,1,1], 32822462105912012870914127, 54231171555402903917894896774106),
  ([7,7,6], 16842788233873921351385700, 309997976235551044)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_21_ok : b20_21.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_22 : List Cert := [
  ([7,7,5,1], 1089210385018913545920525, 309647698735008823),
  ([7,7,4,2], 5282860589680697993760904, 309646904454971503),
  ([7,7,4,1,1], 5282860589680697993760904, 309646904454962683),
  ([7,7,3,3], 10498903335784089609810044, 309646902657967063),
  ([7,7,3,2,1], 13143516160568720008883, 309646902649975702),
  ([7,7,3,1,1,1], 15991442989680697993760904, 309646902735750643),
  ([7,7,2,2,2], 5269753221131934924960906, 309646902650170183),
  ([7,7,2,2,1,1], 16003894829680697993760904, 309646902735741823),
  ([7,7,2,1,1,1,1], 21784168465018913545920525, 309646940558600743),
  ([7,7,1,1,1,1,1,1], 11850876522958447680664446, 3251994624994235344),
  ([7,6,6,1], 1115521118627973267225625, 155525598496431583),
  ([7,6,5,2], 5297307828848697865760906, 155175320995898623)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_22_ok : b20_22.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_23 : List Cert := [
  ([7,6,5,1,1], 5297307828848697865760906, 155175320995889803),
  ([7,6,4,3], 10749247754659922246561286, 155174526719936143),
  ([7,6,4,2,1], 15075103334968649608886, 155174526715843222),
  ([7,6,4,1,1,1], 10749247754659922246561286, 155174525000715283),
  ([7,6,3,3,1], 524945170473555203858503, 155174524918830403),
  ([7,6,3,2,2], 288360206359146311361304, 155174524911050722),
  ([7,6,3,2,1,1], 15729297183334968649608886, 155174524996622362),
  ([7,6,3,1,1,1,1], 21771092148848697865760906, 7724414972193703),
  ([7,6,2,2,2,1], 11023810826659922246561286, 155174524996816843),
  ([7,6,2,2,1,1,1], 21771714740848697865760906, 7724414972184883),
  ([7,6,2,1,1,1,1,1], 37789368418938912265920506, 3251644347493693123),
  ([7,6,1,1,1,1,1,1,1], 43832510071419398665928106, 1433820334589479021444)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_23_ok : b20_23.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_24 : List Cert := [
  ([7,5,5,3], 10749219967805495049809702, 154825043499440503),
  ([7,5,5,2,1], 13208879329386320961662, 154825043495347582),
  ([7,5,5,1,1,1], 5271781470219832580160865, 154825043495542063),
  ([7,5,4,4], 15755514766142467968210064, 154824251020482463),
  ([7,5,4,3,1], 525008990618194310409285, 154824249219393922),
  ([7,5,4,2,2], 275253014540367497792125, 154824249211606303),
  ([7,5,4,2,1,1], 10486480990618194310409285, 154823491042985842),
  ([7,5,4,1,1,1,1], 26751862387107922246561286, 7723620696231223),
  ([7,5,3,3,2], 276562010123346064161723, 154824245777063023),
  ([7,5,3,3,1,1], 275316830413905984833246, 154823491035198223),
  ([7,5,3,2,2,1], 11010080862618194310409285, 154823489323764982),
  ([7,5,3,2,1,1,1], 27000864858726968649608886, 7723620692138302)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_24_ok : b20_24.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_25 : List Cert := [
  ([7,5,3,1,1,1,1,1], 38050858607216696649760886, 3251643553213655803),
  ([7,5,2,2,2,2], 10486453379482193926593325, 154506609408038524),
  ([7,5,2,2,2,1,1], 26765590540707922246561286, 7723618977010363),
  ([7,5,2,2,1,1,1,1], 38050889736816696649760886, 3251643553213646983),
  ([7,5,2,1,1,1,1,1,1], 43845615620730911049920486, 1433820333795198974863),
  ([7,5,1,1,1,1,1,1,1,1], 49378200863355397449928086, 632314612730510728764424),
  ([7,4,4,4,1], 263553274297345299378064, 154823456740409863),
  ([7,4,4,3,2], 5269128815206991619217306, 154823451497007622),
  ([7,4,4,3,1,1], 5256052904560696323569665, 154823489234100862),
  ([7,4,4,2,2,1], 13829747507767049792906, 154823489319672502),
  ([7,4,4,2,1,1,1], 563642536765497728186086, 7723618895125483),
  ([7,4,4,1,1,1,1,1], 26241369712046597392024826, 3251643551416651363)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_25_ok : b20_25.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_26 : List Cert := [
  ([7,4,3,3,3], 15990851338854991558409706, 154822770771304804),
  ([7,4,3,3,2,1], 11011360363110994310409285, 154823489319866542),
  ([7,4,3,3,1,1,1], 21012153962906169728186086, 7723618887345802),
  ([7,4,3,2,2,2], 10800336081510993929792925, 154506609403945603),
  ([7,4,3,2,2,1,1], 27040155242906168649608886, 7723618972917442),
  ([7,4,3,2,1,1,1,1], 38063310442906167372808866, 3251643551408660002),
  ([7,4,3,1,1,1,1,1,1], 43846238290339895372960866, 1433820333793397895583),
  ([7,4,2,2,2,2,1], 22061418086819897865760906, 7390059176221603),
  ([7,4,2,2,2,1,1,1], 38052202086819896649760886, 3251643551494434943),
  ([7,4,2,2,1,1,1,1,1], 43846239846819895372960866, 1433820333793393997143),
  ([7,4,2,1,1,1,1,1,1,1], 49378233549025309773120466, 632314612730508927675883),
  ([7,4,1,1,1,1,1,1,1,1,1], 54897711681556996173128066, 278850744059682057564872284)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_26_ok : b20_26.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_27 : List Cert := [
  ([7,3,3,3,3,1], 15755576939152898755522485, 154822770771304804),
  ([7,3,3,3,2,2], 6318330843956228099521306, 154506609404140084),
  ([7,3,3,3,2,1,1], 26765624938526802246561286, 7723618973111923),
  ([7,3,3,3,1,1,1,1], 27356695842837529744009286, 3251643551408854483),
  ([7,3,3,2,2,2,1], 22061418090516537865760906, 7390059176212783),
  ([7,3,3,2,2,1,1,1], 38052202090516536649760886, 3251643551494426123),
  ([7,3,3,2,1,1,1,1,1], 43846239850516535372960866, 1433820333793393988323),
  ([7,3,3,1,1,1,1,1,1,1], 23098359894087709568193309, 632314612730508923583403),
  ([7,3,2,2,2,2,2], 27317472624650273545920525, 14745886687598983),
  ([7,3,2,2,2,2,1,1], 37803232624650272265920506, 3251309991697721023),
  ([7,3,2,2,2,1,1,1,1], 43845651824650271049920486, 1433820333793479754003),
  ([7,3,2,2,1,1,1,1,1,1], 49378233712650269773120466, 632314612730508923777443)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_27_ok : b20_27.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_28 : List Cert := [
  ([7,3,2,1,1,1,1,1,1,1,1], 54897711759370268493280446, 278850744059682057560779363),
  ([7,3,1,1,1,1,1,1,1,1,1,1], 60416565588173314893288046, 122973178130165315006564401024),
  ([7,2,2,2,2,2,2,1], 33085297631447046665928107, 3258665819209107664),
  ([7,2,2,2,2,2,1,1,1], 43833201631447046665928106, 1433820000233683049344),
  ([7,2,2,2,2,1,1,1,1,1], 49378202591447045449928086, 632314612730509009543564),
  ([7,2,2,2,1,1,1,1,1,1,1], 54897711685847044173128066, 278850744059682057560973844),
  ([7,2,2,1,1,1,1,1,1,1,1,1], 60416565588183042893288046, 122973178130165315006564392204),
  ([7,2,1,1,1,1,1,1,1,1,1,1,1], 65935388279418881613296026, 54231171555402749445517157654644),
  ([7,1,1,1,1,1,1,1,1,1,1,1,1,1], 27303642204472021763545706, 23915946655932612351000688786585165),
  ([6,6,6,2], 278040002572418761609702, 1053220757321382),
  ([6,6,6,1,1], 5243702739763842762240502, 1053220757312562),
  ([6,6,5,3], 10749937271419397446561703, 702943260863262)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_28_ok : b20_28.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_29 : List Cert := [
  ([6,6,5,2,1], 14549086658589772809302, 702943256770341),
  ([6,6,5,1,1,1], 10749937271419397446561703, 702943256964822),
  ([6,6,4,4], 16266105655746589769609702, 702150781905222),
  ([6,6,4,3,1], 525008991047709766409304, 702148980816681),
  ([6,6,4,2,2], 275284144353412096824482, 702148973029062),
  ([6,6,4,2,1,1], 10486480991047709766409304, 702147261595821),
  ([6,6,4,1,1,1,1], 15755545822013519747217665, 7374137475735582),
  ([6,6,3,3,2], 5256052904161388998410064, 702147171931701),
  ([6,6,3,3,1,1], 275316830219396099680885, 702147257503341),
  ([6,6,3,2,2,1], 11010080863047709766409304, 702147257697381),
  ([6,6,3,2,1,1,1], 5269192802326557833760885, 7374137471642661),
  ([6,6,3,1,1,1,1,1], 27276150387323397507233247, 3251294069993160162)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_29_ok : b20_29.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_30 : List Cert := [
  ([6,6,2,2,2,2], 290357502373382665616485, 33439189961022),
  ([6,6,2,2,2,1,1], 290984845324343366880486, 7374137471837142),
  ([6,6,2,2,1,1,1,1], 21771095265720351107856067, 3251294069993151342),
  ([6,6,2,1,1,1,1,1,1], 42231567171810821504192867, 1433819984311978479222),
  ([6,6,1,1,1,1,1,1,1,1], 5824845030196302537792049, 632314612381027508268783),
  ([6,5,5,4], 10787232403907074761800804, 352667561409582),
  ([6,5,5,3,1], 27001082266653712192803, 352665760321041),
  ([6,5,5,2,2], 275290534318110918409304, 352665756228561),
  ([6,5,5,2,1,1], 10486549713510991616352465, 19068136858581),
  ([6,5,5,1,1,1,1], 5271126111039027587233245, 7373344996777542),
  ([6,5,4,4,1], 26971586776578825632502, 351873281363001),
  ([6,5,4,3,2], 5256054383216695299217285, 351871480283721)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_30_ok : b20_30.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_31 : List Cert := [
  ([6,5,4,3,1,1], 5256054383216695299217285, 17515684311621),
  ([6,5,4,2,2,1], 5505091183216695299217285, 16757507903541),
  ([6,5,4,2,1,1,1], 31981604049530909702409285, 7373343195689001),
  ([6,5,4,1,1,1,1,1], 38299897119355396102561285, 3251293275717197682),
  ([6,5,3,3,3], 539394130339896518410064, 350391231106062),
  ([6,5,3,3,2,1], 5505682645616695299217285, 16755788682681),
  ([6,5,3,3,1,1,1], 538055480125519680329666, 7373343187901382),
  ([6,5,3,2,2,2], 21522024043130909766409304, 33437388872481),
  ([6,5,3,2,2,1,1], 32007784043130909702409285, 7372585019280921),
  ([6,5,3,2,1,1,1,1], 38312347242936348425608885, 3251293275713104761),
  ([6,5,3,1,1,1,1,1,1], 43858690130360834825760885, 1433819983517698441902),
  ([6,5,2,2,2,2,1], 27552679527035396102561286, 7389264900259122)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_31_ok : b20_31.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_32 : List Cert := [
  ([6,5,2,2,2,1,1,1], 38300583527035396102561285, 3251292517540789602),
  ([6,5,2,2,1,1,1,1,1], 43858691686840834825760885, 1433819983517698433082),
  ([6,5,2,1,1,1,1,1,1,1], 49378856141036545545920485, 632314612380233228222202),
  ([6,5,1,1,1,1,1,1,1,1,1], 54897742811167769865928085, 278850744059331781865418603),
  ([6,4,4,4,2], 302186504428035968177285, 350353490114382),
  ([6,4,4,4,1,1], 288397726136908931224885, 17512327737582),
  ([6,4,4,3,3], 10749871722936837248177665, 350391227207622),
  ([6,4,4,3,2,1], 5505682719160375299217285, 16755784784241),
  ([6,4,4,3,1,1,1], 5269133726167603395217285, 7373339753358102),
  ([6,4,4,2,2,2], 26230130360954908355217285, 33437381084862),
  ([6,4,4,2,2,1,1], 277223838157315968177286, 7372585011493302),
  ([6,4,4,2,1,1,1,1], 16017006600438275008656466, 3251293273916091942)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_32_ok : b20_32.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_33 : List Cert := [
  ([6,4,4,1,1,1,1,1,1], 32507211124787714761632828, 1433819983515901437462),
  ([6,4,3,3,3,1], 10749937255229519616177665, 16793611532781),
  ([6,4,3,3,2,2], 21522088018155549766409304, 33435669651621),
  ([6,4,3,3,2,1,1], 32007848018155549702409285, 7372583300060061),
  ([6,4,3,3,1,1,1,1], 290981732403228611217286, 3251293272278755962),
  ([6,4,3,2,2,2,1], 27566407762145308425608886, 7389264896166201),
  ([6,4,3,2,2,1,1,1], 38314311762145308425608885, 3251292517536696681),
  ([6,4,3,2,1,1,1,1,1], 43859312722145308364808865, 1433819983515893446101),
  ([6,4,3,1,1,1,1,1,1,1], 49378887274516994764960865, 632314612380231427142922),
  ([6,4,2,2,2,2,2], 22625093304340994889760904, 14745092407561662),
  ([6,4,2,2,2,2,1,1], 38078482104340994825760886, 3251309197417683702),
  ([6,4,2,2,2,1,1,1,1], 43858757304340994825760885, 1433819982759522033822)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_33_ok : b20_33.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_34 : List Cert := [
  ([6,4,2,2,1,1,1,1,1,1], 49378887352340994764960865, 632314612380231423244482),
  ([6,4,2,1,1,1,1,1,1,1,1], 54897744445451265485120465, 278850744059331780064330062),
  ([6,4,1,1,1,1,1,1,1,1,1,1], 60416567222477849805128065, 122973178130164964729067942903),
  ([6,3,3,3,3,2], 16293596446926853446561703, 33473492510982),
  ([6,3,3,3,3,1,1], 17314742440592436483521665, 7372621122919422),
  ([6,3,3,3,2,2,1], 27552681246926340102561286, 7389263181038262),
  ([6,3,3,3,2,1,1,1], 38300585246926340102561285, 3251292515821568742),
  ([6,3,3,3,1,1,1,1,1], 32773374042522140355521287, 1433819983514264084283),
  ([6,3,3,2,2,2,2], 22625093304525826889760904, 14745092407552842),
  ([6,3,3,2,2,2,1,1], 38078482104525826825760886, 3251309197417674882),
  ([6,3,3,2,2,1,1,1,1], 43858757304525826825760885, 1433819982759522025002),
  ([6,3,3,2,1,1,1,1,1,1], 49378887352525826764960865, 632314612380231423235662)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_34_ok : b20_34.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_35 : List Cert := [
  ([6,3,3,1,1,1,1,1,1,1,1], 33567837814795802240184887, 278850744059331780060237582),
  ([6,3,2,2,2,2,2,1], 33099060191232513545920487, 3258665024929061082),
  ([6,3,2,2,2,2,1,1,1], 43846964191232513545920486, 1433819999439403002762),
  ([6,3,2,2,2,1,1,1,1,1], 49378857951232513545920485, 632314612379475051814122),
  ([6,3,2,2,1,1,1,1,1,1,1], 54897744453632513485120465, 278850744059331780060431622),
  ([6,3,2,1,1,1,1,1,1,1,1,1], 60416567226368513421280445, 122973178130164964729063849982),
  ([6,3,1,1,1,1,1,1,1,1,1,1,1], 65935388361328665741288045, 54231171555402749095239657121683),
  ([6,2,2,2,2,2,2,2], 17591864530127519040177344, 6502584957450569763),
  ([6,2,2,2,2,2,2,1,1], 43597993009572352265928087, 1433827355266914389403),
  ([6,2,2,2,2,2,1,1,1,1], 49378268209572352265928086, 632314612396154932792323),
  ([6,2,2,2,2,1,1,1,1,1,1], 54897742897572352265928085, 278850744059331023689010523),
  ([6,2,2,2,1,1,1,1,1,1,1,1], 60416567222692352205128065, 122973178130164964729064044463)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_35_ok : b20_35.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_36 : List Cert := [
  ([6,2,2,1,1,1,1,1,1,1,1,1,1], 65935388361329152141288045, 54231171555402749095239657112863),
  ([6,2,1,1,1,1,1,1,1,1,1,1,1,1], 71454209418066944077296025, 23915946655932612350650411286042943),
  ([6,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 21784845814072022144177285, 10546932475266282046636481099644402704),
  ([5,5,5,5], 20986041467106385923377280, 3184340913941),
  ([5,5,5,4,1], 537496863375876102425641, 2390060832521),
  ([5,5,5,3,2], 262869815746588425777660, 2388244379981),
  ([5,5,5,3,1,1], 5243605815757368329608864, 19068125358182),
  ([5,5,5,2,2,1], 10499524444611585545608865, 16760930937161),
  ([5,5,5,2,1,1,1], 15990849790209025485288046, 7372550716704941),
  ([5,5,5,1,1,1,1,1], 26740690207375951382880446, 3251292483238239641),
  ([5,5,4,4,2], 5283514040955395980816483, 75989563340),
  ([5,5,4,4,1,1], 5244228497429043404824445, 16718047682180)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_36_ok : b20_36.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_37 : List Cert := [
  ([5,5,4,3,3], 15741783249346588425777660, 113726656580),
  ([5,5,4,3,2,1], 5505682719160834764817285, 16755784775420),
  ([5,5,4,3,1,1,1], 21233700134942772688161246, 7372545473302700),
  ([5,5,4,2,2,2], 10749247492966428364976103, 33435579987500),
  ([5,5,4,2,2,1,1], 5780280197580852755360864, 7372583210395940),
  ([5,5,4,2,1,1,1,1], 10839661035960834768017226, 3251292481437125081),
  ([5,5,4,1,1,1,1,1,1], 16069499379795457430744025, 1433819982723422479421),
  ([5,5,3,3,3,1], 26902790369794764809285, 16793607440300),
  ([5,5,3,3,2,2], 10761044296315396112008903, 33435665559140),
  ([5,5,3,3,2,1,1], 6042424283176989587360885, 7372583295967580),
  ([5,5,3,3,1,1,1,1], 10800365814026269590560865, 3251292477994616900),
  ([5,5,3,2,2,2,1], 6291556106700828371520504, 7389263099153381)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_37_ok : b20_37.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_38 : List Cert := [
  ([5,5,3,2,2,1,1,1], 32256888013056028438720464, 3251292515739683861),
  ([5,5,3,2,1,1,1,1,1], 1918927093985794764824445, 1433819982723418369301),
  ([5,5,3,1,1,1,1,1,1,1], 18166646784287311372816467, 632314612379438948184881),
  ([5,5,2,2,2,2,2], 5820322632909825484976106, 14745090610557221),
  ([5,5,2,2,2,2,1,1], 21522841620716569814416486, 3251309195620679261),
  ([5,5,2,2,2,1,1,1,1], 21313650872392705497776083, 1433819982757725029381),
  ([5,5,2,2,1,1,1,1,1,1], 17855578218506292684961247, 632314612379438948176061),
  ([5,5,2,1,1,1,1,1,1,1,1], 17582139801621505500817225, 278850744059330987585372021),
  ([5,5,1,1,1,1,1,1,1,1,1,1], 42537096071209015126744411, 122973178130164963936588984862),
  ([5,4,4,4,3], 10749247737888772102425641, 113812422260),
  ([5,4,4,4,2,1], 539363332711426825616464, 16755870541100),
  ([5,4,4,4,1,1,1], 1639809106341401798424444, 7372545559068380)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_38_ok : b20_38.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_39 : List Cert := [
  ([5,4,4,3,3,1], 16253585162897950848016464, 16793607634340),
  ([5,4,4,3,2,2], 21522088026123777488009304, 33435665753180),
  ([5,4,4,3,2,1,1], 32007848026123777484809285, 7372583296161620),
  ([5,4,4,3,1,1,1,1], 21234976768638516489608866, 3251292477994810940),
  ([5,4,4,2,2,2,1], 27006239171097744016503, 7389263091373700),
  ([5,4,4,2,2,1,1,1], 6108022374854169744016464, 3251292515731904180),
  ([5,4,4,2,1,1,1,1,1], 31771918582182425750416468, 1433819982719894373140),
  ([5,4,4,1,1,1,1,1,1,1], 10750175485964828173120467, 632314612379437151180441),
  ([5,4,3,3,3,2], 11563178397707777488009302, 33473488418060),
  ([5,4,3,3,3,1,1], 16005863858187266832009244, 7372621118826500),
  ([5,4,3,3,2,2,1], 27566412599307265420808886, 7389263176945340),
  ([5,4,3,3,2,1,1,1], 38314316599307265420808885, 3251292515817475820)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_39_ok : b20_39.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_40 : List Cert := [
  ([5,4,3,3,1,1,1,1,1], 31772018286614019926408868, 1433819982719979944780),
  ([5,4,3,2,2,2,2], 17383587844107265420808883, 14745090602565860),
  ([5,4,3,2,2,2,1,1], 38079168516107265417608866, 3251309195612687900),
  ([5,4,3,2,2,1,1,1,1], 43859443716107265417608865, 1433819982757717038020),
  ([5,4,3,2,1,1,1,1,1,1], 49378918404107265417608864, 632314612379435423968220),
  ([5,4,3,1,1,1,1,1,1,1,1], 54897746002125849737760864, 278850744059330985784292741),
  ([5,4,2,2,2,2,2,1], 33099094511617049737760867, 3258665023127981801),
  ([5,4,2,2,2,2,1,1,1], 43846998511617049737760866, 1433819999437601923481),
  ([5,4,2,2,2,1,1,1,1,1], 49378892271617049737760865, 632314612379473250734841),
  ([5,4,2,2,1,1,1,1,1,1,1], 54897746006017049737760864, 278850744059330984065071881),
  ([5,4,2,1,1,1,1,1,1,1,1,1], 60416567304192563273920464, 122973178130164963934787896321),
  ([5,4,1,1,1,1,1,1,1,1,1,1,1], 65935388365219892489928064, 54231171555402749094445381159202)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_40_ok : b20_40.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_41 : List Cert := [
  ([5,3,3,3,3,3], 6357031567586822537609702, 50153369405081),
  ([5,3,3,3,3,2,1], 22062139232266291344160906, 7389300999813521),
  ([5,3,3,3,3,1,1,1], 15755582111989888086408866, 3251292553640344001),
  ([5,3,3,3,2,2,2], 22625093472266291344160904, 14745090688340801),
  ([5,3,3,3,2,2,1,1], 38078482272266291340960886, 3251309195698462841),
  ([5,3,3,3,2,1,1,1,1], 43858757472266291340960885, 1433819982757802812961),
  ([5,3,3,3,1,1,1,1,1,1], 26478818112727093836961247, 632314612379435509743161),
  ([5,3,3,2,2,2,2,1], 33099094511626291337760867, 3258665023124083361),
  ([5,3,3,2,2,2,1,1,1], 43846998511626291337760866, 1433819999437598025041),
  ([5,3,3,2,2,1,1,1,1,1], 49378892271626291337760865, 632314612379473246836401),
  ([5,3,3,2,1,1,1,1,1,1,1], 54897746006026291337760864, 278850744059330984061173441),
  ([5,3,3,1,1,1,1,1,1,1,1,1], 16401898541056769296160869, 122973178130164963934780108702)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_41_ok : b20_41.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_42 : List Cert := [
  ([5,3,2,2,2,2,2,2], 17659535778201625677120483, 6502584955649481221),
  ([5,3,2,2,2,2,2,1,1], 43597994729881625673920467, 1433827355265113300861),
  ([5,3,2,2,2,2,1,1,1,1], 49378269929881625673920466, 632314612396153131703781),
  ([5,3,2,2,2,1,1,1,1,1,1], 54897744617881625673920465, 278850744059331021887921981),
  ([5,3,2,2,1,1,1,1,1,1,1,1], 60416567304601625673920464, 122973178130164963933068675461),
  ([5,3,2,1,1,1,1,1,1,1,1,1,1], 65935388365414425670880444, 54231171555402749094445377066281),
  ([5,3,1,1,1,1,1,1,1,1,1,1,1,1], 71454209418271233286888044, 23915946655932612350649617006005622),
  ([5,2,2,2,2,2,2,2,1], 38617915736494617609928068, 1437071275197634809542),
  ([5,2,2,2,2,2,2,1,1,1], 49365819736494617609928067, 632314619751980643090422),
  ([5,2,2,2,2,2,1,1,1,1,1], 54897713496494617609928066, 278850744059347701768900182),
  ([5,2,2,2,2,1,1,1,1,1,1,1], 60416567230894617609928065, 122973178130164963970891534822),
  ([5,2,2,2,1,1,1,1,1,1,1,1,1], 65935388365230617609928064, 54231171555402749094443661938342)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_42_ok : b20_42.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_43 : List Cert := [
  ([5,2,2,1,1,1,1,1,1,1,1,1,1,1], 71454209418271257606888044, 23915946655932612350649617005996802),
  ([5,2,1,1,1,1,1,1,1,1,1,1,1,1,1], 76973030470913587203696024, 10546932475266282046636480305364356122),
  ([5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 16266550774072022160008864, 4651197221592430382566687813871401010723),
  ([4,4,4,4,4], 5809112855347767296177280, 151635281620),
  ([4,4,4,4,3,1], 10776156574311040138249280, 16793693400460),
  ([4,4,4,4,2,2], 1063716782111771018424102, 33435751519300),
  ([4,4,4,4,2,1,1], 16791671628401666572960865, 7372583381927740),
  ([4,4,4,4,1,1,1,1], 26557189570591848964344402, 3251292478080577060),
  ([4,4,4,3,3,2], 16293596447139943693601703, 33473488612540),
  ([4,4,4,3,3,1,1], 16792951382241410569761222, 7372621119020980),
  ([4,4,4,3,2,2,1], 27552681247139918090241286, 7389263177139820),
  ([4,4,4,3,2,1,1,1], 38300585247139918090241285, 3251292515817670300)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_43_ok : b20_43.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_44 : List Cert := [
  ([4,4,4,3,1,1,1,1,1], 31772016730531916938729248, 1433819982719980139260),
  ([4,4,4,2,2,2,2], 10829955088794190218560502, 14745090602760340),
  ([4,4,4,2,2,2,1,1], 22335389790414387344976407, 3251309195612882380),
  ([4,4,4,2,2,1,1,1,1], 41973948514509900940976406, 1433819982757717232500),
  ([4,4,4,2,1,1,1,1,1,1], 16371156611298946563840446, 632314612379435424162700),
  ([4,4,4,1,1,1,1,1,1,1,1], 21091495780577408071376030, 278850744059330983975592980),
  ([4,4,3,3,3,3], 330303340566120006880502, 50153369396260),
  ([4,4,3,3,3,2,1], 22062139232266292487200906, 7389300999804700),
  ([4,4,3,3,3,1,1,1], 880879218903169485120824, 3251292553640335180),
  ([4,4,3,3,2,2,2], 22625093472266292487200904, 14745090688331980),
  ([4,4,3,3,2,2,1,1], 38078482272266292487040886, 3251309195698454020),
  ([4,4,3,3,2,1,1,1,1], 43858757472266292487040885, 1433819982757802804140)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_44_ok : b20_44.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_45 : List Cert := [
  ([4,4,3,3,1,1,1,1,1,1], 16371156833290420487040866, 632314612379435509734340),
  ([4,4,3,2,2,2,2,1], 33099094511626292486880867, 3258665023124074540),
  ([4,4,3,2,2,2,1,1,1], 43846998511626292486880866, 1433819999437598016220),
  ([4,4,3,2,2,1,1,1,1,1], 49378892271626292486880865, 632314612379473246827580),
  ([4,4,3,2,1,1,1,1,1,1,1], 54897746006026292486880864, 278850744059330984061164620),
  ([4,4,3,1,1,1,1,1,1,1,1,1], 48368910997709465671528803, 122973178130164963932979011340),
  ([4,4,2,2,2,2,2,2], 28050099671862937683848043, 6502584955645388740),
  ([4,4,2,2,2,2,2,1,1], 43584099450891444499520465, 1433827355265109208380),
  ([4,4,2,2,2,2,1,1,1,1], 43582133379114497297440447, 632314612396153127611300),
  ([4,4,2,2,2,1,1,1,1,1,1], 23686062186579969291040443, 278850744059331021883829500),
  ([4,4,2,2,1,1,1,1,1,1,1,1], 38315771498721486091040450, 122973178130164963933064582980),
  ([4,4,2,1,1,1,1,1,1,1,1,1,1], 39649362921072719364160449, 54231171555402749094443580053461)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_45_ok : b20_45.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_46 : List Cert := [
  ([4,4,1,1,1,1,1,1,1,1,1,1,1,1], 50751292092858905671528804, 23915946655932612350649615209001181),
  ([4,3,3,3,3,3,1], 10541572444222003337761623, 7405980880782460),
  ([4,3,3,3,3,2,2], 27317507043738625284160525, 14745128511190900),
  ([4,3,3,3,3,2,1,1], 37803267043738625284000506, 3251309233521312940),
  ([4,3,3,3,3,1,1,1,1], 26584060895264307213761627, 1433819982795625663060),
  ([4,3,3,3,2,2,2,1], 33099060195738625283840487, 3258665023209840220),
  ([4,3,3,3,2,2,1,1,1], 43846964195738625283840486, 1433819999437683781900),
  ([4,3,3,3,2,1,1,1,1,1], 49378857955738625283840485, 632314612379473332593260),
  ([4,3,3,3,1,1,1,1,1,1,1], 42546107769457164804001249, 278850744059330984146930300),
  ([4,3,3,2,2,2,2,2], 17659535778202625283840483, 6502584955645582780),
  ([4,3,3,2,2,2,2,1,1], 43597994729882625283680467, 1433827355265109402420),
  ([4,3,3,2,2,2,1,1,1,1], 49378269929882625283680466, 632314612396153127805340)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_46_ok : b20_46.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_47 : List Cert := [
  ([4,3,3,2,2,1,1,1,1,1,1], 54897744617882625283680465, 278850744059331021884023540),
  ([4,3,3,2,1,1,1,1,1,1,1,1], 60416567304602625283680464, 122973178130164963933064777020),
  ([4,3,3,1,1,1,1,1,1,1,1,1,1], 7922722674073639809280452, 54231171555402749094443572273780),
  ([4,3,2,2,2,2,2,2,1], 38617915736709121283520448, 1437071275197630716620),
  ([4,3,2,2,2,2,2,1,1,1], 49365819736709121283520447, 632314619751980638997500),
  ([4,3,2,2,2,2,1,1,1,1,1], 54897713496709121283520446, 278850744059347701764807260),
  ([4,3,2,2,2,1,1,1,1,1,1,1], 60416567231109121283520445, 122973178130164963970887441900),
  ([4,3,2,2,1,1,1,1,1,1,1,1,1], 65935388365445121283520444, 54231171555402749094443657845420),
  ([4,3,2,1,1,1,1,1,1,1,1,1,1,1], 71454209418280961283520443, 23915946655932612350649615201009820),
  ([4,3,1,1,1,1,1,1,1,1,1,1,1,1,1], 76973030470914073664328043, 10546932475266282046636480303563276841),
  ([4,2,2,2,2,2,2,2,2], 7340917257279620102880562, 2867639965439616053761),
  ([4,2,2,2,2,2,2,2,1,1], 49116815786835482880328048, 632317863671913160515001)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_47_ok : b20_47.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_48 : List Cert := [
  ([4,2,2,2,2,2,2,1,1,1,1], 54897090986835482880328047, 278850744066703529276202721),
  ([4,2,2,2,2,2,1,1,1,1,1,1], 60416565674835482880328046, 122973178130164980650768428921),
  ([4,2,2,2,2,1,1,1,1,1,1,1,1], 65935388361555482880328045, 54231171555402749094481480713601),
  ([4,2,2,2,1,1,1,1,1,1,1,1,1,1], 71454209418272282880328044, 23915946655932612350649615286784761),
  ([4,2,2,1,1,1,1,1,1,1,1,1,1,1,1], 76973030470914074880328043, 10546932475266282046636480303559378401),
  ([4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 82491851523545704960176023, 4651197221592430382566687813869599922181),
  ([4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 10758905334072022160640443, 2051177974722261798711909325916491764601222),
  ([3,3,3,3,3,3,2], 22325628379362817424009700, 14761808392169100),
  ([3,3,3,3,3,3,1,1], 11864216396197484800648444, 3251325913402291140),
  ([3,3,3,3,3,2,2,1], 33085299352187444483240107, 3258665061032699580),
  ([3,3,3,3,3,2,1,1,1], 43833203352187444483240106, 1433819999475506641260),
  ([3,3,3,3,3,1,1,1,1,1], 47767881589351017414584085, 632314612379511155452620)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_48_ok : b20_48.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_49 : List Cert := [
  ([3,3,3,3,2,2,2,2], 11365461631224321545608860, 6502584955731348900),
  ([3,3,3,3,2,2,2,1,1], 43597993009787444483232087, 1433827355265195168540),
  ([3,3,3,3,2,2,1,1,1,1], 49378268209787444483232086, 632314612396153213571460),
  ([3,3,3,3,2,1,1,1,1,1,1], 54897742897787444483232085, 278850744059331021969789660),
  ([3,3,3,3,1,1,1,1,1,1,1,1], 39391376273613879040193251, 122973178130164963933150543140),
  ([3,3,3,2,2,2,2,2,1], 38617915736494644483224068, 1437071275197630911100),
  ([3,3,3,2,2,2,2,1,1,1], 49365819736494644483224067, 632314619751980639191980),
  ([3,3,3,2,2,2,1,1,1,1,1], 54897713496494644483224066, 278850744059347701765001740),
  ([3,3,3,2,2,1,1,1,1,1,1,1], 60416567230894644483224065, 122973178130164963970887636380),
  ([3,3,3,2,1,1,1,1,1,1,1,1,1], 65935388365230644483224064, 54231171555402749094443658039900),
  ([3,3,3,1,1,1,1,1,1,1,1,1,1,1], 50751292092858931264216444, 23915946655932612350649615201204300),
  ([3,3,2,2,2,2,2,2,2], 367244604479620099544022, 2867639965439616044940)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_49_ok : b20_49.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_50 : List Cert := [
  ([3,3,2,2,2,2,2,2,1,1], 49116815786835482883216048, 632317863671913160506180),
  ([3,3,2,2,2,2,2,1,1,1,1], 54897090986835482883216047, 278850744066703529276193900),
  ([3,3,2,2,2,2,1,1,1,1,1,1], 60416565674835482883216046, 122973178130164980650768420100),
  ([3,3,2,2,2,1,1,1,1,1,1,1,1], 65935388361555482883216045, 54231171555402749094481480704780),
  ([3,3,2,2,1,1,1,1,1,1,1,1,1,1], 71454209418272282883216044, 23915946655932612350649615286775940),
  ([3,3,2,1,1,1,1,1,1,1,1,1,1,1,1], 76973030470914074883216043, 10546932475266282046636480303559369580),
  ([3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 10625508267025617027256032, 4651197221592430382566687813869595829700),
  ([3,2,2,2,2,2,2,2,2,1], 44136736789341775488008029, 633748432362155145834060),
  ([3,2,2,2,2,2,2,2,1,1,1], 54884640789341775488008028, 278850747310623461797702140),
  ([3,2,2,2,2,2,2,1,1,1,1,1], 60416534549341775488008027, 122973178130172336478279806300),
  ([3,2,2,2,2,2,1,1,1,1,1,1,1], 65935388283741775488008026, 54231171555402749111161361682540),
  ([3,2,2,2,2,1,1,1,1,1,1,1,1,1], 71454209418077775488008025, 23915946655932612350649653109634860)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_50_ok : b20_50.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_51 : List Cert := [
  ([3,2,2,2,1,1,1,1,1,1,1,1,1,1,1], 76973030470913615488008024, 10546932475266282046636480303645135260),
  ([3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], 82491851523545705088008023, 4651197221592430382566687813869596023740),
  ([3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 88010672576177285312008022, 2051177974722261798711909325916491760508300),
  ([3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 5476703734072022160664022, 904569486852517453231952012729172866383974201),
  ([2,2,2,2,2,2,2,2,2,2], 44399537791848041155520580, 1264629224758870675623620),
  ([2,2,2,2,2,2,2,2,2,1,1], 44662337151848041155520560, 278852177879313703783030460),
  ([2,2,2,2,2,2,2,2,1,1,1,1], 39720924390248041155520540, 122973178133416256410801314980),
  ([2,2,2,2,2,2,2,1,1,1,1,1,1], 34754049258344041155520520, 54231171555402756466988873069180),
  ([2,2,2,2,2,2,1,1,1,1,1,1,1,1], 29787110470514281155520500, 23915946655932612350666332990613060),
  ([2,2,2,2,2,1,1,1,1,1,1,1,1,1,1], 24820171523544706755520480, 10546932475266282046636480341467994620),
  ([2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1], 19853232576177282819520460, 4651197221592430382566687813869681789860),
  ([2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 14886293628808864259680440, 2051177974722261798711909325916491760702780)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_51_ok : b20_51.all (fun z => decide (good z)) = true := by
  decide +kernel

private def b20_52 : List Cert := [
  ([2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 9919354681440443213280820, 904569486852517453231952012729172866383965380),
  ([2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 4952415734072022160664801, 398915143701960196875290837613565234075328537660),
  ([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], 104567135734072022160664820, 175921578372564446822003259387582268227219885107620)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20_52_ok : b20_52.all (fun z => decide (good z)) = true := by
  decide +kernel

private def d20 : List Cert := b20_0 ++ b20_1 ++ b20_2 ++ b20_3 ++ b20_4 ++ b20_5 ++ b20_6 ++ b20_7 ++ b20_8 ++ b20_9 ++ b20_10 ++ b20_11 ++ b20_12 ++ b20_13 ++ b20_14 ++ b20_15 ++ b20_16 ++ b20_17 ++ b20_18 ++ b20_19 ++ b20_20 ++ b20_21 ++ b20_22 ++ b20_23 ++ b20_24 ++ b20_25 ++ b20_26 ++ b20_27 ++ b20_28 ++ b20_29 ++ b20_30 ++ b20_31 ++ b20_32 ++ b20_33 ++ b20_34 ++ b20_35 ++ b20_36 ++ b20_37 ++ b20_38 ++ b20_39 ++ b20_40 ++ b20_41 ++ b20_42 ++ b20_43 ++ b20_44 ++ b20_45 ++ b20_46 ++ b20_47 ++ b20_48 ++ b20_49 ++ b20_50 ++ b20_51 ++ b20_52

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d20_shape : d20.map (fun z => z.1) = parts 20 20 20 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem d20_ok : d20.all (fun z => decide (good z)) = true := by
  unfold d20
  exact appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (appendGood _ _ (b20_0_ok) b20_1_ok) b20_2_ok) b20_3_ok) b20_4_ok) b20_5_ok) b20_6_ok) b20_7_ok) b20_8_ok) b20_9_ok) b20_10_ok) b20_11_ok) b20_12_ok) b20_13_ok) b20_14_ok) b20_15_ok) b20_16_ok) b20_17_ok) b20_18_ok) b20_19_ok) b20_20_ok) b20_21_ok) b20_22_ok) b20_23_ok) b20_24_ok) b20_25_ok) b20_26_ok) b20_27_ok) b20_28_ok) b20_29_ok) b20_30_ok) b20_31_ok) b20_32_ok) b20_33_ok) b20_34_ok) b20_35_ok) b20_36_ok) b20_37_ok) b20_38_ok) b20_39_ok) b20_40_ok) b20_41_ok) b20_42_ok) b20_43_ok) b20_44_ok) b20_45_ok) b20_46_ok) b20_47_ok) b20_48_ok) b20_49_ok) b20_50_ok) b20_51_ok) b20_52_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_cert (n : ℕ) (hn : n ≤ 20) :
    ∀ l ∈ parts 20 n n, ∃ c q : ℕ, good (l,c,q) := by
  interval_cases n
  · exact covered d0_shape d0_ok
  · exact covered d1_shape d1_ok
  · exact covered d2_shape d2_ok
  · exact covered d3_shape d3_ok
  · exact covered d4_shape d4_ok
  · exact covered d5_shape d5_ok
  · exact covered d6_shape d6_ok
  · exact covered d7_shape d7_ok
  · exact covered d8_shape d8_ok
  · exact covered d9_shape d9_ok
  · exact covered d10_shape d10_ok
  · exact covered d11_shape d11_ok
  · exact covered d12_shape d12_ok
  · exact covered d13_shape d13_ok
  · exact covered d14_shape d14_ok
  · exact covered d15_shape d15_ok
  · exact covered d16_shape d16_ok
  · exact covered d17_shape d17_ok
  · exact covered d18_shape d18_ok
  · exact covered d19_shape d19_ok
  · exact covered d20_shape d20_ok

private theorem color_lt (p : List ℕ) (code : ℕ) (x : ℕ × ℕ) :
    color p code x < 20 := by
  exact Nat.mod_lt _ (by decide)

private theorem prof_zero (p : List ℕ) (code i : ℕ) (hi : 20 ≤ i) :
    prof p code i = 0 := by
  unfold prof
  apply Finset.card_filter_eq_zero_iff.mpr
  intro x hx he
  have := color_lt p code x
  omega

private theorem pref_eq (p : List ℕ) (code k : ℕ) :
    prefCount p code k = ∑ i ∈ Finset.range k, prof p code i := by
  unfold prefCount prof
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp only [Finset.mem_range]

private theorem filter_count_le_one {D : YoungDiagram} (c g : D.cells → ℕ) (t i : ℕ)
    (hinj : ∀ a b : D.cells, g a = g b → c a = c b → a = b) :
    ∑ a ∈ Finset.univ.filter (fun a : D.cells => g a = t), (if c a = i then 1 else 0) ≤ 1 := by
  rw [← Finset.card_filter]
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hinj a b (ha.1.trans hb.1.symm) (ha.2.trans hb.2.symm)

private theorem actual_cells (D : YoungDiagram) :
    cells D.rowLens = D.cells := by
  exact congrArg YoungDiagram.cells
    (YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := D))

private theorem actual_cut (D : YoungDiagram) (r s : ℕ) :
    ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard =
      tailCard D.rowLens r s := by
  classical
  calc
    _ = ∑ a : D.cells, (if r ≤ a.val.1 ∧ s ≤ a.val.2 then 1 else 0) := by
      simp [Set.ncard_eq_toFinset_card', Finset.sum_boole]
    _ = _ := by
      rw [Finset.sum_coe_sort D.cells (fun x => if r ≤ x.1 ∧ s ≤ x.2 then 1 else 0),
        ← actual_cells D]
      simp [tailCard, Finset.sum_boole]

private theorem good_solution (D : YoungDiagram) (C Q : ℕ)
    (hg : good (D.rowLens,C,Q)) :
    ∃ N d : ℕ, ∃ profile : ℕ → ℕ,
      0 < d ∧ Antitone profile ∧ (∀ i, N ≤ i → profile i = 0) ∧
      (∃ w : D.cells → Fin N → ℕ,
          (∀ a, ∑ i, w a i = d) ∧
          (∀ r i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i ≤ d) ∧
          (∀ s i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i ≤ d) ∧
          (∀ i, ∑ a, w a i = d * profile i.val)) ∧
      ∀ k : ℕ, ∃ r s : ℕ, k * (r+s) +
        ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard ≤
          ∑ i ∈ Finset.range k, profile i := by
  let p := D.rowLens
  have hS : cells p = D.cells := actual_cells D
  have hcell (a : D.cells) : a.val ∈ cells p := by
    rw [hS]
    exact a.property
  rcases hg with ⟨hproper, hanti, hcuts⟩
  have hrow : ∀ a b : D.cells, a.val.1 = b.val.1 →
      color p C a.val = color p C b.val → a = b := by
    intro a b hr hc
    exact Subtype.ext (hproper a.val (hcell a) b.val (hcell b) (Or.inl hr) hc)
  have hcol : ∀ a b : D.cells, a.val.2 = b.val.2 →
      color p C a.val = color p C b.val → a = b := by
    intro a b hr hc
    exact Subtype.ext (hproper a.val (hcell a) b.val (hcell b) (Or.inr hr) hc)
  refine ⟨20, 1, prof p C, Nat.one_pos, ?_, prof_zero p C,
    ⟨fun a i => if color p C a.val = i.val then 1 else 0, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply antitone_nat_of_succ_le
    intro i
    by_cases hi : i < 20
    · exact hanti ⟨i, hi⟩
    · have h0 := prof_zero p C (i+1) (by omega)
      rw [h0]
      exact Nat.zero_le _
  · intro a
    rw [Fin.sum_univ_eq_sum_range (fun i => if color p C a.val = i then 1 else 0) 20]
    simp [color_lt p C a.val]
  · intro r i
    exact filter_count_le_one (fun a => color p C a.val) (fun a => a.val.1) r i.val hrow
  · intro s i
    exact filter_count_le_one (fun a => color p C a.val) (fun a => a.val.2) s i.val hcol
  · intro i
    rw [Finset.sum_coe_sort D.cells (fun x => if color p C x = i.val then 1 else 0), ← hS]
    simp [prof, Finset.sum_boole]
  · intro k
    by_cases hk : k ≤ 20
    · refine ⟨cutR Q k, cutS Q k, ?_⟩
      rw [actual_cut, ← pref_eq]
      exact hcuts ⟨k, by omega⟩
    · refine ⟨0, 0, ?_⟩
      have hpref : prefCount p C k = (cells p).card := by
        unfold prefCount
        apply Finset.card_filter_eq_iff.mpr
        intro x hx
        have := color_lt p C x
        omega
      rw [actual_cut, ← pref_eq, hpref]
      simp [tailCard, p]

theorem all_small (D : YoungDiagram) (hd : D.card ≤ 20) :
    ∃ N d : ℕ, ∃ profile : ℕ → ℕ,
      0 < d ∧ Antitone profile ∧ (∀ i, N ≤ i → profile i = 0) ∧
      (∃ w : D.cells → Fin N → ℕ,
          (∀ a, ∑ i, w a i = d) ∧
          (∀ r i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i ≤ d) ∧
          (∀ s i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i ≤ d) ∧
          (∀ i, ∑ a, w a i = d * profile i.val)) ∧
      ∀ k : ℕ, ∃ r s : ℕ, k * (r+s) +
        ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard ≤
          ∑ i ∈ Finset.range k, profile i := by
  let p := D.rowLens
  have he : (cells p).card = D.card := congrArg Finset.card (actual_cells D)
  have hc := card_cells p
  have hn : p.sum ≤ 20 := by omega
  have hpos : ∀ x ∈ p, 0 < x := D.pos_of_mem_rowLens
  have hlen : p.length ≤ 20 := (len_le_sum p hpos).trans hn
  have hmem : p ∈ parts 20 p.sum p.sum :=
    parts_complete p 20 p.sum hlen D.rowLens_sorted.pairwise
      (fun x hx => ⟨hpos x hx, mem_le_sum p x hx⟩)
  obtain ⟨C,Q,hgood⟩ := all_cert p.sum hn p hmem
  exact good_solution D C Q hgood

end Ferrers20

theorem OMA.solution : OMA.R_mo_203962_R1_H1_R1_H2_R1.H1 := by
  intro D hcard hrow hcol
  exact Ferrers20.all_small D hcard
