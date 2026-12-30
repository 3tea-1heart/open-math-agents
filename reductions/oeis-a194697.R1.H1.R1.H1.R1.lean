import OMAReductions.R_oeis_a194697_R1_H1_R1
import Mathlib

-- Reduction oeis-a194697.R1.H1.R1.H1.R1 of step oeis-a194697.R1.H1.R1.H1
-- Ported from the A194433 oblique-room chamber induction proof.
-- Original A194433 statement by @julianibarz (#53783).
-- Parent frontier and dyadic invariants by @sturdy4days (#124808, reductions/oeis-a194433.R1.lean).
-- Chamber induction architecture and H1..H4 proofs by @avivorly (reductions/oeis-a194433.R1.H1.R1.lean,
-- proofs/oeis-a194433.R1.H1.R1.{H1,H2,H3,H4}.lean), integrated into reductions/oeis-a194433.R1.H2.R1.lean
-- by @wzwzwz9394 and @jaykobdetar.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.lean

/-!
# Coupled chamber reduction for the oblique finite-room recurrence of A194697

Reduces the oblique finite-room freeze `oeis-a194697.R1.H1.R1.H1` (`∀ k, (C (2^k) (2*2^k)).2 = ∅`)
to the four coupled chamber hypotheses `H1`, `H2`, `H3`, `H4` ported from the merged A194433
chamber formalization (`oeis-a194433.R1.H2.R1`), using `OMA.S_oeis_a194697.step (fun _ => true)`
for the unmasked D-toothpick dynamics. The `k = 0` (`h = 1`) case is discharged by `decide`, and
for `k ≥ 1` (`2 ≤ 2^k`) the oblique room `C h` coincides step-by-step with the `o = true, c = 0`
chamber `B true h 0` of `oeis-a194433.R1.H2.R1`.
-/

namespace OMA.R_oeis_a194697_R1_H1_R1_H1_R1
open OMA.S_oeis_a194697 Finset

private def ptLe (u v : Point) : Bool :=
  u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2)

private def vertices (S : Finset Edge) : Finset Point :=
  S.biUnion fun e => {e.1, e.2}

private def rawCandidates (S : Finset Edge) : Finset Edge :=
  OMA.S_oeis_a194697.rawCandidates (fun _ => true) S

private def freeCandidates (S : Finset Edge) : Finset Edge :=
  (rawCandidates S).filter fun e => e ∉ S ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S)

private def addedEdges (S : Finset Edge) : Finset Edge :=
  OMA.S_oeis_a194697.addedEdges (fun _ => true) S

private def step1 (S : Finset Edge) : Finset Edge :=
  OMA.S_oeis_a194697.step (fun _ => true) S

private def initialCross : Finset Edge :=
  { mkEdge (0, 0) (1, 0),
    mkEdge (0, 0) (-1, 0),
    mkEdge (0, 0) (0, 1),
    mkEdge (0, 0) (0, -1) }

private def structureAt (n : ℕ) : Finset Edge :=
  Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then initialCross else OMA.S_oeis_a194697.step (fun _ => true) s) n

namespace _R1
open OMA.S_oeis_a194697
private theorem mk_cases :
    ∀ (p q : Point), mkEdge p q = (p,q) ∨ mkEdge p q = (q,p) := by
  exact fun (p q : Point) => by
    unfold mkEdge
    split <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem mk_swap :
    ∀ (p q : Point), mkEdge q p = mkEdge p q := by
  exact fun (p q : Point) => by
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    simp only [mkEdge]
    split <;> split <;> simp_all [Prod.ext_iff] <;> omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem canon_mk :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ (p q : Point), Canonical (mkEdge p q) := by
  intro Canonical
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [Canonical,h]
    · unfold Canonical
      rw [h]
      exact (mk_swap p q).trans h


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem turn_mk :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := by
  intro rot turn
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [turn,h]
    · simp [turn,h,mk_swap]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem turn_four :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := by
  intro rot turn Canonical
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @_R1.turn_mk
  exact fun (e : Edge) (he : Canonical e) => by
    let x := e.1
    let y := e.2
    have first : turn e = mkEdge (rot x) (rot y) := rfl
    have second := congrArg (fun z => turn (turn z)) (turn_mk (rot x) (rot y))
    have third := congrArg turn (turn_mk (rot (rot x)) (rot (rot y)))
    have fourth := turn_mk (rot (rot (rot x))) (rot (rot (rot y)))
    exact (congrArg (fun z => turn (turn (turn z))) first).trans
      (second.trans (third.trans (fourth.trans (by simpa only [x,y,rot,neg_neg] using he))))


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem mem_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := by
  intro rot turn Closed Canonical
  have turn_four : ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := @_R1.turn_four
  exact fun {S : Finset Edge} (h : Closed S) (e : Edge) (he : Canonical e) => by
    refine ⟨fun ht => ?_, h e⟩
    simpa only [turn_four e he] using h _ (h _ (h _ ht))


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem diag_mk :
    ∀ (p q : Point), isDiag (mkEdge p q) = (p.1 != q.1 && p.2 != q.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h <;> rw [h] <;> simp only [isDiag]
    congr 1 <;> exact bne_comm


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem diag_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (e : Edge), isDiag (turn e) = isDiag e := by
  intro rot turn
  exact fun (e : Edge) => by
    unfold turn
    rw [diag_mk]
    apply Bool.eq_iff_iff.mpr
    simp [rot,isDiag,and_comm]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem opp_mk :
    ∀ (p q : Point), oppDiag (mkEdge p q) = mkEdge (p.1,q.2) (q.1,p.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [oppDiag,h]
    · simpa [oppDiag,h] using mk_swap (p.1,q.2) (q.1,p.2)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem opp_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := by
  intro rot turn
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @_R1.turn_mk
  exact fun (e : Edge) => by
    change turn (mkEdge _ _) = oppDiag (mkEdge (rot e.1) (rot e.2))
    rw [turn_mk,opp_mk]
    exact mk_swap _ _


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem neighbor_iff :
    ∀ (S : Finset Edge) (v u : Point), u ∈ neighbors S v ↔ ∃ e ∈ S,
          (e.1 = v ∧ e.2 = u) ∨ (e.1 = u ∧ e.2 = v) := by
  exact fun (S : Finset Edge) (v u : Point) => by
    simp only [neighbors,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨e,⟨he,hv⟩,hu⟩
      refine ⟨e,he,?_⟩
      split at hu <;> grind
    · rintro ⟨e,he,h|h⟩
      · exact ⟨e,⟨he,Or.inl h.1⟩,by simp [h.1,h.2]⟩
      · exact ⟨e,⟨he,Or.inr h.2⟩,by grind⟩


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem neighbor_mk :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := by
  intro Canonical
  exact fun {S : Finset Edge} (canon : ∀ e ∈ S, Canonical e) (v u : Point) => by
    rw [neighbor_iff]
    constructor
    · rintro ⟨e,he,h|h⟩
      · rw [←h.1,←h.2,canon e he]
        exact he
      · rw [mk_swap,←h.1,←h.2,canon e he]
        exact he
    · intro h
      refine ⟨_,h,?_⟩
      rcases mk_cases v u with hh|hh <;> simp [hh]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem rot_inj :
    let rot (p : Point) : Point := (-p.2, p.1)
    Function.Injective rot := by
  intro rot
  exact by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    simpa [rot, Prod.ext_iff, and_comm] using h


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem neighbors_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
        (v : Point), neighbors S (rot v) = (neighbors S v).image rot := by
  intro rot turn Closed Canonical
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @_R1.canon_mk
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @_R1.turn_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @_R1.mem_turn
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @_R1.neighbor_mk
  have rot_inj : Function.Injective rot := @_R1.rot_inj
  exact fun {S : Finset Edge} (hc : Closed S) (canon : ∀ e ∈ S, Canonical e)
      (v : Point) => by
    ext u
    let w : Point := (u.2,-u.1)
    have rw' : rot w = u := by simp [w,rot]
    rw [←rw',neighbor_mk canon,←turn_mk,mem_turn hc (mkEdge v w) (canon_mk _ _),←neighbor_mk canon]
    constructor
    · exact Finset.mem_image_of_mem _
    · rintro hm
      obtain ⟨z,hz,h⟩ := Finset.mem_image.mp hm
      rwa [←rot_inj h]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem vertex_iff :
    ∀ (S : Finset Edge) (v : Point), v ∈ vertices S ↔ ∃ u, u ∈ neighbors S v := by
  exact fun (S : Finset Edge) (v : Point) => by
    simp only [vertices, Finset.mem_biUnion, Finset.mem_insert,Finset.mem_singleton,neighbor_iff]
    grind


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem dirs_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := by
  intro rot
  exact fun (d b : Point) (hd : d ≠ (0,0)) (hb : b ∈ branchDirs d) => by
    obtain ⟨x,y⟩ := d
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp_all [rot,branchDirs,Prod.ext_iff] <;> grind


private theorem raw_witness :
    ∀ (S : Finset Edge) (e : Edge), e ∈ rawCandidates S ↔
        ∃ v ∈ vertices S, (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e := by
  exact fun (S : Finset Edge) (e : Edge) => by
    simp only [rawCandidates, OMA.S_oeis_a194697.rawCandidates, vertices, Finset.mem_biUnion]
    constructor
    · rintro ⟨v,hv,hh⟩
      split at hh
      · rename_i hc
        exact ⟨v,hv,hc.1,by simpa only [Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset] using hh⟩
      · simp at hh
    · rintro ⟨v,hv,hd,hh⟩
      exact ⟨v,hv,by simpa only [hd,and_true,if_true,Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset] using hh⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem raw_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
        (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := by
  intro rot turn Closed Canonical
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @_R1.turn_mk
  have rot_inj : Function.Injective rot := @_R1.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @_R1.neighbors_turn
  have dirs_turn : ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := @_R1.dirs_turn
  exact fun {S : Finset Edge} (hc : Closed S) (canon : ∀ e ∈ S, Canonical e)
      (loops : ∀ e ∈ S, e.1 ≠ e.2) => by
    intro e he
    obtain ⟨v,hv,hd,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 he
    have hu' : rot u ∈ neighbors S (rot v) := by
      rw [neighbors_turn hc canon]
      exact Finset.mem_image_of_mem _ hu
    have hd' : (neighbors S (rot v)).card = 1 := by
      rw [neighbors_turn hc canon,Finset.card_image_of_injective _ rot_inj,hd]
    have hv' : rot v ∈ vertices S := (vertex_iff _ _).2 ⟨_,hu'⟩
    have huv : v ≠ u := by
      rintro rfl
      obtain ⟨f,hf,h|h⟩ := (neighbor_iff _ _ _).1 hu <;> exact loops f hf (h.1.trans h.2.symm)
    have hdiff : (v.1-u.1,v.2-u.2) ≠ (0,0) := by
      simp only [ne_eq,Prod.ext_iff] at huv ⊢
      grind
    have hh := dirs_turn _ _ hdiff hb
    apply (raw_witness _ _).2
    refine ⟨_,hv',hd',_,hu',rot b,?_,?_⟩
    · convert hh using 2; simp [rot]; omega
    · rw [turn_mk]
      simp [rot,add_comm]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem raw_canon :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := by
  intro Canonical
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @_R1.canon_mk
  exact fun {S : Finset Edge} {e : Edge} (h : e ∈ rawCandidates S) => by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := (raw_witness _ _).1 h
    exact canon_mk _ _


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem free_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := by
  intro rot turn Closed
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @_R1.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @_R1.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @_R1.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @_R1.opp_turn
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @_R1.raw_canon
  exact fun {S : Finset Edge} (hc : Closed S) (hr : Closed (rawCandidates S)) => by
    intro e he
    obtain ⟨he,hn,hx⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hr _ he,?_,?_⟩
    · exact fun h => hn ((mem_turn hc _ (raw_canon he)).1 h)
    · rw [diag_turn,←opp_turn,mem_turn hc (oppDiag e) (canon_mk _ _)]
      exact hx


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem added_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := by
  intro rot turn Closed
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @_R1.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @_R1.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @_R1.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @_R1.opp_turn
  exact fun {S : Finset Edge} (hf : Closed (freeCandidates S)) => by
    intro e he
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    change turn e ∈ (freeCandidates S).filter (fun e => ¬(isDiag e = true ∧ oppDiag e ∈ freeCandidates S))
    refine Finset.mem_filter.mpr ⟨hf _ he,?_⟩
    rw [diag_turn,←opp_turn,mem_turn hf (oppDiag e) (canon_mk _ _)]
    exact hx


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem raw_unit :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
        (_h : e ∈ rawCandidates S), UnitEdge e := by
  intro UnitEdge
  exact fun {S : Finset Edge} (hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (h : e ∈ rawCandidates S) => by
    obtain ⟨v,_,_,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 h
    obtain ⟨f,hf,h⟩ := (neighbor_iff _ _ _).1 hu
    have hf' := hs _ hf
    have hbds : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := by
      unfold UnitEdge at hf'
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have valid : -1 ≤ b.1 ∧ b.1 ≤ 1 ∧ -1 ≤ b.2 ∧ b.2 ≤ 1 ∧ (b.1 ≠ 0 ∨ b.2 ≠ 0) := by
      by_cases hx : v.1-u.1=0 <;> by_cases hy : v.2-u.2=0 <;>
        simp [branchDirs,hx,hy] at hb <;> rcases hb with rfl|rfl <;> dsimp <;> omega
    rcases mk_cases v (v.1+b.1,v.2+b.2) with hh|hh <;>
      rw [hh] <;> simp only [UnitEdge,ne_eq,Prod.ext_iff] <;> omega


private theorem added_raw :
    ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ addedEdges S), e ∈ rawCandidates S := by
  exact fun {S : Finset Edge} {e : Edge} (h : e ∈ addedEdges S) => by
    unfold addedEdges OMA.S_oeis_a194697.addedEdges at h
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem added_invariants :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := by
  intro rot turn Closed Canonical UnitEdge Invariants
  have raw_closed : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := @_R1.raw_closed
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @_R1.raw_canon
  have free_closed : ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := @_R1.free_closed
  have added_closed : ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := @_R1.added_closed
  have raw_unit : ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (_h : e ∈ rawCandidates S), UnitEdge e := @_R1.raw_unit
  exact fun {S : Finset Edge} (hs : Invariants S) => by
    obtain ⟨hc,hcan,hu⟩ := hs
    exact ⟨added_closed (free_closed hc (raw_closed hc hcan (fun e he => (hu e he).2.2.2.2))),
      fun _ he => raw_canon (added_raw he),fun _ he => raw_unit hu (added_raw he)⟩


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem structure_invariants :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    ∀ (n : ℕ), Invariants (structureAt n) := by
  intro rot turn Closed Canonical UnitEdge Invariants
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @_R1.canon_mk
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @_R1.added_invariants
  exact fun (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,Invariants,Closed]
      rcases n with _|n
      · change Closed initialCross ∧ (∀ e ∈ initialCross, Canonical e) ∧ ∀ e ∈ initialCross, UnitEdge e
        constructor
        · intro e he
          simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he
          rcases he with rfl|rfl|rfl|rfl <;> decide
        constructor <;> intro e he <;>
          simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he <;>
          rcases he with rfl|rfl|rfl|rfl <;> first | exact canon_mk _ _ | (unfold UnitEdge; decide)
      · obtain ⟨hc,hcan,hu⟩ := ih (n+1) (by omega)
        obtain ⟨hac,hacan,hau⟩ := added_invariants ⟨hc,hcan,hu⟩
        change Invariants (structureAt (n+1) ∪ addedEdges (structureAt (n+1)))
        refine ⟨?_,?_,?_⟩
        · intro e he
          rcases Finset.mem_union.mp he with he|he
          · exact Finset.mem_union_left _ (hc _ he)
          · exact Finset.mem_union_right _ (hac _ he)
        · intro e he
          exact (Finset.mem_union.mp he).elim (hcan e) (hacan e)
        · intro e he
          exact (Finset.mem_union.mp he).elim (hu e) (hau e)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem mirror_twice :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := by
  intro mirror
  exact fun (b : Bool) (p : Point) => by
    cases b <;> simp [mirror]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem mirrored_mk :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := by
  intro mirror mirrored
  exact fun (b : Bool) (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [mirrored,h]
    · simp [mirrored,h,mk_swap]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem mem_mirrored :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := by
  intro Canonical EdgeMapClosed mirror mirrored
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @_R1.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @_R1.mirrored_mk
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (he : Canonical e) => by
    refine ⟨fun h => ?_,hc _⟩
    have hh := hc _ h
    change mirrored b (mkEdge (mirror b e.1) (mirror b e.2)) ∈ S at hh
    rwa [mirrored_mk,mirror_twice,mirror_twice,he] at hh


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem neighbors_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @_R1.canon_mk
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @_R1.neighbor_mk
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @_R1.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @_R1.mirrored_mk
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @_R1.mem_mirrored
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (canon : ∀ e ∈ S, Canonical e) (v : Point) => by
    ext u
    let w := mirror b u
    have hw : mirror b w = u := mirror_twice b u
    rw [←hw,neighbor_mk canon,←mirrored_mk,mem_mirrored hc _ (canon_mk _ _),←neighbor_mk canon]
    constructor
    · exact Finset.mem_image_of_mem _
    · intro h
      obtain ⟨z,hz,hh⟩ := Finset.mem_image.mp h
      have h' := congrArg (mirror b) hh
      rw [mirror_twice,mirror_twice] at h'
      rwa [←h']


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem dirs_mirror :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (t : Bool) (d b : Point) (_hb : b ∈ branchDirs d), mirror t b ∈ branchDirs (mirror t d) := by
  intro mirror
  exact fun (t : Bool) (d b : Point) (hb : b ∈ branchDirs d) => by
    obtain ⟨x,y⟩ := d
    cases t <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp_all [mirror,branchDirs] <;> grind


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem raw_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {t : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror t) S)
        (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror t) (rawCandidates S) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @_R1.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @_R1.mirrored_mk
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @_R1.neighbors_mirror
  have dirs_mirror : ∀ (t : Bool) (d b : Point) (_hb : b ∈ branchDirs d), mirror t b ∈ branchDirs (mirror t d) := @_R1.dirs_mirror
  exact fun {t : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror t) S)
      (canon : ∀ e ∈ S, Canonical e) => by
    intro e he
    obtain ⟨v,_,hd,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 he
    have hu' : mirror t u ∈ neighbors S (mirror t v) := by
      rw [neighbors_mirror hc canon]
      exact Finset.mem_image_of_mem _ hu
    have hd' : (neighbors S (mirror t v)).card = 1 := by
      rw [neighbors_mirror hc canon,Finset.card_image_of_injective _ (Function.LeftInverse.injective (mirror_twice t)),hd]
    have hh := dirs_mirror t _ _ hb
    apply (raw_witness _ _).2
    refine ⟨_,(vertex_iff _ _).2 ⟨_,hu'⟩,hd',_,hu',mirror t b,?_,?_⟩
    · cases t <;> convert hh using 2 <;> simp [mirror] <;> omega
    · change _ = mirrored t _
      rw [mirrored_mk]
      cases t <;> simp [mirror,add_comm]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem diag_mirrored :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (e : Edge), isDiag (mirrored b e) = isDiag e := by
  intro mirror mirrored
  exact fun (b : Bool) (e : Edge) => by
    unfold mirrored
    rw [diag_mk]
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp [mirror,isDiag]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem opp_mirrored :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (e : Edge), mirrored b (oppDiag e) = oppDiag (mirrored b e) := by
  intro mirror mirrored
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @_R1.mirrored_mk
  exact fun (b : Bool) (e : Edge) => by
    change mirrored b (mkEdge _ _) = oppDiag (mkEdge (mirror b e.1) (mirror b e.2))
    rw [mirrored_mk,opp_mk]
    cases b <;> rfl


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem added_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @_R1.canon_mk
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @_R1.raw_canon
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @_R1.mem_mirrored
  have raw_mirror : ∀ {t : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror t) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror t) (rawCandidates S) := @_R1.raw_mirror
  have diag_mirrored : ∀ (b : Bool) (e : Edge), isDiag (mirrored b e) = isDiag e := @_R1.diag_mirrored
  have opp_mirrored : ∀ (b : Bool) (e : Edge), mirrored b (oppDiag e) = oppDiag (mirrored b e) := @_R1.opp_mirrored
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (canon : ∀ e ∈ S, Canonical e) => by
    have hr := raw_mirror hc canon
    have hf : EdgeMapClosed (mirror b) (freeCandidates S) := by
      intro e he
      obtain ⟨he,hn,hx⟩ := Finset.mem_filter.mp he
      change mirrored b e ∈ freeCandidates S
      refine Finset.mem_filter.mpr ⟨hr _ he,?_,?_⟩
      · exact fun h => hn ((mem_mirrored hc _ (raw_canon he)).1 h)
      · rwa [diag_mirrored,←opp_mirrored,mem_mirrored hc (oppDiag e) (canon_mk _ _)]
    intro e he
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    change mirrored b e ∈ (freeCandidates S).filter (fun e => ¬(isDiag e = true ∧ oppDiag e ∈ freeCandidates S))
    refine Finset.mem_filter.mpr ⟨hf _ he,?_⟩
    rwa [diag_mirrored,←opp_mirrored,mem_mirrored hf (oppDiag e) (canon_mk _ _)]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem stage_reflection :
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := by
  intro EdgeMapClosed mirror
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  have added_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := @_R1.added_mirror
  exact fun (b : Bool) (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,EdgeMapClosed]
      rcases n with _|n
      · change EdgeMapClosed (mirror b) initialCross
        intro e he
        simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl|rfl <;> cases b <;> decide
      · have hc := ih (n+1) (by omega)
        have can := (structure_invariants (n+1)).2.1
        intro e he
        rcases Finset.mem_union.mp he with he|he
        · exact Finset.mem_union_left _ (hc _ he)
        · exact Finset.mem_union_right _ (added_mirror hc can _ he)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem in_mk_edge :
    ∀ {p q t u : Point} (_h : mkEdge p q = mkEdge t u), (p = t ∧ q = u) ∨ (p = u ∧ q = t) := by
  exact fun {p q t u : Point} (h : mkEdge p q = mkEdge t u) => by
    rcases mk_cases p q with hh|hh <;> rcases mk_cases t u with h'|h' <;>
      rw [hh,h'] at h <;> simp only [Prod.mk.injEq] at h <;> tauto


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem unit_neighbor :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
        {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := by
  intro UnitEdge
  exact fun {S : Finset Edge} (h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (hv : u ∈ neighbors S v) => by
    obtain ⟨e,he,hp⟩ := (neighbor_iff _ _ _).1 hv
    have hh := h _ he
    unfold UnitEdge at hh
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem direction_bounds :
    ∀ {v u b : Point}
        (_lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1)
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), -1 ≤ b.1 ∧ b.1 ≤ 1 ∧ -1 ≤ b.2 ∧ b.2 ≤ 1 := by
  exact fun {v u b : Point}
      (lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1)
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) => by
    by_cases hx : v.1-u.1=0 <;> by_cases hy : v.2-u.2=0 <;>
      simp [branchDirs,hx,hy] at hb <;> rcases hb with rfl|rfl <;> dsimp <;> omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem bound_next :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let FrontBound (n : ℕ) (p q : Point) : Prop :=
      p.1 ≤ n ∧ (p.1 = n →
        p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
        (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
        (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
    ∀ {n : ℕ} {v u b : Point} (_hv : FrontBound n v u)
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (_width : b.1 ≤ 1), FrontBound (n+1) (v.1+b.1,v.2+b.2) v := by
  intro peak FrontBound
  exact fun {n : ℕ} {v u b : Point} (hv : FrontBound n v u)
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (width : b.1 ≤ 1) => by
    obtain ⟨lim,front⟩ := hv
    unfold FrontBound
    simp only [Nat.cast_add,Nat.cast_one]
    refine ⟨by omega,fun eq => ?_⟩
    have f : v.1 = n := by omega
    have bx : b.1 = 1 := by omega
    obtain ⟨hy,par,ux,shape,tip⟩ := front f
    have dx : v.1-u.1=1 := by omega
    split at shape
    next ev =>
      simp [branchDirs,dx,shape] at hb
      rcases hb with rfl|rfl <;> simp only at * <;>
        unfold peak at * <;> push_cast <;> split <;> omega
    next ev =>
      have ny : v.2-u.2 ≠ 0 := by omega
      simp [branchDirs,dx,ny] at hb
      rcases hb with rfl|rfl <;> simp only at * <;>
        unfold peak at * <;> push_cast <;> split <;> omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem bounds_at :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let FrontBound (n : ℕ) (p q : Point) : Prop :=
      p.1 ≤ n ∧ (p.1 = n →
        p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
        (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
        (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
    ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := by
  intro peak FrontBound
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @_R1.unit_neighbor
  have bound_next : ∀ {n : ℕ} {v u b : Point} (_hv : FrontBound n v u)
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (_width : b.1 ≤ 1), FrontBound (n+1) (v.1+b.1,v.2+b.2) v := @_R1.bound_next
  exact fun (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,neighbors]
      rcases n with _|n
      · intro p q h
        obtain ⟨e,he,h⟩ := (neighbor_iff _ _ _).1 h
        change e ∈ initialCross at he; simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl|rfl <;> rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          unfold FrontBound peak <;> decide
      · let t := n+1
        have hold := ih t (by dsimp [t]; omega)
        intro p q h
        obtain ⟨e,he,hpair⟩ := (neighbor_iff _ _ _).1 h
        change e ∈ structureAt t ∪ addedEdges (structureAt t) at he
        rcases Finset.mem_union.mp he with he|he
        · have hbefore := hold p q ((neighbor_iff _ _ _).2 ⟨_,he,hpair⟩)
          refine ⟨by have := hbefore.1; dsimp [t] at *; omega,?_⟩
          intro eq
          have := hbefore.1
          dsimp [t] at *
          omega
        · obtain ⟨v,_,_,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 (added_raw he)
          have hv := hold v u hu
          have wh := (direction_bounds (unit_neighbor (structure_invariants t).2.2 hu) hb).2.1
          let z : Point := (v.1+b.1,v.2+b.2)
          have hz : FrontBound (t+1) z v := bound_next hv hb wh
          have hvz : FrontBound (t+1) v z := by
            have hl := hv.1
            constructor <;> dsimp [t] at * <;> omega
          rcases mk_cases v z with hh|hh <;>
            change (mkEdge v z).1 = p ∧ (mkEdge v z).2 = q ∨ (mkEdge v z).1 = q ∧ (mkEdge v z).2 = p at hpair <;>
            rw [hh] at hpair <;> rcases hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact hz | exact hvz


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem vertex_bound :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := by
  intro peak
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @_R1.bounds_at
  exact fun {p : Point} {n : ℕ} (hp : p ∈ vertices (structureAt n)) => by
    obtain ⟨u,hu⟩ := (vertex_iff _ _).1 hp
    obtain ⟨hx,hf⟩ := bounds_at n p u hu
    exact ⟨hx,fun h => ⟨(hf h).1,(hf h).2.1⟩⟩


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem tip_neighbors :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := by
  intro peak frontPoint frontPrev
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @_R1.bounds_at
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n) => by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro h
      have hh := ((bounds_at n _ _ h).2 rfl)
      exact Prod.ext hh.2.2.1 (hh.2.2.2.2 rfl)
    · rintro rfl
      exact (neighbor_mk (structure_invariants n).2.1 _ _).2 hp


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem raw_from_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := by
  intro peak frontPoint frontPrev
  have tip_neighbors : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := @_R1.tip_neighbors
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)) => by
    have hq := tip_neighbors hp
    have hn : frontPrev n ∈ neighbors (structureAt n) (frontPoint n) := by simp [hq]
    apply (raw_witness _ _).2
    refine ⟨_,(vertex_iff _ _).2 ⟨_,hn⟩,by simp [hq],_,hn,_,?_,rfl⟩
    simpa [frontPoint,frontPrev] using hb


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem edge_absent :
    ∀ {n : ℕ} {p q : Point} (_h : q ∉ vertices (structureAt n)), mkEdge p q ∉ structureAt n := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  exact fun {n : ℕ} {p q : Point} (h : q ∉ vertices (structureAt n)) => by
    intro he
    apply h
    apply (vertex_iff _ _).2
    refine ⟨p,(neighbor_mk (structure_invariants n).2.1 _ _).2 ?_⟩
    rwa [mk_swap]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem raw_absent :
    ∀ {S : Finset Edge} {p q : Point} (_hp : p ∉ vertices S) (_hq : q ∉ vertices S), mkEdge p q ∉ rawCandidates S := by
  exact fun {S : Finset Edge} {p q : Point} (hp : p ∉ vertices S) (hq : q ∉ vertices S) => by
    intro he
    obtain ⟨v,hv,_,_,_,b,_,eq⟩ := (raw_witness _ _).1 he
    rcases in_mk_edge eq with hh|hh
    · exact hp (hh.1 ▸ hv)
    · exact hq (hh.1 ▸ hv)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem diagonal_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := by
  intro peak frontPoint frontPrev
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @_R1.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @_R1.raw_from_tip
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (odd : n%2 ≠ 0) (s : ℤ) (hs : s=1 ∨ s= -1) => by
    let e := mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s)
    have hb : (1,s) ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2) := by
      have he : peak n - ((n:ℤ)-1)/2 = 0 := by unfold peak; omega
      simpa [branchDirs,he] using hs
    have hr : e ∈ rawCandidates (structureAt n) := raw_from_tip hp _ hb
    have right (y : ℤ) : ((n:ℤ)+1,y) ∉ vertices (structureAt n) := by
      intro h
      have hx := (vertex_bound h).1
      dsimp at hx
      omega
    have across : ((n:ℤ),peak n+s) ∉ vertices (structureAt n) := by
      intro h
      have hx := ((vertex_bound h).2 rfl).2
      dsimp only at hx
      omega
    have id : oppDiag e = mkEdge ((n:ℤ),peak n+s) ((n:ℤ)+1,peak n) := opp_mk _ _
    have hfree : e ∈ freeCandidates (structureAt n) := by
      refine Finset.mem_filter.mpr ⟨hr,edge_absent (right _),?_⟩
      rintro ⟨_,ho⟩
      rw [id] at ho
      exact edge_absent (right _) ho
    refine Finset.mem_filter.mpr ⟨hfree,?_⟩
    rintro ⟨_,ho⟩
    change oppDiag e ∈ freeCandidates (structureAt n) at ho
    rw [id] at ho
    exact raw_absent across (right _) (Finset.mem_filter.mp ho).1


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem axial_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := by
  intro peak frontPoint frontPrev
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @_R1.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @_R1.raw_from_tip
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (even : n%2 = 0) (b : Point) (hb : b=(1,0) ∨ b=(0,1)) => by
    let e := mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2)
    have hd : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2) := by
      have ho : peak n - ((n:ℤ)-1)/2 = 1 := by unfold peak; omega
      simpa [branchDirs,ho] using hb
    have hr : e ∈ rawCandidates (structureAt n) := raw_from_tip hp _ hd
    have dn : isDiag e = false := by
      dsimp only [e]
      rw [diag_mk]
      rcases hb with rfl|rfl <;> simp [frontPoint]
    have noVertex : ((n:ℤ)+b.1,peak n+b.2) ∉ vertices (structureAt n) := by
      intro h
      have lim := vertex_bound h
      rcases hb with rfl|rfl <;> simp at lim
    have hf : e ∈ freeCandidates (structureAt n) := Finset.mem_filter.mpr ⟨hr,edge_absent noVertex,by simp [dn]⟩
    change e ∈ addedEdges (structureAt n)
    exact Finset.mem_filter.mpr ⟨hf,by simp [dn]⟩


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem peak_link :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ (n : ℕ) (_hn : 1 ≤ n), mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n := by
  intro peak frontPoint frontPrev
  have diagonal_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := @_R1.diagonal_tip
  have axial_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := @_R1.axial_tip
  exact fun (n : ℕ) (hn : 1 ≤ n) => by
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => decide
      | succ t =>
        have h0 := ih (by omega)
        let m := t+1
        change mkEdge (frontPoint (m+1)) (frontPrev (m+1)) ∈ structureAt m ∪ addedEdges (structureAt m)
        apply Finset.mem_union_right
        rw [mk_swap]
        have hprev : frontPrev (m+1) = frontPoint m := by
          apply Prod.ext <;> simp [frontPrev, frontPoint, peak]
        rw [hprev]
        by_cases he : m%2 ≠ 0
        · convert diagonal_tip h0 he 1 (Or.inl rfl) using 2
          apply Prod.ext <;> simp [frontPoint,peak] <;> omega
        · have hh := axial_tip h0 (by omega) (1,0) (Or.inl rfl)
          convert hh using 2
          apply Prod.ext <;> simp [frontPoint,peak] <;> omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem column_dirs :
    ∀ {n : ℕ} {z d : ℤ} {u : Point}
        (_hu : u ∈ neighbors (structureAt n) ((n:ℤ),z)), (1,d) ∈ branchDirs ((n:ℤ)-u.1,z-u.2) ↔
          (if n%2=0 then d=0 else d= -1 ∨ d=1) := by
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @_R1.bounds_at
  exact fun {n : ℕ} {z d : ℤ} {u : Point}
      (hu : u ∈ neighbors (structureAt n) ((n:ℤ),z)) => by
    have h := ((bounds_at n _ _ hu).2 rfl)
    obtain ⟨_,_,ux,shape,_⟩ := h
    dsimp only at ux shape
    have dx : (n:ℤ)-u.1=1 := by omega
    rw [dx]
    split at shape
    next odd =>
      have dy : z-u.2 = 0 := by omega
      simp [branchDirs,dy,odd,or_comm]
    next even =>
      have dy : z-u.2 ≠ 0 := by omega
      have ev : n%2=0 := by omega
      simp [branchDirs,dy,ev]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem right_absent :
    ∀ (n : ℕ) (y : ℤ), ((n:ℤ)+1,y) ∉ vertices (structureAt n) := by
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @_R1.vertex_bound
  exact fun (n : ℕ) (y : ℤ) => by
    intro h
    have ht := (vertex_bound h).1
    dsimp only at ht
    omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem structure_next :
    ∀ {n : ℕ} (_hn : 1 ≤ n), structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
  exact fun {n : ℕ} (hn : 1 ≤ n) => by
    cases n <;> first | omega | rfl


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem outgoing_column_added :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ {n : ℕ} {z y : ℤ} (_leaf : ColumnLeaf n z)
        (_step : if n%2=0 then y=z else y=z-1 ∨ y=z+1), mkEdge ((n:ℤ),z) ((n:ℤ)+1,y) ∈ addedEdges (structureAt n) := by
  intro ColumnLeaf
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @_R1.vertex_bound
  exact fun {n : ℕ} {z y : ℤ} (leaf : ColumnLeaf n z)
      (step : if n%2=0 then y=z else y=z-1 ∨ y=z+1) => by
    let e := mkEdge ((n:ℤ),z) ((n:ℤ)+1,y)
    obtain ⟨u, only⟩ := Finset.card_eq_one.mp leaf
    have hu : u ∈ neighbors (structureAt n) ((n:ℤ),z) := by simp [only]
    have hv : ((n:ℤ),z) ∈ vertices (structureAt n) := (vertex_iff _ _).2 ⟨u,hu⟩
    have hd := (column_dirs (d := y-z) hu).2 (by by_cases ev : n%2=0 <;> simp only [ev,if_true,if_false] at step ⊢ <;> omega)
    have raw : e ∈ rawCandidates (structureAt n) := by
      apply (raw_witness _ _).2
      exact ⟨_,hv,leaf,u,hu,(1,y-z),hd,by simp [e]⟩
    have other : oppDiag e = mkEdge ((n:ℤ),y) ((n:ℤ)+1,z) := opp_mk _ _
    have free : e ∈ freeCandidates (structureAt n) := by
      apply Finset.mem_filter.mpr
      refine ⟨raw,edge_absent (right_absent n y),?_⟩
      rintro ⟨_, h⟩
      exact edge_absent (right_absent n z) (other ▸ h)
    change e ∈ addedEdges (structureAt n)
    apply Finset.mem_filter.mpr
    refine ⟨free,?_⟩
    rintro ⟨diag, h⟩
    rw [other] at h
    have different : z ≠ y := by simpa [e,diag_mk] using diag
    have across : ((n:ℤ),y) ∉ vertices (structureAt n) := by
      intro hy
      have hz' := ((vertex_bound hv).2 rfl).2
      have hy' := ((vertex_bound hy).2 rfl).2
      dsimp only at hz' hy'
      split at step <;> omega
    exact raw_absent across (right_absent n z) (Finset.mem_filter.mp h).1


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem column_neighbors :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ {n : ℕ} (_hn : 1 ≤ n) (y : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v=((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n%2=0 then y=z else y=z-1 ∨ y=z+1) := by
  intro ColumnLeaf
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @_R1.unit_neighbor
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @_R1.vertex_bound
  have outgoing_column_added : ∀ {n : ℕ} {z y : ℤ} (_leaf : ColumnLeaf n z)
      (_step : if n%2=0 then y=z else y=z-1 ∨ y=z+1), mkEdge ((n:ℤ),z) ((n:ℤ)+1,y) ∈ addedEdges (structureAt n) := @_R1.outgoing_column_added
  exact fun {n : ℕ} (hn : 1 ≤ n) (y : ℤ) (v : Point) => by
    rw [neighbor_mk (structure_invariants _).2.1, mk_swap, structure_next hn, Finset.mem_union]
    constructor
    · rintro (old | new)
      · exact False.elim (edge_absent (right_absent n y) old)
      obtain ⟨s, hs, leaf, u, hu, b, dir, eq⟩ := (raw_witness _ _).1 (added_raw new)
      have bound := (vertex_bound hs).1
      have width := (direction_bounds (unit_neighbor (structure_invariants n).2.2 hu) dir).2.1
      rcases in_mk_edge eq with ⟨rfl, target⟩ | ⟨bad, _⟩
      · have tx := congrArg Prod.fst target
        have ty := congrArg Prod.snd target
        dsimp only at tx ty
        have sx : s.1=(n:ℤ) := by omega
        have bx : b.1=1 := by omega
        refine ⟨s.2, Prod.ext sx rfl, ?_, ?_⟩
        · change (neighbors (structureAt n) ((n:ℤ),s.2)).card = 1
          rwa [← sx]
        · have dir' : (1,b.2) ∈ branchDirs ((n:ℤ)-u.1,s.2-u.2) := by rwa [← sx, ← bx]
          have hu' : u ∈ neighbors (structureAt n) ((n:ℤ),s.2) := by rwa [← sx]
          have d := (column_dirs hu').1 dir'
          by_cases ev : n%2=0 <;> simp only [ev,if_true,if_false] at d ⊢ <;> omega
      · rw [bad] at hs
        exact False.elim (right_absent n y hs)
    · rintro ⟨z,rfl,leaf,step⟩
      exact Or.inr (outgoing_column_added leaf step)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem bit_zero :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (y : ℤ), bit 0 y = if y=0 then 1 else 0 := by
  intro bit
  exact fun (y : ℤ) => rfl


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem bit_succ :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (t : ℕ) (y : ℤ), bit (t+1) y = bit t (y-1)+bit t (y+1) := by
  intro bit
  exact fun (t : ℕ) (y : ℤ) => rfl


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem power_step :
    ∀ (f : ℕ → ℤ → ZMod 2)
        (_step : ∀ t y, f (t+1) y = f t (y-1)+f t (y+1))
        (j t : ℕ) (y : ℤ), f (t+2^j) y = f t (y-(2:ℤ)^j)+f t (y+(2:ℤ)^j) := by
  exact fun (f : ℕ → ℤ → ZMod 2)
      (step : ∀ t y, f (t+1) y = f t (y-1)+f t (y+1))
      (j t : ℕ) (y : ℤ) => by
    induction j generalizing t y with
    | zero => simpa using step t y
    | succ j ih =>
      have time : t+2^(j+1) = (t+2^j)+2^j := by rw [pow_succ]; omega
      rw [time, ih, ih, ih]
      have left : y-(2:ℤ)^j-2^j = y-2^(j+1) := by ring
      have right : y+(2:ℤ)^j+2^j = y+2^(j+1) := by ring
      rw [left, right, sub_add_cancel, add_sub_cancel_right]
      have two : (2 : ZMod 2) = 0 := by decide
      linear_combination f t y * two


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem bit_at_power :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := by
  intro bit
  have bit_zero : ∀ (y : ℤ), bit 0 y = if y=0 then 1 else 0 := @_R1.bit_zero
  have bit_succ : ∀ (t : ℕ) (y : ℤ), bit (t+1) y = bit t (y-1)+bit t (y+1) := @_R1.bit_succ
  exact fun (j : ℕ) (y : ℤ) => by
    have h := power_step bit bit_succ j 0 y
    simp only [zero_add, bit_zero] at h
    have positive : (0 : ℤ) < 2^j := pow_pos (by decide) _
    rw [h]
    split_ifs <;> first | decide | omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem bit_succ_ne_zero :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
          (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := by
  intro bit
  exact fun (t : ℕ) (y : ℤ) => by
    have law : ∀ a b : ZMod 2, a+b ≠ 0 ↔ (a ≠ 0 ∧ b = 0) ∨ (a = 0 ∧ b ≠ 0) := by decide
    exact law _ _


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem columnLeaf_next :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ {n : ℕ} (_law : ColumnNeighborLaw n) (y : ℤ), ColumnLeaf (n+1) y ↔
          (if n%2=0 then ColumnLeaf n y else Xor (ColumnLeaf n (y-1)) (ColumnLeaf n (y+1))) := by
  intro ColumnLeaf ColumnNeighborLaw
  exact fun {n : ℕ} (law : ColumnNeighborLaw n) (y : ℤ) => by
    classical
    let N := neighbors (structureAt (n+1)) ((n:ℤ)+1,y)
    change N.card = 1 ↔ _
    by_cases even : n%2 = 0
    · rw [if_pos even]
      have mem (v : Point) : v ∈ N ↔ v = ((n:ℤ),y) ∧ ColumnLeaf n y := by
        rw [show (v ∈ N) ↔ _ from law y v]
        simp [even]
      by_cases l : ColumnLeaf n y
      · have e : N = {((n:ℤ),y)} := by ext v; simp [mem,l]
        simp [e,l]
      · have e : N = ∅ := by ext v; simp [mem,l]
        simp [e,l]
    · rw [if_neg even]
      let a : Point := (n,y-1)
      let b : Point := (n,y+1)
      have distinct : a ≠ b := by
        intro h
        have hh := congrArg Prod.snd h
        dsimp [a,b] at hh
        omega
      have mem (v : Point) : v ∈ N ↔
          (v=a ∧ ColumnLeaf n (y-1)) ∨ (v=b ∧ ColumnLeaf n (y+1)) := by
        rw [show (v ∈ N) ↔ _ from law y v]
        simp only [even, if_false]
        constructor
        · rintro ⟨z,rfl,l,h|h⟩
          · have zz : z = y+1 := by omega
            exact Or.inr ⟨by rw [zz],zz ▸ l⟩
          · have zz : z = y-1 := by omega
            exact Or.inl ⟨by rw [zz],zz ▸ l⟩
        · rintro (⟨rfl,l⟩|⟨rfl,l⟩)
          · exact ⟨y-1,rfl,l,Or.inr (by omega)⟩
          · exact ⟨y+1,rfl,l,Or.inl (by omega)⟩
      have e : N = (if ColumnLeaf n (y-1) then {a} else ∅) ∪
          (if ColumnLeaf n (y+1) then {b} else ∅) := by
        ext v
        by_cases l : ColumnLeaf n (y-1) <;> by_cases r : ColumnLeaf n (y+1) <;> simp [mem,l,r]
      rw [e]
      by_cases l : ColumnLeaf n (y-1) <;> by_cases r : ColumnLeaf n (y+1) <;>
        simp [l,r,Xor,distinct]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem columnLeaf_one :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ (y : ℤ), ColumnLeaf 1 y ↔ y=0 := by
  intro ColumnLeaf
  exact fun (y : ℤ) => by
    have vertices_one : vertices (structureAt 1) =
        {((0,0) : Point), (1,0), (-1,0), (0,1), (0,-1)} := by decide +kernel
    constructor
    · intro leaf
      change (neighbors (structureAt 1) (1,y)).card=1 at leaf
      have ne : (neighbors (structureAt 1) (1,y)).Nonempty := Finset.card_pos.mp (by omega)
      have v := (vertex_iff (structureAt 1) (1,y)).2 ne
      rw [vertices_one] at v
      simpa using v
    · rintro rfl
      unfold ColumnLeaf
      decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem columnLeaf_iff_bit :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ y : ℤ, ColumnLeaf n y ↔ bit (n/2) y ≠ 0 := by
  intro ColumnLeaf bit ColumnNeighborLaw
  have bit_succ_ne_zero : ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
        (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := @_R1.bit_succ_ne_zero
  have columnLeaf_next : ∀ {n : ℕ} (_law : ColumnNeighborLaw n) (y : ℤ), ColumnLeaf (n+1) y ↔
        (if n%2=0 then ColumnLeaf n y else Xor (ColumnLeaf n (y-1)) (ColumnLeaf n (y+1))) := @_R1.columnLeaf_next
  have columnLeaf_one : ∀ (y : ℤ), ColumnLeaf 1 y ↔ y=0 := @_R1.columnLeaf_one
  exact fun (laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (hn : 1 ≤ n) => by
    induction n,hn using Nat.le_induction with
    | base => intro y; simp [columnLeaf_one,bit]
    | succ n hn ih =>
      intro y
      rw [columnLeaf_next (laws n hn)]
      by_cases h : n % 2 = 0
      · rw [if_pos h,show (n+1)/2=n/2 by omega,ih]
      · rw [if_neg h,show (n+1)/2=n/2+1 by omega,bit_succ_ne_zero]
        simp only [Xor,ih,not_not]
        tauto


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem raw_of_proposes :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    ∀ {S v e} (_h : Proposes S v e), e ∈ rawCandidates S := by
  intro Proposes
  exact fun {S v e} (h : Proposes S v e) => by
    obtain ⟨hh,u,hu,b,hb,h⟩ := h
    exact (raw_witness _ _).2 ⟨v,(vertex_iff _ _).2 ⟨u,hu⟩,hh,u,hu,b,hb,h⟩


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem exists_proposes :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := by
  intro Proposes
  exact fun {S e} (h : e ∈ rawCandidates S) => by
    obtain ⟨v,_,hf⟩ := (raw_witness _ _).1 h
    exact ⟨v,hf⟩


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem local_turn :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {v u b : Point} (_hv : UnitEdge (mkEdge v u))
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = !(isDiag (mkEdge v u)) ∧
        color (v.1+b.1,v.2+b.2) = nextColor (isDiag (mkEdge v u)) (color v) := by
  intro UnitEdge color nextColor
  exact fun {v u b : Point} (hv : UnitEdge (mkEdge v u))
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) => by
    have lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 ∧ v ≠ u := by
      rcases mk_cases v u with he|he <;> rw [he] at hv <;>
        simp only [UnitEdge,ne_eq,Prod.ext_iff] at hv ⊢ <;> omega
    rw [diag_mk,diag_mk]
    by_cases hx : v.1 = u.1 <;> by_cases hy : v.2 = u.2 <;>
      simp_all [branchDirs,sub_eq_zero] <;> rcases hb with rfl|rfl <;>
      simp_all [color,nextColor,Prod.ext_iff] <;> omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem free_origin :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
        (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
          color v = c ∧ color z = nextColor t c := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile nextColor
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @_R1.neighbor_mk
  have local_turn : ∀ {v u b : Point} (_hv : UnitEdge (mkEdge v u))
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = !(isDiag (mkEdge v u)) ∧
      color (v.1+b.1,v.2+b.2) = nextColor (isDiag (mkEdge v u)) (color v) := @_R1.local_turn
  exact fun {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c)
      (prop : Proposes S v e) (he : e ∈ freeCandidates S) => by
    have fresh := age v e prop he
    obtain ⟨_,u,hu,b,hb,rfl⟩ := prop
    obtain ⟨ht,hc⟩ := prof v fresh u hu
    have hu' := (neighbor_mk inv.2.1 v u).1 hu
    have turn := local_turn (inv.2.2 _ hu') hb
    rw [ht,hc] at turn
    exact ⟨_,rfl,(vertex_iff _ _).2 ⟨u,hu⟩,turn.1,hc,turn.2⟩


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem diag_source_color :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
        (_he : e ∈ freeCandidates S) (_hd : isDiag e = true), color e.1 = c := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile
  let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @_R1.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @_R1.free_origin
  exact fun {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c)
      (he : e ∈ freeCandidates S) (hd : isDiag e = true) => by
    obtain ⟨v,hv⟩ := exists_proposes (Finset.mem_filter.mp he).1
    obtain ⟨z,rfl,_,ht,hv,hz⟩ := free_origin inv age prof hv he
    cases t <;> simp_all [nextColor]
    rcases mk_cases v z with h|h <;> simp_all


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem opposite_changes_color :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    ∀ {e : Edge} (_unit : UnitEdge e) (_diag : isDiag e = true), color (oppDiag e).1 ≠ color e.1 := by
  intro UnitEdge color
  exact fun {e : Edge} (unit : UnitEdge e) (diag : isDiag e = true) => by
    simp only [isDiag,Bool.and_eq_true,bne_iff_ne] at diag
    unfold UnitEdge at unit
    unfold oppDiag
    rcases mk_cases (e.1.1,e.2.2) (e.2.1,e.1.2) with h|h <;>
      rw [h] <;> dsimp [color] <;> omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem opposite_is_diagonal :
    ∀ {e : Edge} (_diag : isDiag e = true), isDiag (oppDiag e) = true := by
  exact fun {e : Edge} (diag : isDiag e = true) => by
    rw [oppDiag,diag_mk]
    simp only [isDiag,Bool.and_eq_true,bne_iff_ne] at diag ⊢
    exact ⟨diag.1,diag.2.symm⟩


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem free_eq_added :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile
  have raw_unit : ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (_h : e ∈ rawCandidates S), UnitEdge e := @_R1.raw_unit
  have diag_source_color : ∀ {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_he : e ∈ freeCandidates S) (_hd : isDiag e = true), color e.1 = c := @_R1.diag_source_color
  have opposite_changes_color : ∀ {e : Edge} (_unit : UnitEdge e) (_diag : isDiag e = true), color (oppDiag e).1 ≠ color e.1 := @_R1.opposite_changes_color
  exact fun {S old : Finset Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c) => by
    ext e
    constructor
    · exact fun h => (Finset.mem_filter.mp h).1
    intro he
    refine Finset.mem_filter.mpr ⟨he,?_⟩
    rintro ⟨hd,hcross⟩
    have hu := raw_unit inv.2.2 (Finset.mem_filter.mp he).1
    have hc := diag_source_color inv age prof he hd
    have hc' := diag_source_color inv age prof hcross (opposite_is_diagonal hd)
    exact opposite_changes_color hu hd (hc'.trans hc.symm)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem next_profile :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), Profile (step1 S) S (!t) (nextColor t c) := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile nextColor
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @_R1.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @_R1.free_origin
  exact fun {S old : Finset Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c) => by
    intro p hp q hq
    obtain ⟨e,he,hpq⟩ := (neighbor_iff _ _ _).1 hq
    rcases Finset.mem_union.mp he with he|he
    · exact False.elim (hp ((vertex_iff _ _).2 ⟨q,(neighbor_iff _ _ _).2 ⟨e,he,hpq⟩⟩))
    have hfree := (Finset.mem_filter.mp he).1
    obtain ⟨v,hv⟩ := exists_proposes (added_raw he)
    obtain ⟨z,rfl,hv,ht,_,hz⟩ := free_origin inv age prof hv hfree
    rcases mk_cases v z with hh|hh <;> rw [hh] at hpq <;>
      rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first
      | exact False.elim (hp hv)
      | exact ⟨(congrArg isDiag (mk_swap _ _)).trans ht,hz⟩


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem fresh_step :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step1 S) S := by
  intro Proposes AllFreeFresh
  have raw_of_proposes : ∀ {S v e} (_h : Proposes S v e), e ∈ rawCandidates S := @_R1.raw_of_proposes
  exact fun {S : Finset Edge} (accepted : addedEdges S = freeCandidates S) => by
    intro v e proposal free old
    have inStep : S ⊆ step1 S := Finset.subset_union_left
    have inclusion : neighbors S v ⊆ neighbors (step1 S) v := by
      intro u hu
      obtain ⟨f, hf, ends⟩ := (neighbor_iff S v u).1 hu
      exact (neighbor_iff (step1 S) v u).2 ⟨f, inStep hf, ends⟩
    have positive := Finset.card_pos.mpr ((vertex_iff S v).1 old)
    have eqNeighbors : neighbors S v = neighbors (step1 S) v :=
      Finset.eq_of_subset_of_card_le inclusion (proposal.1 ▸ positive)
    have earlier : Proposes S v e := by
      unfold Proposes at proposal ⊢
      rwa [eqNeighbors]
    obtain ⟨_, absent, clear⟩ := Finset.mem_filter.mp free
    have wasFree : e ∈ freeCandidates S := by
      exact Finset.mem_filter.mpr ⟨raw_of_proposes earlier, fun h => absent (inStep h),
        fun h => clear ⟨h.1, inStep h.2⟩⟩
    exact absent (Finset.mem_union_right S (show e ∈ addedEdges S by rwa [accepted]))


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem seed_profile :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    Profile (structureAt 2) (structureAt 1) true 1 := by
  intro color Profile
  exact by
    have check : ∀ v ∈ vertices (structureAt 2) \ vertices (structureAt 1),
        ∀ u ∈ neighbors (structureAt 2) v,
          isDiag (mkEdge v u) = true ∧ color v = 1 := by decide +kernel
    intro v fresh u hu
    have seen := (vertex_iff (structureAt 2) v).2 ⟨u, hu⟩
    exact check v (Finset.mem_sdiff.mpr ⟨seen, fresh⟩) u hu


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem next_orientation :
    ∀ (n : ℕ), Bool.not (decide (n % 2 = 0)) = decide ((n + 1) % 2 = 0) := by
  exact fun (n : ℕ) => by
    by_cases he : n % 2 = 0
    · have ho : (n + 1) % 2 ≠ 0 := by omega
      simp [he, ho]
    · have ho : (n + 1) % 2 = 0 := by omega
      simp [he, ho]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem next_color_formula :
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ (n : ℕ), nextColor (decide (n % 2 = 0)) ((((n + 1) / 2 : ℕ) : ℤ) % 2) =
          ((((n + 2) / 2 : ℕ) : ℤ) % 2) := by
  intro nextColor
  exact fun (n : ℕ) => by
    by_cases he : n % 2 = 0
    · simp only [nextColor, he, decide_true, if_true]
      omega
    · simp only [nextColor, he, decide_false, Bool.false_eq_true, if_false]
      omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem stages_from_two :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
        Profile (structureAt (k + 2)) (structureAt (k + 1))
          (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := by
  intro color Proposes AllFreeFresh Profile
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @_R1.free_eq_added
  have next_profile : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), Profile (step1 S) S (!t) (nextColor t c) := @_R1.next_profile
  have fresh_step : ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step1 S) S := @_R1.fresh_step
  have seed_profile : Profile (structureAt 2) (structureAt 1) true 1 := @_R1.seed_profile
  have next_color_formula : ∀ (n : ℕ), nextColor (decide (n % 2 = 0)) ((((n + 1) / 2 : ℕ) : ℤ) % 2) =
        ((((n + 2) / 2 : ℕ) : ℤ) % 2) := @_R1.next_color_formula
  exact fun (k : ℕ) => by
    induction k with
    | zero =>
      exact ⟨fresh_step (S := structureAt 1) (by decide +kernel), seed_profile⟩
    | succ k ih =>
      have inv := structure_invariants (k + 2)
      have profile := next_profile inv ih.1 ih.2
      rw [next_orientation, next_color_formula] at profile
      exact ⟨fresh_step (free_eq_added inv ih.1 ih.2), profile⟩


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem stage_age :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := by
  intro Proposes AllFreeFresh
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have stages_from_two : ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
      Profile (structureAt (k + 2)) (structureAt (k + 1))
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @_R1.stages_from_two
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (stages_from_two k).1


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem stage_profile :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
          ((((n + 1) / 2 : ℕ) : ℤ) % 2) := by
  intro color Profile
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  have stages_from_two : ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
      Profile (structureAt (k + 2)) (structureAt (k + 1))
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @_R1.stages_from_two
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (stages_from_two k).2


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem no_same_stage_cross :
    ∀ (n : ℕ), addedEdges (structureAt n) = freeCandidates (structureAt n) := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @_R1.free_eq_added
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @_R1.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @_R1.stage_profile
  exact fun (n : ℕ) => by
    rcases n with _ | _ | n
    · decide +kernel
    · decide +kernel
    · exact free_eq_added (structure_invariants _) (stage_age _ (by omega)) (stage_profile _ (by omega))


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem mem_freshLeaves :
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := by
  intro freshLeaves
  exact fun {S old : Finset Edge} {v : Point} => by
    simp [freshLeaves, and_assoc]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem vertex_rot :
    let rot (p : Point) : Point := (-p.2, p.1)
    ∀ (n : ℕ) (v : Point), rot v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := by
  intro rot
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @_R1.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  exact fun (n : ℕ) (v : Point) => by
    rw [vertex_iff,vertex_iff,neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1]
    exact Finset.image_nonempty


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem vertex_mirror :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (n : ℕ) (v : Point), mirror true v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := by
  intro mirror
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
    ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @_R1.neighbors_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @_R1.stage_reflection
  exact fun (n : ℕ) (v : Point) => by
    rw [vertex_iff,vertex_iff,neighbors_mirror (b := true) (stage_reflection true n) (structure_invariants n).2.1 v]
    exact Finset.image_nonempty


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem fresh_rot :
    let rot (p : Point) : Point := (-p.2, p.1)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ (n : ℕ) {v : Point}
        (_hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))), rot v ∈ freshLeaves (structureAt n) (structureAt (n-1)) := by
  intro rot freshLeaves
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have rot_inj : Function.Injective rot := @_R1.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @_R1.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @_R1.mem_freshLeaves
  have vertex_rot : ∀ (n : ℕ) (v : Point), rot v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := @_R1.vertex_rot
  exact fun (n : ℕ) {v : Point}
      (hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))) => by
    obtain ⟨hv,old,degree⟩ := mem_freshLeaves.mp hv
    refine mem_freshLeaves.mpr ⟨(vertex_rot n v).mpr hv,fun h => old ((vertex_rot _ v).mp h),?_⟩
    rw [neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1,
      Finset.card_image_of_injective _ rot_inj, degree]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem fresh_mirror :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ (n : ℕ) {v : Point}
        (_hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))), mirror true v ∈ freshLeaves (structureAt n) (structureAt (n-1)) := by
  intro mirror freshLeaves
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
    ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @_R1.mirror_twice
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @_R1.neighbors_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @_R1.stage_reflection
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @_R1.mem_freshLeaves
  have vertex_mirror : ∀ (n : ℕ) (v : Point), mirror true v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := @_R1.vertex_mirror
  exact fun (n : ℕ) {v : Point}
      (hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))) => by
    obtain ⟨hv,old,degree⟩ := mem_freshLeaves.mp hv
    refine mem_freshLeaves.mpr ⟨(vertex_mirror n v).mpr hv,fun h => old ((vertex_mirror _ v).mp h),?_⟩
    rw [neighbors_mirror (b := true) (stage_reflection true n) (structure_invariants n).2.1 v,
      Finset.card_image_of_injective _ (Function.LeftInverse.injective (mirror_twice true)), degree]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem birth_neighbor_iff :
    let obstructed (S : Finset Edge) (e : Edge) : Prop :=
      isDiag e = true ∧ oppDiag e ∈ S
    ∀ {m : ℕ} (_hm : 1 ≤ m) {w : Point} (_absent : w ∉ vertices (structureAt m))
        (u : Point), u ∈ neighbors (structureAt (m+1)) w ↔
        mkEdge w u ∈ rawCandidates (structureAt m) ∧ ¬obstructed (structureAt m) (mkEdge w u) := by
  intro obstructed
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  exact fun {m : ℕ} (hm : 1 ≤ m) {w : Point} (absent : w ∉ vertices (structureAt m))
      (u : Point) => by
    have ne : mkEdge w u ∉ structureAt m := by rw [mk_swap]; exact edge_absent absent
    rw [neighbor_mk (structure_invariants _).2.1, structure_next hm, Finset.mem_union,
      or_iff_right ne, no_same_stage_cross]
    simp [freeCandidates,obstructed,ne]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem slantHeight_succ :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := by
  intro slantHeight
  exact fun (n : ℕ) => by
    unfold slantHeight
    push_cast
    split <;> omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem slantHeight_lt_succ :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ (n : ℕ), slantHeight n < slantHeight (n + 1) := by
  intro slantHeight
  have slantHeight_succ : ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := @_R1.slantHeight_succ
  exact fun (n : ℕ) => by
    rw [slantHeight_succ]
    split <;> omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem inherited :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let SlantAt (n : ℕ) (v u : Point) : Prop :=
      v.1 + v.2 ≤ slantHeight n ∧
        (v.1 + v.2 = slantHeight n →
          if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
          else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
    ∀ {n : ℕ} {v u : Point} (_below : v.1 + v.2 ≤ slantHeight n), SlantAt (n + 1) v u := by
  intro slantHeight SlantAt
  have slantHeight_lt_succ : ∀ (n : ℕ), slantHeight n < slantHeight (n + 1) := @_R1.slantHeight_lt_succ
  exact fun {n : ℕ} {v u : Point} (below : v.1 + v.2 ≤ slantHeight n) => by
    have strict := below.trans_lt (slantHeight_lt_succ n)
    exact ⟨strict.le, fun e => (strict.ne e).elim⟩


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem moving :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let SlantAt (n : ℕ) (v u : Point) : Prop :=
      v.1 + v.2 ≤ slantHeight n ∧
        (v.1 + v.2 = slantHeight n →
          if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
          else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
    ∀ {n : ℕ} {v b : Point} (_below : v.1 + v.2 ≤ slantHeight n)
        (_dx : b.1 ≤ 1) (_dy : b.2 ≤ 1) (_axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0), SlantAt (n + 1) (v.1 + b.1, v.2 + b.2) v := by
  intro slantHeight SlantAt
  have slantHeight_succ : ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := @_R1.slantHeight_succ
  exact fun {n : ℕ} {v b : Point} (below : v.1 + v.2 ≤ slantHeight n)
      (dx : b.1 ≤ 1) (dy : b.2 ≤ 1) (axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0) => by
    unfold SlantAt
    rw [slantHeight_succ]
    by_cases even : n % 2 = 0
    · have odd : (n + 1) % 2 ≠ 0 := by omega
      simp only [even, odd, if_pos, if_false, add_sub_cancel_left]
      rcases axis even with h | h <;> omega
    · have even' : (n + 1) % 2 = 0 := by omega
      simp only [even, even', if_true, if_false, add_sub_cancel_left]
      omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem even_axes :
    ∀ {n : ℕ} (_positive : 0 < n) (_even : n % 2 = 0)
        {v u b : Point} (_hu : u ∈ neighbors (structureAt n) v)
        (_leaf : (neighbors (structureAt n) v).card = 1)
        (_dir : b ∈ branchDirs (v.1-u.1, v.2-u.2))
        (_added : mkEdge v (v.1+b.1, v.2+b.2) ∈ addedEdges (structureAt n)), b.1 = 0 ∨ b.2 = 0 := by
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @_R1.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @_R1.stage_profile
  exact fun {n : ℕ} (positive : 0 < n) (even : n % 2 = 0)
      {v u b : Point} (hu : u ∈ neighbors (structureAt n) v)
      (leaf : (neighbors (structureAt n) v).card = 1)
      (dir : b ∈ branchDirs (v.1-u.1, v.2-u.2))
      (added : mkEdge v (v.1+b.1, v.2+b.2) ∈ addedEdges (structureAt n)) => by
    have hn : 2 ≤ n := by omega
    have fresh := stage_age n hn v _ ⟨leaf, u, hu, b, dir, rfl⟩ (Finset.mem_filter.mp added).1
    have orientation := (stage_profile n hn v fresh u hu).1
    rw [diag_mk] at orientation
    simp only [even, decide_true, Bool.and_eq_true, bne_iff_ne] at orientation
    have nx : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr orientation.1
    have ny : v.2 - u.2 ≠ 0 := sub_ne_zero.mpr orientation.2
    simp [branchDirs, nx, ny] at dir
    rcases dir with rfl | rfl <;> simp


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem slant_at :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let SlantAt (n : ℕ) (v u : Point) : Prop :=
      v.1 + v.2 ≤ slantHeight n ∧
        (v.1 + v.2 = slantHeight n →
          if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
          else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
    ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := by
  intro slantHeight SlantAt
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @_R1.unit_neighbor
  have inherited : ∀ {n : ℕ} {v u : Point} (_below : v.1 + v.2 ≤ slantHeight n), SlantAt (n + 1) v u := @_R1.inherited
  have moving : ∀ {n : ℕ} {v b : Point} (_below : v.1 + v.2 ≤ slantHeight n)
      (_dx : b.1 ≤ 1) (_dy : b.2 ≤ 1) (_axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0), SlantAt (n + 1) (v.1 + b.1, v.2 + b.2) v := @_R1.moving
  exact fun (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · simp [structureAt, neighbors]
      rcases n with _ | n
      · intro v u hu
        obtain ⟨e, he, ends⟩ := (neighbor_iff _ _ _).1 hu
        change e ∈ initialCross at he; simp only [initialCross, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold SlantAt slantHeight <;> decide
      · let t := n + 1
        have old := ih t (by dsimp [t]; omega)
        intro p q hp
        obtain ⟨e, he, ends⟩ := (neighbor_iff _ _ _).1 hp
        change e ∈ structureAt t ∪ addedEdges (structureAt t) at he
        rcases Finset.mem_union.mp he with he | he
        · exact inherited (old p q ((neighbor_iff _ _ _).2 ⟨e, he, ends⟩)).1
        · obtain ⟨v, _, leaf, u, hu, b, dir, rfl⟩ := (raw_witness _ _).1 (added_raw he)
          have start := (old v u hu).1
          have bd := direction_bounds (unit_neighbor (structure_invariants t).2.2 hu) dir
          let z : Point := (v.1+b.1, v.2+b.2)
          have hz : SlantAt (t+1) z v :=
            moving start bd.2.1 bd.2.2.2 (fun even => even_axes (by dsimp [t]; omega) even hu leaf dir he)
          have hv : SlantAt (t+1) v z := inherited start
          rcases mk_cases v z with eq | eq <;>
            change (mkEdge v z).1 = p ∧ (mkEdge v z).2 = q ∨ (mkEdge v z).1 = q ∧ (mkEdge v z).2 = p at ends <;>
            rw [eq] at ends <;> rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact hz | exact hv


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem slant_vertex_bound :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := by
  intro slantHeight
  let SlantAt (n : ℕ) (v u : Point) : Prop :=
    v.1 + v.2 ≤ slantHeight n ∧
      (v.1 + v.2 = slantHeight n →
        if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
        else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
  have slant_at : ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := @_R1.slant_at
  exact fun {n : ℕ} {v : Point} (hv : v ∈ vertices (structureAt n)) => by
    obtain ⟨u, hu⟩ := (vertex_iff _ _).1 hv
    exact (slant_at n v u hu).1


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem slant_neighbor_shape :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ {n : ℕ} {v u : Point}
        (_hu : u ∈ neighbors (structureAt n) v) (_hv : v.1 + v.2 = slantHeight n), if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
        else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := by
  intro slantHeight
  let SlantAt (n : ℕ) (v u : Point) : Prop :=
    v.1 + v.2 ≤ slantHeight n ∧
      (v.1 + v.2 = slantHeight n →
        if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
        else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
  have slant_at : ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := @_R1.slant_at
  exact fun {n : ℕ} {v u : Point}
      (hu : u ∈ neighbors (structureAt n) v) (hv : v.1 + v.2 = slantHeight n) => (slant_at n v u hu).2 hv


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem slant_point_sum :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := by
  intro slantPoint slantHeight
  exact fun (n : ℕ) (i : ℤ) => by
    simp only [slantPoint,slantHeight]
    omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem next_absent :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := by
  intro slantPoint
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have slant_vertex_bound : ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := @_R1.slant_vertex_bound
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @_R1.slant_point_sum
  exact fun (n : ℕ) (j : ℤ) => by
    intro hp
    have hh := slant_vertex_bound hp
    rw [slant_point_sum] at hh
    dsimp [slantHeight] at hh
    omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem outward_step :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    ∀ {n : ℕ} {i j : ℤ} {u : Point}
        (_hu : u ∈ neighbors (structureAt n) (slantPoint n i))
        (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), ((slantPoint (n+1) j).1-(slantPoint n i).1,(slantPoint (n+1) j).2-(slantPoint n i).2)
          ∈ branchDirs ((slantPoint n i).1-u.1,(slantPoint n i).2-u.2) := by
  intro slantPoint
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have slant_neighbor_shape : ∀ {n : ℕ} {v u : Point}
      (_hu : u ∈ neighbors (structureAt n) v) (_hv : v.1 + v.2 = slantHeight n), if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
      else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := @_R1.slant_neighbor_shape
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @_R1.slant_point_sum
  exact fun {n : ℕ} {i j : ℤ} {u : Point}
      (hu : u ∈ neighbors (structureAt n) (slantPoint n i))
      (hij : if n%2=0 then j=i ∨ j=i+1 else j=i) => by
    have h := slant_neighbor_shape hu (slant_point_sum n i)
    by_cases ev : n%2=0
    · simp only [ev,if_true] at h hij
      rw [h.1,h.2]
      simp only [branchDirs,one_ne_zero,if_false,List.mem_cons,List.not_mem_nil,or_false,
        Prod.mk.injEq,slantPoint,Nat.cast_add,Nat.cast_one]
      omega
    · simp only [ev,if_false] at h hij
      rcases h with h|h <;> rw [h.1,h.2] <;>
        simp only [branchDirs,one_ne_zero,if_false,if_true,List.mem_cons,List.not_mem_nil,or_false,
          Prod.mk.injEq,slantPoint,Nat.cast_add,Nat.cast_one] <;> omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem slant_added :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ {n : ℕ} {i j : ℤ} (_leaf : SlantLeaf n i)
        (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), mkEdge (slantPoint n i) (slantPoint (n+1) j) ∈ addedEdges (structureAt n) := by
  intro slantPoint SlantLeaf
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have slant_vertex_bound : ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := @_R1.slant_vertex_bound
  have next_absent : ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := @_R1.next_absent
  have outward_step : ∀ {n : ℕ} {i j : ℤ} {u : Point}
      (_hu : u ∈ neighbors (structureAt n) (slantPoint n i))
      (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), ((slantPoint (n+1) j).1-(slantPoint n i).1,(slantPoint (n+1) j).2-(slantPoint n i).2)
        ∈ branchDirs ((slantPoint n i).1-u.1,(slantPoint n i).2-u.2) := @_R1.outward_step
  exact fun {n : ℕ} {i j : ℤ} (leaf : SlantLeaf n i)
      (hij : if n%2=0 then j=i ∨ j=i+1 else j=i) => by
    obtain ⟨u, unique⟩ := Finset.card_eq_one.mp leaf
    have hu : u ∈ neighbors (structureAt n) (slantPoint n i) := by simp [unique]
    let s := slantPoint n i
    let t := slantPoint (n+1) j
    have hs : s ∈ vertices (structureAt n) := (vertex_iff _ _).2 ⟨u,hu⟩
    have hraw : mkEdge s t ∈ rawCandidates (structureAt n) := by
      refine (raw_witness _ _).2 ⟨s,hs,leaf,u,hu,_,outward_step hu hij,?_⟩
      simp [s,t]
    rw [no_same_stage_cross]
    refine Finset.mem_filter.mpr ⟨hraw,edge_absent (next_absent n j),?_⟩
    rintro ⟨hd,hx⟩
    change oppDiag (mkEdge s t) ∈ _ at hx
    rw [opp_mk] at hx
    apply edge_absent (p := (s.1,t.2)) (q := (t.1,s.2)) _ hx
    intro hv
    have bound := slant_vertex_bound hv
    simp only [diag_mk,Bool.and_eq_true,bne_iff_ne] at hd
    dsimp [s,t,slantPoint,slantHeight] at hd bound
    split at hij <;> omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem slant_neighbors :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ {n : ℕ} (_hn : 1 ≤ n) (j : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔
          ∃ i : ℤ, v=slantPoint n i ∧ SlantLeaf n i ∧
            (if n%2=0 then j=i ∨ j=i+1 else j=i) := by
  intro slantPoint SlantLeaf
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  have slant_neighbor_shape : ∀ {n : ℕ} {v u : Point}
      (_hu : u ∈ neighbors (structureAt n) v) (_hv : v.1 + v.2 = slantHeight n), if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
      else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := @_R1.slant_neighbor_shape
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @_R1.slant_point_sum
  have next_absent : ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := @_R1.next_absent
  have slant_added : ∀ {n : ℕ} {i j : ℤ} (_leaf : SlantLeaf n i)
      (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), mkEdge (slantPoint n i) (slantPoint (n+1) j) ∈ addedEdges (structureAt n) := @_R1.slant_added
  exact fun {n : ℕ} (hn : 1 ≤ n) (j : ℤ) (v : Point) => by
    constructor
    · intro hv
      have shape := slant_neighbor_shape hv (slant_point_sum (n+1) j)
      let i := v.1-(n:ℤ)/2
      have pos : v = slantPoint n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i) := by
        dsimp [slantPoint] at shape
        dsimp [i,slantPoint]
        simp only [Prod.ext_iff]
        split at shape <;> split <;> omega
      refine ⟨i,pos.1,?_,pos.2⟩
      have he := (neighbor_mk (structure_invariants _).2.1 _ _).1 hv
      rw [mk_swap, structure_next hn] at he
      rcases Finset.mem_union.mp he with ho|ha
      · exact False.elim (edge_absent (next_absent n j) ho)
      obtain ⟨w,hw,hdeg,u,hu,b,hb,eq⟩ := (raw_witness _ _).1 (added_raw ha)
      rcases in_mk_edge eq with ⟨h,_⟩|⟨h,_⟩
      · simpa [SlantLeaf,h,pos.1] using hdeg
      · exact False.elim (next_absent n j (h ▸ hw))
    · rintro ⟨i,rfl,hl,hij⟩
      apply (neighbor_mk (structure_invariants _).2.1 _ _).2
      rw [mk_swap,structure_next hn]
      exact Finset.mem_union_right _ (slant_added hl hij)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem slantLeaf_next :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
        v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
    ∀ {n : ℕ} (_law : SlantNeighborLaw n) (j : ℤ), SlantLeaf (n+1) j ↔
          (if n%2=0 then Xor (SlantLeaf n (j-1)) (SlantLeaf n j) else SlantLeaf n j) := by
  intro slantPoint SlantLeaf SlantNeighborLaw
  exact fun {n : ℕ} (law : SlantNeighborLaw n) (j : ℤ) => by
    classical
    let N := neighbors (structureAt (n+1)) (slantPoint (n+1) j)
    change N.card = 1 ↔ _
    by_cases he : n%2=0
    · rw [if_pos he]
      let a := slantPoint n (j-1)
      let b := slantPoint n j
      have distinct : a ≠ b := by
        intro h
        have eq := congrArg Prod.snd h
        dsimp [a,b,slantPoint] at eq
        omega
      have mem (v : Point) : v ∈ N ↔
          (v = a ∧ SlantLeaf n (j-1)) ∨ (v = b ∧ SlantLeaf n j) := by
        rw [show (v ∈ N) ↔ _ from law j v]
        simp only [he, if_true]
        constructor
        · rintro ⟨i,rfl,l,h|h⟩
          · subst j
            exact Or.inr ⟨rfl,l⟩
          · have eq : i=j-1 := by omega
            exact Or.inl ⟨by rw [eq],eq ▸ l⟩
        · rintro (⟨rfl,l⟩|⟨rfl,l⟩)
          · exact ⟨j-1,rfl,l,Or.inr (by omega)⟩
          · exact ⟨j,rfl,l,Or.inl rfl⟩
      have e : N = (if SlantLeaf n (j-1) then {a} else ∅) ∪ (if SlantLeaf n j then {b} else ∅) := by
        ext v
        by_cases l : SlantLeaf n (j-1) <;> by_cases r : SlantLeaf n j <;> simp [mem,l,r]
      rw [e]
      by_cases l : SlantLeaf n (j-1) <;> by_cases r : SlantLeaf n j <;> simp [Xor,l,r,distinct]
    · rw [if_neg he]
      have mem (v : Point) : v ∈ N ↔ v = slantPoint n j ∧ SlantLeaf n j := by
        rw [show (v ∈ N) ↔ _ from law j v]
        simp [he]
      by_cases l : SlantLeaf n j
      · have e : N = {slantPoint n j} := by ext v; simp [mem,l]
        simp [e,l]
      · have e : N = ∅ := by ext v; simp [mem,l]
        simp [e,l]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem slantLeaf_one :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ (i : ℤ), SlantLeaf 1 i ↔ i=0 ∨ i=1 := by
  intro slantPoint SlantLeaf
  exact fun (i : ℤ) => by
    have vertices_one : vertices (structureAt 1) =
        {((0,0) : Point), (1,0), (-1,0), (0,1), (0,-1)} := by decide +kernel
    constructor
    · intro h
      have leaf : (neighbors (structureAt 1) (slantPoint 1 i)).card = 1 := h
      have seen : (neighbors (structureAt 1) (slantPoint 1 i)).Nonempty := Finset.card_pos.mp (by omega)
      have mem := (vertex_iff _ _).mpr seen
      rw [vertices_one] at mem
      simp [slantPoint] at mem
      omega
    · rintro (rfl|rfl) <;> unfold SlantLeaf <;> decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem slantLeaf_iff_bit :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
        v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
    ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ i : ℤ, SlantLeaf n i ↔ bit ((n+1)/2) (2*i-(((n+1)/2:ℕ):ℤ)) ≠ 0 := by
  intro bit slantPoint SlantLeaf SlantNeighborLaw
  have bit_at_power : ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := @_R1.bit_at_power
  have bit_succ_ne_zero : ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
        (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := @_R1.bit_succ_ne_zero
  have slantLeaf_next : ∀ {n : ℕ} (_law : SlantNeighborLaw n) (j : ℤ), SlantLeaf (n+1) j ↔
        (if n%2=0 then Xor (SlantLeaf n (j-1)) (SlantLeaf n j) else SlantLeaf n j) := @_R1.slantLeaf_next
  have slantLeaf_one : ∀ (i : ℤ), SlantLeaf 1 i ↔ i=0 ∨ i=1 := @_R1.slantLeaf_one
  exact fun (laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {n : ℕ} (hn : 1 ≤ n) => by
    induction n,hn using Nat.le_induction with
    | base =>
      intro i
      have row := bit_at_power 0 (2*i-1)
      simp only [pow_zero] at row
      change SlantLeaf 1 i ↔ bit 1 (2*i-1) ≠ 0
      rw [slantLeaf_one,row]
      split_ifs <;> simp <;> omega
    | succ n hn ih =>
      intro i
      rw [slantLeaf_next (laws n hn)]
      by_cases he : n%2=0
      · rw [if_pos he,show (n+1+1)/2=(n+1)/2+1 by omega, bit_succ_ne_zero]
        simp only [Nat.cast_add, Nat.cast_one]
        have plus : 2*i-((((n+1)/2:ℕ):ℤ)+1)-1 = 2*(i-1)-(((n+1)/2:ℕ):ℤ) := by ring
        have minus : 2*i-((((n+1)/2:ℕ):ℤ)+1)+1 = 2*i-(((n+1)/2:ℕ):ℤ) := by ring
        rw [plus,minus]
        simp only [Xor,ih,not_not]
        tauto
      · rw [if_neg he,show (n+1+1)/2=(n+1)/2 by omega,ih]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem slantLeaf_dyadic :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
        v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
    ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {k : ℕ} (_hk : 1 ≤ k) (i : ℤ), SlantLeaf (2^k) i ↔ i=0 ∨ i=(2:ℤ)^(k-1) := by
  intro slantPoint SlantLeaf SlantNeighborLaw
  let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
  have bit_at_power : ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := @_R1.bit_at_power
  have slantLeaf_iff_bit : ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ i : ℤ, SlantLeaf n i ↔ bit ((n+1)/2) (2*i-(((n+1)/2:ℕ):ℤ)) ≠ 0 := @_R1.slantLeaf_iff_bit
  exact fun (laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {k : ℕ} (hk : 1 ≤ k) (i : ℤ) => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have pos : 1 ≤ (2:ℕ)^(j+1) := Nat.one_le_pow _ _ (by decide)
    have time : ((2:ℕ)^(j+1)+1)/2 = 2^j := by rw [pow_succ]; omega
    rw [slantLeaf_iff_bit laws pos, time, bit_at_power]
    push_cast
    change (if 2*i-(2:ℤ)^j = -(2:ℤ)^j ∨ 2*i-(2:ℤ)^j = (2:ℤ)^j then (1:ZMod 2) else 0) ≠ 0 ↔ _
    split_ifs <;> simp <;> omega


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem slant_face_dyadic :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ {k : ℕ} (_hk : 1 ≤ k) (i : ℤ), SlantLeaf (2^k) i ↔ i=0 ∨ i=(2:ℤ)^(k-1) := by
  intro slantPoint SlantLeaf
  let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
    v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
      v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
  have slant_neighbors : ∀ {n : ℕ} (_hn : 1 ≤ n) (j : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔
        ∃ i : ℤ, v=slantPoint n i ∧ SlantLeaf n i ∧
          (if n%2=0 then j=i ∨ j=i+1 else j=i) := @_R1.slant_neighbors
  have slantLeaf_dyadic : ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {k : ℕ} (_hk : 1 ≤ k) (i : ℤ), SlantLeaf (2^k) i ↔ i=0 ∨ i=(2:ℤ)^(k-1) := @_R1.slantLeaf_dyadic
  exact fun {k : ℕ} (hk : 1 ≤ k) (i : ℤ) => slantLeaf_dyadic (fun _ hn => slant_neighbors hn) hk i


private theorem transpose_new :
    ∀ {n : ℕ} {p q : Point} (_he : mkEdge p q ∈ addedEdges (structureAt n)), mkEdge p.swap q.swap ∈ addedEdges (structureAt n) := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
    ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let mirror : Bool → Point → Point := fun
    | true, p => (p.1,-p.2)
    | false, p => (-p.1,p.2)
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @_R1.turn_mk
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @_R1.added_invariants
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_R1.structure_invariants
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @_R1.mirrored_mk
  have added_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := @_R1.added_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @_R1.stage_reflection
  exact fun {n : ℕ} {p q : Point} (he : mkEdge p q ∈ addedEdges (structureAt n)) => by
    have hm : mirrored true (mkEdge p q) ∈ addedEdges (structureAt n) :=
      added_mirror (b := true) (stage_reflection true n) (structure_invariants n).2.1 _ he
    have hm' := (congrArg (fun e : Edge => e ∈ addedEdges (structureAt n))
      (mirrored_mk true p q)).mp hm
    have ht : turn (mkEdge (mirror true p) (mirror true q)) ∈ addedEdges (structureAt n) :=
      (added_invariants (structure_invariants n)).1 _ hm'
    have ht' := (congrArg (fun e : Edge => e ∈ addedEdges (structureAt n))
      (turn_mk (mirror true p) (mirror true q))).mp ht
    simpa [rot,mirror,Prod.swap] using ht'

end _R1

theorem mk_cases :
    ∀ (p q : Point), mkEdge p q = (p,q) ∨ mkEdge p q = (q,p) :=
  @_R1.mk_cases

theorem mk_swap :
    ∀ (p q : Point), mkEdge q p = mkEdge p q :=
  @_R1.mk_swap

theorem canon_mk :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ (p q : Point), Canonical (mkEdge p q) :=
  @_R1.canon_mk

theorem turn_mk :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) :=
  @_R1.turn_mk

theorem mem_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S :=
  @_R1.mem_turn

theorem diag_mk :
    ∀ (p q : Point), isDiag (mkEdge p q) = (p.1 != q.1 && p.2 != q.2) :=
  @_R1.diag_mk

theorem opp_mk :
    ∀ (p q : Point), oppDiag (mkEdge p q) = mkEdge (p.1,q.2) (q.1,p.2) :=
  @_R1.opp_mk

theorem neighbor_iff :
    ∀ (S : Finset Edge) (v u : Point), u ∈ neighbors S v ↔ ∃ e ∈ S,
          (e.1 = v ∧ e.2 = u) ∨ (e.1 = u ∧ e.2 = v) :=
  @_R1.neighbor_iff

theorem neighbor_mk :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S :=
  @_R1.neighbor_mk

theorem neighbors_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
        (v : Point), neighbors S (rot v) = (neighbors S v).image rot :=
  @_R1.neighbors_turn

theorem vertex_iff :
    ∀ (S : Finset Edge) (v : Point), v ∈ (fun S : Finset Edge => S.biUnion fun e => {e.1, e.2}) S ↔ ∃ u, u ∈ neighbors S v :=
  @_R1.vertex_iff

theorem raw_witness :
    ∀ (S : Finset Edge) (e : Edge), e ∈ (OMA.S_oeis_a194697.rawCandidates (fun _ => true)) S ↔
        ∃ v ∈ (fun S : Finset Edge => S.biUnion fun e => {e.1, e.2}) S, (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e :=
  @_R1.raw_witness

theorem structure_invariants :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    ∀ (n : ℕ), Invariants ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) :=
  @_R1.structure_invariants

theorem mirrored_mk :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) :=
  @_R1.mirrored_mk

theorem mem_mirrored :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S :=
  @_R1.mem_mirrored

theorem neighbors_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) :=
  @_R1.neighbors_mirror

theorem stage_reflection :
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) :=
  @_R1.stage_reflection

theorem in_mk_edge :
    ∀ {p q t u : Point} (_h : mkEdge p q = mkEdge t u), (p = t ∧ q = u) ∨ (p = u ∧ q = t) :=
  @_R1.in_mk_edge

theorem unit_neighbor :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
        {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 :=
  @_R1.unit_neighbor

theorem direction_bounds :
    ∀ {v u b : Point}
        (_lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1)
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), -1 ≤ b.1 ∧ b.1 ≤ 1 ∧ -1 ≤ b.2 ∧ b.2 ≤ 1 :=
  @_R1.direction_bounds

theorem bounds_at :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let FrontBound (n : ℕ) (p q : Point) : Prop :=
      p.1 ≤ n ∧ (p.1 = n →
        p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
        (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
        (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
    ∀ (n : ℕ), ∀ p q, q ∈ neighbors ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) p → FrontBound n p q :=
  @_R1.bounds_at

theorem vertex_bound :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    ∀ {p : Point} {n : ℕ} (_hp : p ∈ (fun S : Finset Edge => S.biUnion fun e => {e.1, e.2}) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) :=
  @_R1.vertex_bound

theorem tip_neighbors :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ (fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n), neighbors ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) (frontPoint n) = {frontPrev n} :=
  @_R1.tip_neighbors

theorem peak_link :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ (n : ℕ) (_hn : 1 ≤ n), mkEdge (frontPoint n) (frontPrev n) ∈ (fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n :=
  @_R1.peak_link

theorem structure_next :
    ∀ {n : ℕ} (_hn : 1 ≤ n), (fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) (n+1) = (fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n ∪ (OMA.S_oeis_a194697.addedEdges (fun _ => true)) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) :=
  @_R1.structure_next

theorem outgoing_column_added :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) ((n:ℤ),y)).card = 1
    ∀ {n : ℕ} {z y : ℤ} (_leaf : ColumnLeaf n z)
        (_step : if n%2=0 then y=z else y=z-1 ∨ y=z+1), mkEdge ((n:ℤ),z) ((n:ℤ)+1,y) ∈ (OMA.S_oeis_a194697.addedEdges (fun _ => true)) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) :=
  @_R1.outgoing_column_added

theorem column_neighbors :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) ((n:ℤ),y)).card = 1
    ∀ {n : ℕ} (_hn : 1 ≤ n) (y : ℤ) (v : Point), v ∈ neighbors ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v=((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n%2=0 then y=z else y=z-1 ∨ y=z+1) :=
  @_R1.column_neighbors

theorem power_step :
    ∀ (f : ℕ → ℤ → ZMod 2)
        (_step : ∀ t y, f (t+1) y = f t (y-1)+f t (y+1))
        (j t : ℕ) (y : ℤ), f (t+2^j) y = f t (y-(2:ℤ)^j)+f t (y+(2:ℤ)^j) :=
  @_R1.power_step

theorem columnLeaf_iff_bit :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) ((n:ℤ),y)).card = 1
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ y : ℤ, ColumnLeaf n y ↔ bit (n/2) y ≠ 0 :=
  @_R1.columnLeaf_iff_bit

theorem raw_of_proposes :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    ∀ {S v e} (_h : Proposes S v e), e ∈ (OMA.S_oeis_a194697.rawCandidates (fun _ => true)) S :=
  @_R1.raw_of_proposes

theorem exists_proposes :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    ∀ {S e} (_h : e ∈ (OMA.S_oeis_a194697.rawCandidates (fun _ => true)) S), ∃ v, Proposes S v e :=
  @_R1.exists_proposes

theorem opposite_is_diagonal :
    ∀ {e : Edge} (_diag : isDiag e = true), isDiag (oppDiag e) = true :=
  @_R1.opposite_is_diagonal

theorem stage_age :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ (fun S : Finset Edge => (OMA.S_oeis_a194697.rawCandidates (fun _ => true) S).filter fun e => e ∉ S ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S)) S → v ∉ (fun S : Finset Edge => S.biUnion fun e => {e.1, e.2}) old
    ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) (n - 1)) :=
  @_R1.stage_age

theorem no_same_stage_cross :
    ∀ (n : ℕ), (OMA.S_oeis_a194697.addedEdges (fun _ => true)) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) = (fun S : Finset Edge => (OMA.S_oeis_a194697.rawCandidates (fun _ => true) S).filter fun e => e ∉ S ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S)) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) :=
  @_R1.no_same_stage_cross

theorem mem_freshLeaves :
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      (((fun S : Finset Edge => S.biUnion fun e => {e.1, e.2}) S) \ ((fun S : Finset Edge => S.biUnion fun e => {e.1, e.2}) old)).filter fun v => (neighbors S v).card = 1
    ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ (fun S : Finset Edge => S.biUnion fun e => {e.1, e.2}) S ∧ v ∉ (fun S : Finset Edge => S.biUnion fun e => {e.1, e.2}) old ∧ (neighbors S v).card = 1 :=
  @_R1.mem_freshLeaves

theorem fresh_rot :
    let rot (p : Point) : Point := (-p.2, p.1)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      (((fun S : Finset Edge => S.biUnion fun e => {e.1, e.2}) S) \ ((fun S : Finset Edge => S.biUnion fun e => {e.1, e.2}) old)).filter fun v => (neighbors S v).card = 1
    ∀ (n : ℕ) {v : Point}
        (_hv : v ∈ freshLeaves ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) (n-1))), rot v ∈ freshLeaves ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) (n-1)) :=
  @_R1.fresh_rot

theorem fresh_mirror :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      (((fun S : Finset Edge => S.biUnion fun e => {e.1, e.2}) S) \ ((fun S : Finset Edge => S.biUnion fun e => {e.1, e.2}) old)).filter fun v => (neighbors S v).card = 1
    ∀ (n : ℕ) {v : Point}
        (_hv : v ∈ freshLeaves ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) (n-1))), mirror true v ∈ freshLeaves ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) (n-1)) :=
  @_R1.fresh_mirror

theorem birth_neighbor_iff :
    let obstructed (S : Finset Edge) (e : Edge) : Prop :=
      isDiag e = true ∧ oppDiag e ∈ S
    ∀ {m : ℕ} (_hm : 1 ≤ m) {w : Point} (_absent : w ∉ (fun S : Finset Edge => S.biUnion fun e => {e.1, e.2}) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) m))
        (u : Point), u ∈ neighbors ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) (m+1)) w ↔
        mkEdge w u ∈ (OMA.S_oeis_a194697.rawCandidates (fun _ => true)) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) m) ∧ ¬obstructed ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) m) (mkEdge w u) :=
  @_R1.birth_neighbor_iff

theorem inherited :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let SlantAt (n : ℕ) (v u : Point) : Prop :=
      v.1 + v.2 ≤ slantHeight n ∧
        (v.1 + v.2 = slantHeight n →
          if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
          else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
    ∀ {n : ℕ} {v u : Point} (_below : v.1 + v.2 ≤ slantHeight n), SlantAt (n + 1) v u :=
  @_R1.inherited

theorem moving :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let SlantAt (n : ℕ) (v u : Point) : Prop :=
      v.1 + v.2 ≤ slantHeight n ∧
        (v.1 + v.2 = slantHeight n →
          if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
          else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
    ∀ {n : ℕ} {v b : Point} (_below : v.1 + v.2 ≤ slantHeight n)
        (_dx : b.1 ≤ 1) (_dy : b.2 ≤ 1) (_axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0), SlantAt (n + 1) (v.1 + b.1, v.2 + b.2) v :=
  @_R1.moving

theorem slant_vertex_bound :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ {n : ℕ} {v : Point} (_hv : v ∈ (fun S : Finset Edge => S.biUnion fun e => {e.1, e.2}) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n)), v.1 + v.2 ≤ slantHeight n :=
  @_R1.slant_vertex_bound

theorem slant_added :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) (slantPoint n i)).card = 1
    ∀ {n : ℕ} {i j : ℤ} (_leaf : SlantLeaf n i)
        (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), mkEdge (slantPoint n i) (slantPoint (n+1) j) ∈ (OMA.S_oeis_a194697.addedEdges (fun _ => true)) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) :=
  @_R1.slant_added

theorem slant_neighbors :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) (slantPoint n i)).card = 1
    ∀ {n : ℕ} (_hn : 1 ≤ n) (j : ℤ) (v : Point), v ∈ neighbors ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) (n+1)) (slantPoint (n+1) j) ↔
          ∃ i : ℤ, v=slantPoint n i ∧ SlantLeaf n i ∧
            (if n%2=0 then j=i ∨ j=i+1 else j=i) :=
  @_R1.slant_neighbors

theorem slantLeaf_iff_bit :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) (slantPoint n i)).card = 1
    let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
      v ∈ neighbors ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
        v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
    ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ i : ℤ, SlantLeaf n i ↔ bit ((n+1)/2) (2*i-(((n+1)/2:ℕ):ℤ)) ≠ 0 :=
  @_R1.slantLeaf_iff_bit

theorem slant_face_dyadic :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) (slantPoint n i)).card = 1
    ∀ {k : ℕ} (_hk : 1 ≤ k) (i : ℤ), SlantLeaf (2^k) i ↔ i=0 ∨ i=(2:ℤ)^(k-1) :=
  @_R1.slant_face_dyadic

theorem transpose_new :
    ∀ {n : ℕ} {p q : Point} (_he : mkEdge p q ∈ (OMA.S_oeis_a194697.addedEdges (fun _ => true)) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n)), mkEdge p.swap q.swap ∈ (OMA.S_oeis_a194697.addedEdges (fun _ => true)) ((fun n : ℕ => Nat.rec (motive := fun _ => Finset Edge) (∅ : Finset Edge) (fun k s => if k = 0 then {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} else OMA.S_oeis_a194697.step (fun _ => true) s) n) n) :=
  @_R1.transpose_new

namespace _R2
open OMA.S_oeis_a194697

/-- The four induction inputs refer to the same finite point and edge observations.
Straight rooms use two parametrizations of their walls. The initial translated
edges provide the lower rear edges at every smaller installation clock. -/
private theorem assembleChamberObservations
    (chamber : Bool → ℕ → ℤ → ℕ → Finset Edge × Finset Edge)
    (room : ℕ → Bool → ℕ → Finset Edge × Finset Edge)
    (pulse : ℤ → ℕ → Finset Edge × Finset Edge)
    (chart : ∀ h t, room h false t = chamber false h 0 t)
    (rear : ∀ h d i : ℕ, i<d → ∀ z : Point, z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
      let p:Point:=(2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
      let v:Point:=(2*((h:ℤ)-d),(h:ℤ)-d)
      ∃ a b, (a,b)∈(room d true 0).1 ∧ (a+v,b+v)=mkEdge p (p+z))
    (shell :
      let R o h c t := (chamber o h c t).2
      ∀ k : ℕ, let d : ℕ := 2^k; let n := 2*d-1
        (∀ j<k, let h : ℕ := 2^j; 2≤h → ∀ o, R o h 0 (2*h)=∅) →
        (∀ p, p∉vertices (structureAt (n-1)) → (neighbors (structureAt n) p).card=1 →
          |p.1|=(n:ℤ) ∨ |p.2|=(n:ℤ)) ∧
        (2≤k → ∀ p u : Point, (p,u)∈R false (2*d) 0 (2*d+2) → p.2<2*(d:ℤ) →
          p=((d:ℤ)-1,2*(d:ℤ)-1) ∧ u=((d:ℤ),2*(d:ℤ)-1)))
    (diamond :
      let R o h c t := (chamber o h c t).2
      let D d t := (pulse d t).2
      ∀ k:ℕ,let L:ℕ:=2^k; let b:ℤ:=L; 4≤L→
       (∀ j<k,let h:ℕ:=2^j; let w:=h-2
         (2≤h →R false h 0 (2*h)=∅) ∧ (8≤h →R false h (h+2) (2*h-4)=∅) ∧
         (4≤h →∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), R true w c (2*w)=∅)) →
       (∀ h:ℕ,4≤h →(h=L ∨ h+2=L) →∀ c:ℤ,c=0 ∨ (h:ℤ)+7<3*(c-h) →
         ∀ p u:Point,p.1<p.2 →p.1≤2*((h:ℤ)+1-p.2) →(p,u)∉R true h c (2*h)) ∧
       D b (2*L-4)=∅ ∧ ∀ p u:Point,(p,u)∈D (16*b+20) (2*L-2) →
       p.1=2*b-2 ∨ |p.1-(3*b-2)|=|p.2|)
    (straight :
      ∀ k:ℕ, let d:ℕ:=2^k; let b:ℤ:=d; let n:=2*d-1
          (∀ j<k, let w:=2^j; 2≤w → ∀ p q, (p,q)∈(room w true 0).1 →
            let a:Point:=(2*(b-w),b-w); (p+a,q+a)∈(room d false (2*(d-w)+2)).1) ∧
          ((8≤d → (∀ p u, (p,u)∈(room (2*d) false (2*d+2)).2 → p.2<2*b → (p,u)=((b-1,2*b-1),(b,2*b-1))) ∧
            (∀ p, p∉vertices (structureAt (n-1)) → (neighbors (structureAt n) p).card=1 → |p.1|=n ∨ |p.2|=n) ∧
            (∀ p u, (p,u)∈(pulse (16*b+20) (2*d-2)).2 → p.1=2*b-2 ∨ p.1+p.2=3*b-2 ∨ p.1-p.2=3*b-2) ∧
            (pulse b (2*d-4)).2=∅ ∧ (room d true (2*d)).2=∅) → ∀ v, (room (2*d) v (4*d)).2=∅))
    (cages :
      let R := chamber
      let stopped (j:ℕ) := let h:ℕ:=2^j; let w:=h-2
        (2≤h → (R true h 0 (2*h)).2=∅) ∧
        (4≤h → ∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), (R true w c (2*w)).2=∅) ∧
        (8≤h → ∀ e∈({-1,1,2}:Finset ℤ), (R false h ((h:ℤ)+e) (2*h-4)).2=∅)
      ∀ k:ℕ, (∀ j<k, let h:ℕ:=2^j; stopped j ∧ (2≤h → (R false h 0 (2*h)).2=∅) ∧
        ∀ l<j,let d:=2^l;2≤d → ∀ i:ℕ,i<d → ∀ z:Point,z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
          let p:Point:=(2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
          mkEdge p (p+z)∈(R false h 0 (2*(h-d)+2)).1) →
        (∀ i≤k, ∀ h:ℕ, 4≤h → (h=2^i ∨ h+2=2^i) → ∀ c:ℤ, (c=0 ∨ (h:ℤ)+7<3*(c-h)) →
          ∀ p u:Point, p.1<p.2 → p.1≤2*((h:ℤ)+1-p.2) → (p,u)∉(R true h c (2*h)).2) →
        stopped k)
    : ∀ k : ℕ, 2 ≤ (2 : ℕ) ^ k → (chamber true (2 ^ k) 0 (2 * 2 ^ k)).2 = ∅ := by
  let stopped (j:ℕ) := let h:ℕ:=2^j; let w:=h-2
    (2≤h → (chamber true h 0 (2*h)).2=∅) ∧
    (4≤h → ∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), (chamber true w c (2*w)).2=∅) ∧
    (8≤h → ∀ e∈({-1,1,2}:Finset ℤ), (chamber false h ((h:ℤ)+e) (2*h-4)).2=∅)
  let good (j : ℕ) := let h : ℕ := 2^j
    stopped j ∧ (2≤h → ∀ v : Bool, (room h v (2*h)).2=∅)
  have ordinary {k : ℕ} (old : ∀ j<k, good j) (j : ℕ) (smaller : j<k)
      (wide : 2≤(2:ℕ)^j) (o : Bool) :
      (chamber o (2^j) 0 (2*2^j)).2=∅ := by
    cases o with
    | false => simpa only [←chart] using (old j smaller).2 wide false
    | true => exact (old j smaller).1.1 wide
  have east {k : ℕ} (old : ∀ j<k, good j) (wide : 4≤(2:ℕ)^k) :=
    diamond k wide (by
      intro j smaller
      dsimp only
      refine ⟨fun large => ordinary old j smaller large false, ?_, (old j smaller).1.2.1⟩
      intro large
      exact (old j smaller).1.2.2 large 2 (by simp))
  have forward (k : ℕ) (old : ∀ j<k, good j) : good k := by
    constructor
    · apply cages k
      · intro j smaller
        dsimp only
        refine ⟨(old j smaller).1,fun wide=>ordinary old j smaller wide false,?_⟩
        intro l short
        intro size i bound z offset
        obtain ⟨a,b,belongs,moved⟩ := rear (2^j) (2^l) i bound z offset
        have link := (straight j).1 l short size a b belongs
        rw [chart] at link
        simpa only [←moved] using link
      · intro i le h four size c range p u lower side
        have wide : 4≤(2:ℕ)^i := by rcases size with eq | eq <;> omega
        exact (east (k:=i) (fun j lt => old j (lt_of_lt_of_le lt le)) wide).1 h four size c range p u lower side
    · intro wide v
      cases k with
      | zero => norm_num at wide
      | succ j =>
        have prev : ∀ i<j, good i := fun i hi => old i (by omega)
        have next : (2:ℕ)^(j+1)=2*2^j := pow_succ' ..
        have clock : 2*(2*2^j)=4*2^j := by omega
        rw [next,clock]
        apply (straight j).2 _ v
        intro big
        have rank : 2≤j := by
          by_contra! small
          interval_cases j <;> norm_num at big
        obtain ⟨face,west⟩ := shell j (ordinary prev)
        have rays := east prev (by omega : 4≤(2:ℕ)^j)
        refine ⟨?_,face,?_,rays.2.1,(old j (by omega)).2 (by omega) true⟩
        · intro p u hot low
          rw [chart] at hot
          obtain ⟨hp,hu⟩ := west rank p u hot low
          exact Prod.ext hp hu
        · intro p u hot
          rcases rays.2.2 p u hot with onFront | endpoints
          · exact Or.inl onFront
          · rcases abs_eq_abs.mp endpoints with first | second <;> omega
  intro k wide
  exact (Nat.strong_induction_on (p := good) k forward).1.1 wide

end _R2

namespace _CCC
open OMA.S_oeis_a194697 _R1

/-- Reflecting one half of the straight rear zigzag gives exactly the
two diagonals incident to each successive odd-height rear site. -/
private theorem straightRear (h : ℕ) :
    let m (p : Point) : Point := (p.1,2*(h:ℤ)-p.2)
    let z (i : ℕ) : Point := (1-(i:ℤ)%2,i)
    (Finset.range h).biUnion (fun i=>{mkEdge (z i) (z (i+1)),mkEdge (m (z i)) (m (z (i+1)))}) =
      (Finset.range h).biUnion fun i=>
        let p : Point := (0,2*(i:ℤ)+1)
        {mkEdge p (p+(1,-1)),mkEdge p (p+(1,1))} := by
  let z (i : ℕ) : Point := (1-(i:ℤ)%2,i)
  let m (p : Point) : Point := (p.1,2*(h:ℤ)-p.2)
  let rail (i : ℕ) := mkEdge (z i) (z (i+1))
  have mir (i : ℕ) (ok : i≤2*h) : m (z i)=z (2*h-i) := by
    apply Prod.ext <;> dsimp [m,z] <;> omega
  have other (i : ℕ) (ok : i<2*h) : mkEdge (m (z i)) (m (z (i+1)))=rail (2*h-1-i) := by
    rw [mir i (by omega),mir (i+1) (by omega)]
    dsimp only [rail]
    rw [show 2*h-1-i+1=2*h-i by omega,show 2*h-(i+1)=2*h-1-i by omega]
    exact mk_swap _ _
  have even (i : ℕ) : z (2*i)=(1,2*(i:ℤ)) := by apply Prod.ext <;> dsimp [z] <;> omega
  have odd (i : ℕ) : z (2*i+1)=(0,2*(i:ℤ)+1) := by apply Prod.ext <;> dsimp [z] <;> omega
  have edges (i : ℕ) :
      let p : Point := (0,2*(i:ℤ)+1)
      {mkEdge p (p+(1,-1)),mkEdge p (p+(1,1))} = ({rail (2*i),rail (2*i+1)}:Finset Edge) := by
    dsimp only [rail]
    rw [even,odd,show 2*i+1+1=2*(i+1) by omega,even]
    rw [mk_swap (0,2*(i:ℤ)+1) (1,2*(i:ℤ))]
    congr 2 <;> congr 1 <;> (try apply Prod.ext) <;> (try dsimp) <;> push_cast <;> omega
  change (Finset.range h).biUnion (fun i=>{rail i,mkEdge (m (z i)) (m (z (i+1)))})=_
  simp_rw [edges]
  ext e
  simp only [Finset.mem_biUnion,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
  have left (i : ℕ) (lt : i<2*h) : ∃ k<h,e=rail i →
      e=rail k ∨ e=mkEdge (m (z k)) (m (z (k+1))) := by
    by_cases early : i<h
    · exact ⟨i,early,fun hit=>Or.inl hit⟩
    · refine ⟨2*h-1-i,by omega,fun hit=>Or.inr ?_⟩
      rw [other _ (by omega),show 2*h-1-(2*h-1-i)=i by omega]
      exact hit
  have right (i : ℕ) (lt : i<2*h) (hit : e=rail i) :
      ∃ k<h,e=rail (2*k) ∨ e=rail (2*k+1) := by
    refine ⟨i/2,by omega,?_⟩
    rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with eq|eq
    · exact Or.inl (hit.trans (congrArg rail eq))
    · exact Or.inr (hit.trans (congrArg rail eq))
  constructor
  · rintro ⟨i,lt,a|a⟩
    · exact right i (by omega) a
    · exact right (2*h-1-i) (by omega) (a.trans (other i (by omega)))
  · rintro ⟨i,lt,a|a⟩
    · obtain ⟨k,kt,f⟩:=left (2*i) (by omega);exact ⟨k,kt,f a⟩
    · obtain ⟨k,kt,f⟩:=left (2*i+1) (by omega);exact ⟨k,kt,f a⟩

/-- Before clipping, the even-clock axial nozzles may be canonicalized
before or after reflecting the pair of directed offers. -/
private theorem straightJets (h t : ℕ) :
    let m (p : Point) : Point := (p.1,2*(h:ℤ)-p.2)
    let p : Point := ((t-2:ℕ)+1,((t-2:ℕ):ℤ)/2)
    let q:=p+(0,1)
    (if 4≤t ∧ t≤2*h ∧ t%2=0 then {mkEdge p q,mkEdge (m p) (m q)} else ∅) =
      ((if 3≤t ∧ t≤2*h ∧ t%2=0 then {(p,q),(m p,m q)} else ∅):Finset Edge).image
        (fun e=>mkEdge e.1 e.2) := by
  dsimp only
  split_ifs <;> simp_all <;> omega

/-- At aperture zero the two literal descriptions of the straight room
give the same cumulative edges and directed arrivals at every clock. -/
private theorem straightAgreement (H T : ℕ) :
  let run (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
    Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
      let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))
  let room (h:ℕ) (v:Bool) :=
    let m (p:Point) : Point := (p.1,2*(h:ℤ)-p.2)
    let pair (p q : Point) : Finset Edge := {mkEdge p q,mkEdge (m p) (m q)}
    let links n (f:ℕ→Point) := (Finset.range n).biUnion fun i=>pair (f i) (f (i+1))
    let roof (i:ℕ) : Point := (i+1,(i:ℤ)/2)
    let back (i:ℕ) : Point := if v then (1-(i:ℤ)/2,((i:ℤ)+1)/2) else (1-(i:ℤ)%2,i)
    run (links (if v then 2*h-1 else h) back ∪ links (2*h) roof) ∅ (fun t=>
      if 4≤t ∧ t≤2*h ∧ t%2=0 then let p:=roof (t-2); pair p (p+(0,1)) else ∅) (fun _=>true)
  let R (o:Bool) (h:ℕ) (c:ℤ) t :=
     let P (p:Point) := decide (c=0 ∨ p.1+p.2<c)
     let m (p:Point) := if o then p.swap else (p.1,2*(h:ℤ)-p.2)
     let lip (i:ℕ):Point := if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
     let roof := (Finset.range (2*h)).biUnion fun i =>
       let p:=lip i; let q:=lip (i+1); {mkEdge p q,mkEdge (m p) (m q)}
     let back := (Finset.range h).biUnion fun i =>
       let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
       {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
     let jets (t:ℕ):Finset Edge :=
       if 3≤t ∧ t≤2*h ∧ t%2=(o.toNat) then
         let p:=lip (if o then t-1 else t-2)
         let q:=p+(if o then 1 else 0,if o then -1 else 1)
         {(p,q),(m p,m q)}
       else ∅
     Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (back∪roof,∅) (fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ (((jets (n+1)).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2)
      let clear (g : Finset Edge) e := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>P p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) t
  room H false T=R false H 0 T := by
  let run (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
    Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
      let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))

  let m (p : Point) : Point := (p.1,2*(H:ℤ)-p.2)
  let both (p q : Point) : Finset Edge := {mkEdge p q,mkEdge (m p) (m q)}
  let lip (i : ℕ) : Point := ((i:ℤ)+1,(i:ℤ)/2)
  let front := (Finset.range (2*H)).biUnion fun i=>both (lip i) (lip (i+1))
  let low (i : ℕ) : Point := (1-(i:ℤ)%2,i)
  let zig := (Finset.range H).biUnion fun i=>both (low i) (low (i+1))
  let back := (Finset.range H).biUnion fun i=>
    let p : Point := (0,2*(i:ℤ)+1)
    {mkEdge p (p+(1,-1)),mkEdge p (p+(1,1))}
  let shoot (t : ℕ) : Finset Edge := if 4≤t ∧ t≤2*H ∧ t%2=0 then
    let p:=lip (t-2); both p (p+(0,1)) else ∅
  let direct (t : ℕ) : Finset Edge := if 3≤t ∧ t≤2*H ∧ t%2=0 then
    let p:=lip (t-2); let q:=p+(0,1); {(p,q),(m p,m q)} else ∅
  let P (p : Point) := decide ((0:ℤ)=0 ∨ p.1+p.2<0)
  change run (zig∪front) ∅ shoot (fun _=>true) T=
    run (back∪front) ∅ (fun t=>((direct t).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2) P T
  have rear : zig=back := straightRear H
  have shots : shoot=fun t=>(direct t).image fun e=>mkEdge e.1 e.2 := funext (straightJets H)
  have allSites : P=fun _=>true := by funext p;simp [P]
  rw [rear,shots,allSites]
  simp

end _CCC

namespace _R2
open OMA.S_oeis_a194697 _R1

/-- A physical upward or rightward edge of the lower nested staircase is
the translate of an explicit edge in the earlier width-d initial V wall. -/
private theorem lowerRearPreimage (h d i : ℕ) (idx : i<d) (z : Point)
    (turn : z=(0,1) ∨ (0 < i ∧ z=(1,0))) :
    let mirror (p : Point) : Point := (p.1,2*(d:ℤ)-p.2)
    let back (n : ℕ) : Point := (1-(n:ℤ)/2,((n:ℤ)+1)/2)
    let walls := (Finset.range (2*d-1)).biUnion fun n =>
      let p:=back n; let q:=back (n+1)
      ({mkEdge p q,mkEdge (mirror p) (mirror q)} : Finset Edge)
    let offset : Point := (2*((h:ℤ)-d),(h:ℤ)-d)
    let p : Point := (2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
    ∃ a b, (a,b)∈walls ∧ (a+offset,b+offset)=mkEdge p (p+z) := by
  intro mirror back walls shift p
  let start : Point := (1-(i:ℤ),i)
  have lower : mkEdge start (start+z)∈walls := by
    rcases turn with rfl|⟨positive,rfl⟩
    · apply Finset.mem_biUnion.mpr
      refine ⟨2*i,Finset.mem_range.mpr (by omega),Finset.mem_insert.mpr (Or.inl ?_)⟩
      have a : back (2*i)=start := by apply Prod.ext <;> dsimp [back,start] <;> omega
      have b : back (2*i+1)=start+(0,1) := by apply Prod.ext <;> dsimp [back,start] <;> omega
      rw [a,b]
    · apply Finset.mem_biUnion.mpr
      refine ⟨2*i-1,Finset.mem_range.mpr (by omega),Finset.mem_insert.mpr (Or.inl ?_)⟩
      have a : back (2*i-1)=start+(1,0) := by apply Prod.ext <;> dsimp [back,start] <;> omega
      have b : back (2*i-1+1)=start := by apply Prod.ext <;> dsimp [back,start] <;> omega
      rw [a,b,mk_swap]
  have plus : start+shift=p := by
    apply Prod.ext <;> dsimp [p,start,shift] <;> omega
  have other : start+z+shift=p+z := by
    rw [←plus]; abel
  have ordered (v : Point) : mkEdge v (v+z)=(v,v+z) := by
    rcases turn with rfl|⟨_,rfl⟩ <;> rcases v with ⟨x,y⟩ <;> simp [mkEdge]
  rw [ordered] at lower ⊢
  exact ⟨start,start+z,lower,Prod.ext plus other⟩

end _R2

namespace _CCC
open OMA.S_oeis_a194697

/-- The short masked wall and nozzle formulas produce the same cumulative and
directed snapshots as the explicit chamber at every ordinary or clipped aperture. -/
private theorem compactBoardAgreement (orientation : Bool) (width : ℕ) (aperture : ℤ) (clock : ℕ) :
  let E:=mkEdge
  let R(o:Bool)(h:ℕ)(P:Point→Bool)t:=
   let b:ℤ:=o.toNat
   let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
   let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
   let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
   let und(s:Finset Edge):=s.image fun z=>E z.1 z.2
   let U:=(Finset.range (2*h)).biUnion fun i=>und (pair (lip i) (lip (i+1)))
   let B:=(Finset.range h).biUnion fun i=>
    let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
    {E p (p+(1,b-1)),E p (p+(1-b,1))}
   Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (B∪U,∅) (fun n z=>
    let j:=n+1
    let p:=lip (j+o.toNat-2)
    let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then pair p (p+(b,1-2*b)) else ∅
    let A:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun v=>E e.1 (e.1+v))∪und (J.filter fun e=>P e.1)
    let ok(g:Finset Edge)e:=isDiag e=false∨oppDiag e∉g
    let f:=A.filter fun e=>e∉z.1∧ok z.1 e
    let a:=f.filter (ok f)
    let N:=neighbors a
    let v:=(vertices a\vertices z.1).filter fun p=>P p∧(N p).card=1
    (z.1∪a,v.biUnion fun p=>(N p).image fun u=>(p,u))) t
  let cap(c:ℤ)(p:Point):=decide (p.1+p.2<c)
  let S o h c:=R o h (fun p=>c=0 || cap c p)
  let old (o:Bool) (h:ℕ) (c:ℤ) t :=
       let P (p:Point) := decide (c=0 ∨ p.1+p.2<c)
       let m (p:Point) := if o then p.swap else (p.1,2*(h:ℤ)-p.2)
       let lip (i:ℕ):Point := if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
       let roof := (Finset.range (2*h)).biUnion fun i =>
         let p:=lip i; let q:=lip (i+1); {mkEdge p q,mkEdge (m p) (m q)}
       let back := (Finset.range h).biUnion fun i =>
         let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
         {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
       let jets (t:ℕ):Finset Edge :=
         if 3≤t ∧ t≤2*h ∧ t%2=(o.toNat) then
           let p:=lip (if o then t-1 else t-2)
           let q:=p+(if o then 1 else 0,if o then -1 else 1)
           {(p,q),(m p,m q)}
         else ∅
       Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (back∪roof,∅) (fun n z =>
        let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ (((jets (n+1)).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2)
        let clear (g : Finset Edge) e := isDiag e=false ∨ oppDiag e∉g
        let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
        let a := f.filter (clear f)
        let tips := (vertices a \ vertices z.1).filter fun p=>P p ∧ (neighbors a p).card=1
        (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) t
  S orientation width aperture clock = old orientation width aperture clock := by
  let lip (o : Bool) (h i : ℕ) : Point :=
    if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
  let mirror (o : Bool) (h : ℕ) (p : Point) : Point :=
    if o then p.swap else (p.1,2*(h:ℤ)-p.2)
  let nozzles (o : Bool) (h t : ℕ) : Finset Edge :=
    if 3≤t ∧ t≤2*h ∧ t%2=o.toNat then
      let p:=lip o h (if o then t-1 else t-2)
      let q:=p+(if o then 1 else 0,if o then -1 else 1)
      {(p,q),(mirror o h p,mirror o h q)}
    else ∅
  let rear (o : Bool) (h : ℕ) : Finset Edge :=
    (Finset.range h).biUnion fun i =>
      let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
      {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
  let crown (o : Bool) (h : ℕ) : Finset Edge :=
    (Finset.range (2*h)).biUnion fun i =>
      let p:=lip o h i; let q:=lip o h (i+1)
      {mkEdge p q,mkEdge (mirror o h p) (mirror o h q)}
  let rail (o : Bool) (h : ℕ) :=
   let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
   lip
  let reflect (o : Bool) (h : ℕ) :=
   let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
   m
  let backEdges (o : Bool) (h : ℕ) :=
   let E:=mkEdge
   let b:ℤ:=o.toNat
   let B:=(Finset.range h).biUnion fun i=>
    let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
    {E p (p+(1,b-1)),E p (p+(1-b,1))}
   B
  let roofEdges (o : Bool) (h : ℕ) :=
   let E:=mkEdge
   let m:=reflect o h
   let lip:=rail o h
   let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
   let und(s:Finset Edge):=s.image fun z=>E z.1 z.2
   let U:=(Finset.range (2*h)).biUnion fun i=>und (pair (lip i) (lip (i+1)))
   U
  let inlet (o : Bool) (h j : ℕ) :=
   let b:ℤ:=o.toNat
   let m:=reflect o h
   let lip:=rail o h
   let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
   let p:=lip (j+o.toNat-2)
   let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then pair p (p+(b,1-2*b)) else ∅
   J
  let evolve (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
    Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
      let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))
  have railEq (o : Bool) (h : ℕ) : rail o h=lip o h := by
    funext i
    cases o <;> simp [rail,lip]

  have reflectEq (o : Bool) (h : ℕ) : reflect o h=mirror o h := by
    funext p
    cases o <;> simp [reflect,mirror]

  have backEq (o : Bool) (h : ℕ) : backEdges o h=rear o h := by
    cases o <;> simp [backEdges,rear]

  have roofEq (o : Bool) (h : ℕ) : roofEdges o h=crown o h := by
    simp [roofEdges,railEq,reflectEq,crown]

  have inletEq (o : Bool) (h j : ℕ) : inlet o h j=nozzles o h j := by
    cases o with
    | false => simp [inlet,railEq,reflectEq,nozzles]
    | true =>
      have idx : j+1-2=j-1 := by omega
      simp [inlet,railEq,reflectEq,nozzles,idx]
  let P (p : Point) := decide (aperture=0 ∨ p.1+p.2<aperture)
  let W (p : Point) := aperture=0 || decide (p.1+p.2<aperture)
  have mask : W=P := by
    funext p
    by_cases zero : aperture=0 <;> simp [P,W,zero]
  change evolve (backEdges orientation width ∪ roofEdges orientation width) ∅
      (fun n=>((inlet orientation width n).filter fun e=>W e.1).image fun e=>mkEdge e.1 e.2) W clock
    = evolve (rear orientation width ∪ crown orientation width) ∅
      (fun n=>((nozzles orientation width n).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2) P clock
  rw [backEq,roofEq,funext (inletEq orientation width),mask]

end _CCC

namespace _R2
open OMA.S_oeis_a194697 _R1

private theorem zigzagLinks (h d : ℕ) (S : Finset Edge) :
    (let q (i : ℤ) : Point := (2*(h:ℤ)-2*d+1-i/2,(h:ℤ)-d+(i+1)/2)
     ∀ i : ℕ, i<2*d-1 → mkEdge (q i) (q (i+1))∈S) ↔
    (∀ i : ℕ, i<d → ∀ z : Point, z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
     let p : Point := (2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
     mkEdge p (p+z)∈S) := by
  let q (i : ℤ) : Point := (2*(h:ℤ)-2*d+1-i/2,(h:ℤ)-d+(i+1)/2)
  let p (i : ℤ) : Point := (2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
  change (∀ i : ℕ, i<2*d-1 → mkEdge (q i) (q (i+1))∈S) ↔
    (∀ i : ℕ, i<d → ∀ z : Point, z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
      mkEdge (p i) (p i+z)∈S)
  have even (i : ℤ) : q (2*i)=p i := by apply Prod.ext <;> dsimp [p,q] <;> omega
  have up (i : ℤ) : q (2*i+1)=p i+(0,1) := by apply Prod.ext <;> dsimp [p,q] <;> omega
  have left (i : ℤ) : q (2*i-1)=p i+(1,0) := by apply Prod.ext <;> dsimp [p,q] <;> omega
  constructor
  · intro chain i lt z dir
    rcases dir with rfl|⟨pos,rfl⟩
    · have edge := chain (2*i) (by omega)
      simpa only [Nat.cast_mul,Nat.cast_ofNat,even,up] using edge
    · have edge := chain (2*i-1) (by omega)
      rw [show ((2*i-1:ℕ):ℤ)=2*(i:ℤ)-1 by omega,
        show 2*(i:ℤ)-1+1=2*(i:ℤ) by omega,left,even,mk_swap] at edge
      exact edge
  · intro links i idx
    by_cases parity : i%2=0
    · let j : ℕ := i/2
      have same : (i:ℤ)=2*(j:ℤ) := by dsimp [j]; omega
      rw [same,even,up]
      exact links j (by dsimp [j]; omega) (0,1) (Or.inl rfl)
    · let j : ℕ := i/2+1
      have same : (i:ℤ)=2*(j:ℤ)-1 := by dsimp [j]; omega
      rw [same,show 2*(j:ℤ)-1+1=2*(j:ℤ) by omega,left,even,mk_swap]
      exact links j (by dsimp [j]; omega) (1,0) (Or.inr ⟨by dsimp [j];omega,rfl⟩)

end _R2

namespace _R2
open OMA.S_oeis_a194697

/-- Consecutive staircase sites, the two eligible widths, and the explicit
terminal observation clocks are equivalent ways to index the three snapshots. -/
private theorem unpackFixedSnapshots (S : Bool → ℕ → ℤ → ℕ → Finset Edge × Finset Edge) :
  let Q o h c := (S o h c (2*h-if o || c=0 then 0 else 4)).2=∅
  let fixed (h:ℕ) := let w:=h-2; let a:ℤ:=2*w+2
    (2≤h→Q true h 0) ∧ (4≤h→∀e∈({0,a,a+2}:Finset ℤ), Q true w e) ∧
    (8≤h→∀e∈({-1,1,2}:Finset ℤ), Q false h (h+e))
  let stopped (h:ℕ) := let w:=h-2
    (2≤h → (S true h 0 (2*h)).2=∅) ∧
    (4≤h → ∀ e∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), (S true w e (2*w)).2=∅) ∧
    (8≤h → ∀ e∈({-1,1,2}:Finset ℤ), (S false h ((h:ℤ)+e) (2*h-4)).2=∅)
  (∀ k:ℕ,(∀j<k,let h:=2^j;fixed h∧(2≤h→Q false h 0)∧∀l<j,let d:ℕ:=2^l;2≤d→
     let p(i:ℤ):Point:=(2*(h:ℤ)-2*d+1-i/2,(h:ℤ)-d+(i+1)/2)
     ∀i:ℕ,i<2*d-1→mkEdge (p i) (p (i+1))∈(S false h 0 (2*(h-d)+2)).1)→
     (∀i≤k,∀h∈[(2:ℕ)^i,2^i-2],4≤h→∀c:ℤ,c=0∨(h:ℤ)+7<3*(c-h)→∀p u:Point,p.1<p.2→
       p.1≤2*((h:ℤ)+1-p.2)→(p,u)∉(S true h c (2*h)).2)→fixed (2^k)) →
  ∀ k:ℕ,(∀j<k,let h:=2^j;stopped h ∧ (2≤h→(S false h 0 (2*h)).2=∅) ∧
      ∀ l<j, let d:ℕ:=2^l;2≤d → ∀ i:ℕ,i<d → ∀ z:Point,z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
        let p:Point:=(2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
        mkEdge p (p+z)∈(S false h 0 (2*(h-d)+2)).1) →
    (∀ i≤k, ∀ h:ℕ,4≤h →(h=2^i ∨ h+2=2^i) →∀ c:ℤ,(c=0 ∨ (h:ℤ)+7<3*(c-h)) →
       ∀ p u:Point,p.1<p.2 →p.1≤2*((h:ℤ)+1-p.2) →(p,u)∉(S true h c (2*h)).2) →stopped (2^k) := by
  intro Q fixed stopped compact k old wing
  have convert (h : ℕ) : fixed h ↔ stopped h := by
    have clock (large : 8≤h) (e : ℤ) (allowed : e∈({-1,1,2}:Finset ℤ)) :
        Q false h ((h:ℤ)+e) ↔ (S false h ((h:ℤ)+e) (2*h-4)).2=∅ := by
      have nz : (h:ℤ)+e≠0 := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at allowed
        rcases allowed with rfl|rfl|rfl <;> omega
      simp [Q,nz]
    have horiz (w : ℕ) : 2*(w:ℤ)+2+2=2*(w:ℤ)+4 := by omega
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨by simpa [Q] using a,by simpa [Q,horiz] using b,
        fun large e allowed => (clock large e allowed).mp (c large e allowed)⟩
    · rintro ⟨a,b,c⟩
      exact ⟨by simpa [Q] using a,by simpa [Q,horiz] using b,
        fun large e allowed => (clock large e allowed).mpr (c large e allowed)⟩
  apply (convert _).mp
  apply compact k
  · intro j lt
    obtain ⟨crops,ordinary,links⟩ := old j lt
    refine ⟨(convert _).mpr crops,by simpa [Q] using ordinary,?_⟩
    intro l below
    dsimp only
    intro wide
    exact (zigzagLinks (2^j) (2^l) _).mpr (links l below wide)
  · intro i le h allowed four
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    apply wing i le h four
    omega

end _R2

private theorem chamber_true_eq_C (h t : ℕ) :
    (let P (p : Point) := decide ((0 : ℤ) = 0 ∨ p.1 + p.2 < 0)
     let m (p : Point) := if true then p.swap else (p.1, 2 * (h : ℤ) - p.2)
     let lip (i : ℕ) : Point := if true then (i, (h : ℤ) + ((i : ℤ) + 1) / 2) else ((i : ℤ) + 1, (i : ℤ) / 2)
     let roof := (Finset.range (2 * h)).biUnion fun i =>
       let p := lip i; let q := lip (i + 1); {mkEdge p q, mkEdge (m p) (m q)}
     let back := (Finset.range h).biUnion fun i =>
       let p : Point := if true then (i, (h : ℤ) - 1 - i) else (0, 2 * (i : ℤ) + 1)
       {mkEdge p (p + (1, if true then 0 else -1)), mkEdge p (p + (if true then 0 else 1, 1))}
     let jets (s : ℕ) : Finset Edge :=
       if 3 ≤ s ∧ s ≤ 2 * h ∧ s % 2 = (true.toNat) then
         let p := lip (if true then s - 1 else s - 2)
         let q := p + (if true then 1 else 0, if true then -1 else 1)
         {(p, q), (m p, m q)}
       else ∅
     Nat.rec (motive := fun _ => Finset Edge × Finset Edge) (back ∪ roof, ∅) (fun n z =>
       let raw := z.2.biUnion (fun e => (branchDirs (e.1 - e.2)).toFinset.image fun d => mkEdge e.1 (e.1 + d)) ∪
         (((jets (n + 1)).filter fun e => P e.1).image fun e => mkEdge e.1 e.2)
       let clear (g : Finset Edge) e := isDiag e = false ∨ oppDiag e ∉ g
       let f := raw.filter fun e => e ∉ z.1 ∧ clear z.1 e
       let a := f.filter (clear f)
       let tips := (vertices a \ vertices z.1).filter fun p => P p ∧ (neighbors a p).card = 1
       (z.1 ∪ a, tips.biUnion fun p => (neighbors a p).image fun u => (p, u))) t) =
    (let L (i : ℕ) : Point := (i, (h : ℤ) + ((i : ℤ) + 1) / 2)
     let pair (p q : Point) : Finset Edge := {mkEdge p q, mkEdge p.swap q.swap}
     let roof := (Finset.range (2 * h)).biUnion fun i => pair (L i) (L (i + 1))
     let back := (Finset.range h).biUnion fun i =>
       let p : Point := (i, (h : ℤ) - 1 - i)
       {mkEdge p (p + (1, 0)), mkEdge p (p + (0, 1))}
     let V (S : Finset Edge) := S.biUnion fun e => {e.1, e.2}
     let ok (S : Finset Edge) e := isDiag e = false ∨ oppDiag e ∉ S
     Nat.rec (motive := fun _ => Finset Edge × Finset Edge) (back ∪ roof, ∅) (fun n z =>
       let p := L n
       let jets := if 2 ≤ n ∧ n < 2 * h ∧ n % 2 = 0 then pair p (p + (1, -1)) else ∅
       let raw := z.2.biUnion (fun e => (branchDirs (e.1 - e.2)).toFinset.image fun d => mkEdge e.1 (e.1 + d)) ∪
         jets.image (fun e => mkEdge e.1 e.2)
       let f := raw.filter fun e => e ∉ z.1 ∧ ok z.1 e
       let s := f.filter (ok f)
       let P := (V s \ V z.1).filter fun p => (neighbors s p).card = 1
       (z.1 ∪ s, P.biUnion fun p => (neighbors s p).image fun u => (p, u))) t) := by
  induction t with
  | zero => rfl
  | succ n ih =>
    dsimp only at ih ⊢
    rw [ih]
    have hcond : (3 ≤ n + 1 ∧ n + 1 ≤ 2 * h ∧ (n + 1) % 2 = 1) ↔
        (2 ≤ n ∧ n < 2 * h ∧ n % 2 = 0) := by omega
    have hj :
        ((if 3 ≤ n + 1 ∧ n + 1 ≤ 2 * h ∧ (n + 1) % 2 = 1 then
            let p : Point := (↑(n + 1 - 1), (h : ℤ) + ((↑(n + 1 - 1) : ℤ) + 1) / 2)
            let q := p + (1, -1)
            ({(p, q), (p.swap, q.swap)} : Finset Edge)
          else ∅).image fun e => mkEdge e.1 e.2) =
        ((if 2 ≤ n ∧ n < 2 * h ∧ n % 2 = 0 then
            let p : Point := (↑n, (h : ℤ) + ((↑n : ℤ) + 1) / 2)
            ({mkEdge p (p + (1, -1)), mkEdge p.swap (p + (1, -1)).swap} : Finset Edge)
          else ∅).image fun e => mkEdge e.1 e.2) := by
      simp only [hcond, Nat.add_sub_cancel]
      split_ifs
      · simp only [Finset.image_insert, Finset.image_singleton, _R1.canon_mk]
      · simp
    simp only [true_or, decide_true, eq_self, Finset.filter_true, true_and, vertices]
    let stepFn (z : Finset Edge × Finset Edge) (J : Finset Edge) : Finset Edge × Finset Edge :=
      let raw := z.2.biUnion (fun e => (branchDirs (e.1 - e.2)).toFinset.image fun d => mkEdge e.1 (e.1 + d)) ∪ J
      let ok (S : Finset Edge) e := isDiag e = false ∨ oppDiag e ∉ S
      let f := raw.filter fun e => e ∉ z.1 ∧ ok z.1 e
      let s := f.filter (ok f)
      let P := ((s.biUnion fun e => {e.1, e.2}) \ (z.1.biUnion fun e => {e.1, e.2})).filter fun p => (neighbors s p).card = 1
      (z.1 ∪ s, P.biUnion fun p => (neighbors s p).image fun u => (p, u))
    exact congrArg (stepFn _) hj

private theorem base_zero :
    (let L (i : ℕ) : Point := (i, ((1 : ℕ) : ℤ) + ((i : ℤ) + 1) / 2)
     let pair (p q : Point) : Finset Edge := {mkEdge p q, mkEdge p.swap q.swap}
     let roof := (Finset.range (2 * 1)).biUnion fun i => pair (L i) (L (i + 1))
     let back := (Finset.range 1).biUnion fun i =>
       let p : Point := (i, ((1 : ℕ) : ℤ) - 1 - i)
       {mkEdge p (p + (1, 0)), mkEdge p (p + (0, 1))}
     let V (S : Finset Edge) := S.biUnion fun e => {e.1, e.2}
     let ok (S : Finset Edge) e := isDiag e = false ∨ oppDiag e ∉ S
     (Nat.rec (motive := fun _ => Finset Edge × Finset Edge) (back ∪ roof, ∅) (fun n z =>
       let p := L n
       let jets := if 2 ≤ n ∧ n < 2 * 1 ∧ n % 2 = 0 then pair p (p + (1, -1)) else ∅
       let raw := z.2.biUnion (fun e => (branchDirs (e.1 - e.2)).toFinset.image fun d => mkEdge e.1 (e.1 + d)) ∪
         jets.image (fun e => mkEdge e.1 e.2)
       let f := raw.filter fun e => e ∉ z.1 ∧ ok z.1 e
       let s := f.filter (ok f)
       let P := (V s \ V z.1).filter fun p => (neighbors s p).card = 1
       (z.1 ∪ s, P.biUnion fun p => (neighbors s p).image fun u => (p, u))) (2 * 1)).2) = ∅ := by
  decide

def H1 : Prop :=
let E:=mkEdge
let V(S:Finset Edge):=S.biUnion fun e=>{e.1,e.2}
let X(n:ℕ):=Nat.rec (motive:=fun _=>Finset Edge) (∅:Finset Edge) (fun k s=>if k=0 then {E (0,0) (1,0),E (0,0) (-1,0),E (0,0) (0,1),E (0,0) (0,-1)} else step (fun _=>true) s) n
let R(o:Bool)(h:ℕ)(P:Point→Bool)t:=
 let b:ℤ:=o.toNat
 let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
 let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
 let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
 let und(s:Finset Edge):=s.image fun z=>E z.1 z.2
 let U:=(range (2*h)).biUnion fun i=>und (pair (lip i) (lip (i+1)))
 let B:=(range h).biUnion fun i=>
  let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
  {E p (p+(1,b-1)),E p (p+(1-b,1))}
 Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (B∪U,∅) (fun n z=>
  let j:=n+1
  let p:=lip (j+o.toNat-2)
  let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then pair p (p+(b,1-2*b)) else ∅
  let A:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun v=>E e.1 (e.1+v))∪und (J.filter fun e=>P e.1)
  let ok(g:Finset Edge)e:=isDiag e=false∨oppDiag e∉g
  let f:=A.filter fun e=>e∉z.1∧ok z.1 e
  let a:=f.filter (ok f)
  let N:=neighbors a
  let v:=(V a\V z.1).filter fun p=>P p∧(N p).card=1
  (z.1∪a,v.biUnion fun p=>(N p).image fun u=>(p,u))) t
let cap(c:ℤ)(p:Point):=decide (p.1+p.2<c)
let all(_:Point):=true
(∀ k:ℕ,let d:ℕ:=2^k;let b:ℤ:=d;let n:=2*d-1
 (∀j<k,let h:=2^j;2≤h→∀o,(R o h all (2*h)).2=∅)→
 (∀p,p∉V (X (n-1))→(neighbors (X n) p).card=1→|p.1|=n∨|p.2|=n)∧
 (2≤k→∀p u,(p,u)∈(R false (2*d) all (2*d+2)).2→p.2<2*b→(p,u)=((b-1,2*b-1),(b,2*b-1))))∧
(∀k T:ℕ,∀c,let d:ℕ:=2^k
 8≤d→5<c→c<2*(d:ℤ)→c+2≤T→
 (∀n∈[T-1,T],∀a i j:ℕ,i&&&j=0→let h:=2^a;let U:=2*h*i;let V':=2*h*j;let r:=U+V'+h
  2≤h→ r+h≤2*d→(3≤ r→2*r-2<n→(R false h (fun p=>decide (V'+(h:ℤ)<U+p.2∧p.1+p.2<c-3*U-V'-h+3)) (n-(2*r-2))).2=∅)∧
  (2*r+2<n→(R true h (cap (c-3*(U:ℤ)-3*V'-2*h-2)) (n-(2*r+2))).2=∅))→(R false d (cap c) T).2=∅)

def H2 : Prop :=
let E:=mkEdge
let V(S:Finset Edge):=S.biUnion fun e=>{e.1,e.2}
let run(w s:Finset Edge)(j:ℕ→Finset Edge)(P:Point→Bool)t:=
 (Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (w,s) (fun n z=>
  let r:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>E e.1 (e.1+d))∪j (n+1)
  let ok(g:Finset Edge)e:=isDiag e=false∨oppDiag e∉g
  let f:=r.filter fun e=>e∉z.1∧ok z.1 e
  let a:=f.filter (ok f)
  let v:=(V a\V z.1).filter fun p=>P p∧(neighbors a p).card=1
  (z.1∪a,v.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) t).2
let R(o:Bool)(h:ℕ)(c:ℤ):=
 let P(p:Point):=decide (c=0∨p.1+p.2<c)
 let m(p:Point):=if o then p.swap else (p.1,2*(h:ℤ)-p.2)
 let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
 let roof:=(range (2*h)).biUnion fun i=>let p:=lip i;let q:=lip (i+1);{E p q,E (m p) (m q)}
 let back:=(range h).biUnion fun i=>
  let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
  {E p (p+(1,if o then 0 else -1)),E p (p+(if o then 0 else 1,1))}
 let jets(t:ℕ):Finset Edge:=
  if 3≤t∧t≤2*h∧t%2=o.toNat then
   let p:=lip (if o then t-1 else t-2)
   let q:=p+(if o then 1 else 0,if o then -1 else 1)
   {(p,q),(m p,m q)}
  else ∅
 run (back∪roof) ∅ (fun t=>((jets t).filter fun z=>P z.1).image fun z=>E z.1 z.2) P
let D(d:ℤ):=run (({-1,1}:Finset ℤ).biUnion fun i=>
 {E (-3,i) (-2,2*i),E (-3,i) (-2,0),E (-2,2*i) (-1,i)})
 {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun (x,y)=>decide
 (-4<x-|y|∧x+|y|<d-2∧(x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point)))
∀ k:ℕ,let L:ℕ:=2^k;let b:ℤ:=L;4≤L→
(∀ j<k,let h:ℕ:=2^j;let w:=h-2
 (2≤h→R false h 0 (2*h)=∅)∧(8≤h→R false h (h+2) (2*h-4)=∅)∧
 (4≤h→∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ),R true w c (2*w)=∅))→
(∀ h:ℕ,4≤h→(h=L∨h+2=L)→∀ c:ℤ,c=0∨(h:ℤ)+7<3*(c-h)→
 ∀ p u:Point,p.1<p.2→p.1≤2*((h:ℤ)+1-p.2)→(p,u)∉R true h c (2*h))∧
D b (2*L-4)=∅∧∀ p u:Point,(p,u)∈D (16*b+20) (2*L-2)→
p.1=2*b-2∨|p.1-(3*b-2)|=|p.2|

def H3 : Prop :=
let E:=mkEdge
let V(S:Finset Edge):=S.biUnion fun e=>{e.1,e.2}
let X(n:ℕ):=Nat.rec (motive:=fun _=>Finset Edge) (∅:Finset Edge) (fun k s=>if k=0 then {E (0,0) (1,0),E (0,0) (-1,0),E (0,0) (0,1),E (0,0) (0,-1)} else step (fun _=>true) s) n
let run(w s:Finset Edge)(jets:ℕ→Finset Edge)(P:Point→Bool):=
 Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (w,s) fun n z=>
  let r:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>E e.1 (e.1+d))∪jets (n+1)
  let ok(g:Finset Edge)e:=isDiag e=false∨oppDiag e∉g
  let f:=r.filter fun e=>e∉z.1∧ok z.1 e
  let a:=f.filter (ok f)
  let v:=(V a\V z.1).filter fun p=>P p∧(neighbors a p).card=1
  (z.1∪a,v.biUnion fun p=>(neighbors a p).image fun u=>(p,u))
let room(h:ℕ)(v:Bool):=
 let m(p:Point):Point:=(p.1,2*(h:ℤ)-p.2)
 let pair(p q:Point):Finset Edge:={E p q,E (m p) (m q)}
 let links n(f:ℕ→Point):=(range n).biUnion fun i=>pair (f i) (f (i+1))
 let roof(i:ℕ):Point:=(i+1,(i:ℤ)/2)
 let back(i:ℕ):Point:=if v then (1-(i:ℤ)/2,((i:ℤ)+1)/2) else (1-(i:ℤ)%2,i)
 run (links (if v then 2*h-1 else h) back∪links (2*h) roof) ∅ (fun t=>
  if 4≤t∧t≤2*h∧t%2=0 then let p:=roof (t-2);pair p (p+(0,1)) else ∅) (fun _=>true)
let pulse(d:ℤ):=run (({-1,1}:Finset ℤ).biUnion fun i=>
 {E (-3,i) (-2,2*i),E (-3,i) (-2,0),E (-2,2*i) (-1,i)})
 {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun (x,y)=>decide
 (-4<x-|y|∧x+|y|<d-2∧(x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point)))
∀ k:ℕ,let d:ℕ:=2^k;let b:ℤ:=d;let n:=2*d-1
 (∀ j<k,let w:=2^j;2≤w→∀ p q,(p,q)∈(room w true 0).1→
  let a:Point:=(2*(b-w),b-w);(p+a,q+a)∈(room d false (2*(d-w)+2)).1)∧
 ((8≤d→(∀ p u,(p,u)∈(room (2*d) false (2*d+2)).2→p.2<2*b→(p,u)=((b-1,2*b-1),(b,2*b-1)))∧
  (∀ p,p∉V (X (n-1))→(neighbors (X n) p).card=1→|p.1|=n∨|p.2|=n)∧
  (∀ p u,(p,u)∈(pulse (16*b+20) (2*d-2)).2→p.1=2*b-2∨p.1+p.2=3*b-2∨p.1-p.2=3*b-2)∧
  (pulse b (2*d-4)).2=∅∧(room d true (2*d)).2=∅)→∀ v,(room (2*d) v (4*d)).2=∅)

def H4 : Prop :=
let E:=mkEdge
let V(S:Finset Edge):=S.biUnion fun e=>{e.1,e.2}
let R(o:Bool)(h:ℕ)(P:Point→Bool)t:=
 let b:ℤ:=o.toNat
 let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
 let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
 let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
 let und(s:Finset Edge):=s.image fun z=>E z.1 z.2
 let U:=(range (2*h)).biUnion fun i=>und (pair (lip i) (lip (i+1)))
 let B:=(range h).biUnion fun i=>
  let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
  {E p (p+(1,b-1)),E p (p+(1-b,1))}
 Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (B∪U,∅) (fun n z=>
  let j:=n+1
  let p:=lip (j+o.toNat-2)
  let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then pair p (p+(b,1-2*b)) else ∅
  let A:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun v=>E e.1 (e.1+v))∪und (J.filter fun e=>P e.1)
  let ok(g:Finset Edge)e:=isDiag e=false∨oppDiag e∉g
  let f:=A.filter fun e=>e∉z.1∧ok z.1 e
  let a:=f.filter (ok f)
  let N:=neighbors a
  let v:=(V a\V z.1).filter fun p=>P p∧(N p).card=1
  (z.1∪a,v.biUnion fun p=>(N p).image fun u=>(p,u))) t
let cp(c:ℤ)(p:Point):=decide (p.1+p.2<c)
let S o h c:=R o h (fun p=>c=0||cp c p)
let Q o h c:=(S o h c (2*h-if o||c=0 then 0 else 4)).2=∅
let F(h:ℕ):=let w:=h-2;let a:ℤ:=2*w+2
 (2≤h→Q true h 0)∧(4≤h→∀e∈({0,a,a+2}:Finset ℤ),Q true w e)∧(8≤h→∀e∈({-1,1,2}:Finset ℤ),Q false h (h+e))
(∀k T:ℕ,∀c,let d:ℕ:=2^k
 8≤d→5<c→c<2*(d:ℤ)→c+2≤T→
 (∀n∈[T-1,T],∀a i j:ℕ,i&&&j=0→let h:=2^a;let U:=2*h*i;let W:=2*h*j;let r:=U+W+h;
  2≤h→ r+h≤2*d→(3≤ r→2*r-2<n→(R false h (fun p=>decide (W+(h:ℤ)<U+p.2∧p.1+p.2<c-3*U-W-h+3)) (n-(2*r-2))).2=∅)∧
  (2*r+2<n→(R true h (cp (c-3*(U:ℤ)-3*W-2*h-2)) (n-(2*r+2))).2=∅))→(R false d (cp c) T).2=∅)→
∀k:ℕ,(∀j<k,let h:=2^j;F h∧(2≤h→Q false h 0)∧∀l<j,let d:ℕ:=2^l;2≤d→
 let p(i:ℤ):Point:=(2*(h:ℤ)-2*d+1-i/2,(h:ℤ)-d+(i+1)/2)
 ∀i:ℕ,i<2*d-1→E (p i) (p (i+1))∈(S false h 0 (2*(h-d)+2)).1)→
 (∀i≤k,∀h∈[(2:ℕ)^i,2^i-2],4≤h→∀c:ℤ,c=0∨(h:ℤ)+7<3*(c-h)→∀p u:Point,p.1<p.2→p.1≤2*((h:ℤ)+1-p.2)→(p,u)∉(S true h c (2*h)).2)→F (2^k)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a194697_R1_H1_R1.H1 := by
  intro joint diamond straight cages
  let run (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
    Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
      let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))
  let room (h:ℕ) (v:Bool) :=
    let m (p:Point) : Point := (p.1,2*(h:ℤ)-p.2)
    let pair (p q : Point) : Finset Edge := {mkEdge p q,mkEdge (m p) (m q)}
    let links n (f:ℕ→Point) := (Finset.range n).biUnion fun i=>pair (f i) (f (i+1))
    let roof (i:ℕ) : Point := (i+1,(i:ℤ)/2)
    let back (i:ℕ) : Point := if v then (1-(i:ℤ)/2,((i:ℤ)+1)/2) else (1-(i:ℤ)%2,i)
    run (links (if v then 2*h-1 else h) back ∪ links (2*h) roof) ∅ (fun t=>
      if 4≤t ∧ t≤2*h ∧ t%2=0 then let p:=roof (t-2); pair p (p+(0,1)) else ∅) (fun _=>true)
  let pulse (d:ℤ) := run (({-1,1}:Finset ℤ).biUnion fun i=>
    {mkEdge (-3,i) (-2,2*i),mkEdge (-3,i) (-2,0),mkEdge (-2,2*i) (-1,i)})
    {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun (x,y)=>decide
    (-4<x-|y| ∧ x+|y|<d-2 ∧ (x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point)))
  let B (o:Bool) (h:ℕ) (c:ℤ) t :=
     let P (p:Point) := decide (c=0 ∨ p.1+p.2<c)
     let m (p:Point) := if o then p.swap else (p.1,2*(h:ℤ)-p.2)
     let lip (i:ℕ):Point := if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
     let roof := (Finset.range (2*h)).biUnion fun i =>
       let p:=lip i; let q:=lip (i+1); {mkEdge p q,mkEdge (m p) (m q)}
     let back := (Finset.range h).biUnion fun i =>
       let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
       {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
     let jets (t:ℕ):Finset Edge :=
       if 3≤t ∧ t≤2*h ∧ t%2=(o.toNat) then
         let p:=lip (if o then t-1 else t-2)
         let q:=p+(if o then 1 else 0,if o then -1 else 1)
         {(p,q),(m p,m q)}
       else ∅
     Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (back∪roof,∅) (fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ (((jets (n+1)).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2)
      let clear (g : Finset Edge) e := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>P p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) t
  let E:=mkEdge
  let K(o:Bool)(h:ℕ)(P:Point→Bool)t:=
   let b:ℤ:=o.toNat
   let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
   let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
   let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
   let und(s:Finset Edge):=s.image fun z=>E z.1 z.2
   let U:=(Finset.range (2*h)).biUnion fun i=>und (pair (lip i) (lip (i+1)))
   let B:=(Finset.range h).biUnion fun i=>
    let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
    {E p (p+(1,b-1)),E p (p+(1-b,1))}
   Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (B∪U,∅) (fun n z=>
    let j:=n+1
    let p:=lip (j+o.toNat-2)
    let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then pair p (p+(b,1-2*b)) else ∅
    let A:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun v=>E e.1 (e.1+v))∪und (J.filter fun e=>P e.1)
    let ok(g:Finset Edge)e:=isDiag e=false∨oppDiag e∉g
    let f:=A.filter fun e=>e∉z.1∧ok z.1 e
    let a:=f.filter (ok f)
    let N:=neighbors a
    let v:=(vertices a\vertices z.1).filter fun p=>P p∧(N p).card=1
    (z.1∪a,v.biUnion fun p=>(N p).image fun u=>(p,u))) t
  let cap(c:ℤ)(p:Point):=decide (p.1+p.2<c)
  let S o h c:=K o h (fun p=>c=0 || cap c p)
  have coincide : S=B := by
    funext o h c t
    exact _CCC.compactBoardAgreement o h c t
  have full (o : Bool) (h t : ℕ) : K o h (fun _=>true) t=B o h 0 t := by
    have mask : (fun p : Point=>((0:ℤ)=0 || cap 0 p))=fun _=>true := by
      funext p
      simp
    rw [←coincide]
    change K o h (fun _=>true) t=K o h (fun p=>((0:ℤ)=0 || cap 0 p)) t
    rw [mask]
  have converted := _R2.unpackFixedSnapshots S (cages joint.2)
  rw [coincide] at converted
  have hmain : ∀ k : ℕ, 2 ≤ (2 : ℕ) ^ k → (B true (2 ^ k) 0 (2 * 2 ^ k)).2 = ∅ := by
    apply _R2.assembleChamberObservations B room pulse _ _ _ diamond straight converted
    · exact _CCC.straightAgreement
    · intro h d i bound z turn
      obtain ⟨a,b,mem,moved⟩ := _R2.lowerRearPreimage h d i bound z turn
      exact ⟨a,b,Finset.mem_union_left _ mem,moved⟩
    · dsimp only
      intro k early
      obtain ⟨shell,west⟩ := joint.1 k (by
        intro j small
        try dsimp only
        intro size o
        change (K o (2^j) (fun _=>true) (2*2^j)).2=∅
        rw [full]
        exact early j small size o)
      refine ⟨shell,?_⟩
      intro wide p u live low
      have obs := (congrArg (fun z : Finset Edge × Finset Edge => (p,u)∈z.2)
        (full false (2*2^k) (2*2^k+2))).mpr live
      have pair := west wide p u obs low
      exact ⟨congrArg Prod.fst pair,congrArg Prod.snd pair⟩
  intro k
  cases k with
  | zero => exact base_zero
  | succ k =>
    have hge : 2 ≤ (2 : ℕ) ^ (k + 1) := by
      rw [pow_succ]
      have : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow k 2 (by decide)
      omega
    have heq := congrArg Prod.snd (chamber_true_eq_C (2 ^ (k + 1)) (2 * 2 ^ (k + 1)))
    have hb := hmain (k + 1) hge
    exact heq.symm.trans hb

end OMA.R_oeis_a194697_R1_H1_R1_H1_R1
