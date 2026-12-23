import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Exclude the required original-set windows using certified cuts and finite frontiers. -/
namespace WindowCover

open Finset
open scoped BigOperators
open private SharpCheck.Inv SharpCheck.cfgOf SharpCheck.CutOK SharpCheck.run SharpCheck.tablesOf
  BalanceProfile.sharpCfg FastSharp.runOf K4Split.tab_12_8_66 K4Split.tab_12_8_66_ok from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ

private abbrev Allowed (T : Finset ℕ) : Prop :=
  ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)

private abbrev Balance (p : ℕ) (T : Finset ℕ) : Prop :=
  (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r)

private def Covers (st : State) : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
    ∀ T : Finset ℕ, Allowed T → Balance p T →
    SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

theorem of_check_at {bits : ℕ} {table : List (List (ℕ × ℕ) × ℕ)}
    {st : State} {frontier : List State}
    (belowBound : (2:ℕ)^bits ≤ 2^88) (tableEq : SharpCheck.tablesOf 8 bits = table)
    (covered : ∀ s ∈ frontier, Covers s)
    (checked : FastSharp.runOf 12 8 bits table frontier
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) : Covers st := by
  intro p prime high residue far T allowed balance inv
  have above : (2:ℕ)^bits < p := lt_of_le_of_lt belowBound far
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [Balance, show 3*4=12 by decide, show (9:ℕ)^4=3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high residue (by omega : 12 ≤ p) above allowed normalized
  let cfg := SharpCheck.cfgOf 12 8 bits table
  have cuts : SharpCheck.CutOK cfg T := by
    have canonical := BalanceProfile.sharp_cuts (bits := bits) profile (by decide)
    unfold BalanceProfile.sharpCfg at canonical
    rwa [tableEq] at canonical
  refine SharpCheck.run_sound (C := cfg) profile (by change (2:ℕ) ≤ 8; decide) cuts frontier
    (fun s mem inv' ↦ covered s mem p prime high residue far T allowed balance inv')
    96 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ?_ inv
  rw [← FastSharp.runOf_eq 12 8 bits table]
  exact checked

private def Closed (xs : List State) : Prop := ∀ st ∈ xs, Covers st

private theorem empty : Closed [] := by
  intro st h
  exact False.elim (List.not_mem_nil h)

private theorem add {s : State} {xs : List State} (hs : Covers s) (h : Closed xs) :
    Closed (s :: xs) := by
  intro st hst
  rcases List.mem_cons.mp hst with rfl | rest
  · exact hs
  · exact h st rest

private theorem node {s : State} {xs : List State} (h : Closed xs)
    (ok : FastSharp.runOf 12 8 66 K4Split.tab_12_8_66 xs
      s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ≠ 0) : Covers s :=
  of_check_at (by decide) K4Split.tab_12_8_66_ok h ok

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c0 : Covers (165501705827590032002627802954958110720,103322928825687726091434115997956785505,[48767, 6007, 3061, 191, 73, 61, 43],48767,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : Covers (3393653744824270669345222337495040,2118705863097744911342385547562015,[6007, 3061, 191, 127, 73, 61, 43],6007,5) :=
  node (add c0 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : Covers (22104250923256294522336500826052082857410560,13799649911231532097338495054267240627824065,[131071, 48767, 6121, 751, 191, 73, 61, 43],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : Covers (114198554295820180873176338678824304640,71293829061466169085839187443521977535,[33023, 6121, 751, 191, 127, 73, 61],33023,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : Covers (228397108591640361746352677357648609280,142589817037296916379869206706910215615,[66047, 6121, 751, 191, 127, 73, 61],66047,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : Covers (108001733520078000515717157510205931520,67425054520142020007868566243183080895,[31231, 6121, 751, 191, 127, 73, 43],31231,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : Covers (3458047307891841717332132348559360,2158914364578208190831819866260545,[6121, 751, 191, 127, 73, 61, 43],6121,5) :=
  node (add c3 (add c4 (add c5 (add c2 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exclude : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro p prime high residue far T allowed balance z member window
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · apply c1 p prime high residue far T allowed balance
    unfold SharpCheck.Inv
    rw [window]
    decide +kernel
  · apply c6 p prime high residue far T allowed balance
    unfold SharpCheck.Inv
    rw [window]
    decide +kernel

end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := WindowCover.exclude
