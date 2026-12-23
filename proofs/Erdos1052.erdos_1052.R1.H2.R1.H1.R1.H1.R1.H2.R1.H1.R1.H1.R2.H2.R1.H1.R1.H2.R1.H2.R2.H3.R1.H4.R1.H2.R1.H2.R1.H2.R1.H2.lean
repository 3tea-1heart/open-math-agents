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
private theorem c0 : Covers (49977113495647605274489340051583147907684409413352816640,31200473535886488426328869285822451470757533201722010245,[1048573, 223087, 131071, 5503, 3061, 751, 127, 61],1048573,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : Covers (47661980456932562961211454843991123094492529295360,29755175401127521332638613893188601528703803361065,[524287, 223087, 131071, 5503, 3061, 751, 127, 61],524287,5) :=
  node (add c0 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : Covers (64363387395460557556622461555381981492232244787496878080,40181818840486170466846835747222491227499202425718451845,[776221, 524287, 131071, 5503, 3061, 751, 73, 61],776221,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : Covers (82918787918225143781833626920368118260281523568640,51765951759210547597716160406923403550663023063945,[524287, 388111, 131071, 5503, 3061, 751, 73, 61],524287,5) :=
  node (add c2 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : Covers (60922647630854981697392750485713456998645760,38033743183244836724586073438893753389479655,[149503, 131071, 5503, 3061, 751, 191, 127, 61],149503,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : Covers (79491536806012835707899444983071325741383680,49626297241518588554756292059680697828399335,[195071, 131071, 5503, 3061, 751, 191, 73, 61],195071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : Covers (77731958517338072417490212476935632333045760,48527792843177075642127363776575052944110905,[190753, 131071, 5503, 3061, 191, 73, 61],190753,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : Covers (203631863314090623755668919431699774077665280,127127079990652097981175169355952966830165735,[499711, 131071, 5503, 3061, 751, 191, 127, 73],499711,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : Covers (158155036770296371043841604080902325172961280,98735905637962695236990732951462469125999735,[388111, 131071, 5503, 3061, 751, 73, 61],388111,5) :=
  node (add c3 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : Covers (117516031774243385072111187366705837857832960,73364982377702760139571149853370817199108455,[288383, 131071, 5503, 3061, 191, 127, 73, 61],288383,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : Covers (152723897485567967816751689573774830558248960,95345246392688104199584907069750557357172455,[374783, 131071, 5503, 3061, 751, 191, 127, 73],374783,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : Covers (407498445732923411396302108878113341440,254401203877145185879788856671061807385,[131071, 5503, 3061, 751, 191, 127, 73, 61],131071,5) :=
  node (add c4 (add c5 (add c6 (add c7 (add c8 (add c9 (add c10 (add c1 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : Covers (3108966413367640772982041235947520,1940941961815696728336465401736935,[5503, 3061, 751, 191, 127, 73, 61],5503,5) :=
  node (add c11 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exclude : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro p prime high residue far T allowed balance z member window
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl
  · apply c12 p prime high residue far T allowed balance
    unfold SharpCheck.Inv
    rw [window]
    decide +kernel

end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := WindowCover.exclude
