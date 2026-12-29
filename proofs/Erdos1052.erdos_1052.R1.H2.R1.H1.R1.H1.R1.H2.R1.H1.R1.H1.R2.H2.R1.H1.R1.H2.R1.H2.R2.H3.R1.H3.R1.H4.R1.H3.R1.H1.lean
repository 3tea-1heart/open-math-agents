import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-!
The eight exact prefixes for the smaller group above 127.
The 20 checks form a forest. Each node depends only on the states certified
by its children. The imported soundness theorem handles the frontier.
-/
namespace Post127Group2

open Finset
open scoped BigOperators
open private SharpCheck.Refuted SharpCheck.Inv SharpCheck.tablesOf SharpCheck.cfgOf
  BalanceProfile.sharpCfg FastSharp.runOf from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ

private abbrev Covers (s : State) := SharpCheck.Refuted (SharpCheck.cfgOf 12 8 88 (SharpCheck.tablesOf 8 88)) s
private def Closed (xs : List State) : Prop := ∀ s ∈ xs, Covers s

private theorem empty : Closed [] := by
  intro s h
  exact False.elim (List.not_mem_nil h)

private theorem add {s : State} {xs : List State} (h : Covers s) (hs : Closed xs) :
    Closed (s :: xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private theorem node {s : State} {xs : List State} (h : Closed xs)
    (ok : FastSharp.runOf 12 8 88 (SharpCheck.tablesOf 8 88) xs
      s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ≠ 0) : Covers s := by
  rw [FastSharp.runOf_eq] at ok
  exact SharpCheck.refuted_of_run (C := SharpCheck.cfgOf 12 8 88 (SharpCheck.tablesOf 8 88)) (by decide) h ok

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block0 : Covers (5463938752781786078527881216, 3411147954067491260253578251, [15607, 14591, 8191, 137, 127, 47, 43], 15607, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block1 : Covers (116087890308644962464235002714944176128, 72473391270397517312524072419992654113, [144383, 131071, 16381, 15607, 137, 127, 43, 19], 144383, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block2 : Covers (804021846663376568485670176161792, 501952385463645424409550102297311, [131071, 16381, 15607, 137, 127, 47, 43, 19], 131071, 5) :=
  node (add block1 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block3 : Covers (374447557071120208232448, 233784384488211312470261, [15607, 8191, 137, 127, 47, 43, 19], 15607, 5) :=
  node (add block2 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block4 : Covers (23990745583746809856, 14979456941642295923, [8191, 1951, 137, 127, 47, 43, 19], 8191, 5) :=
  node (add block3 (add block0 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block5 : Covers (2736521232777216, 1708789403667469, [1823, 137, 127, 61, 47, 43], 1823, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block6 : Covers (2928557810515968, 1828770228499853, [1951, 137, 127, 47, 43, 19], 1951, 5) :=
  node (add block4 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block7 : Covers (1500285763584, 937350194003, [137, 127, 61, 47, 43, 19], 137, 5) :=
  node (add block5 (add block6 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block8 : Covers (3537897678711226034271096110447608376901475194657275117568, 2208693792383972312580870678363022020383467302002687739727, [1048447, 524287, 131071, 116447, 15583, 1471, 761, 751, 43], 1048447, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block9 : Covers (49104187434418898884641393844468272070656, 30655847508252666651428683437834355728433, [116447, 15583, 8191, 1471, 761, 751, 43], 116447, 6) :=
  node (add block8 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block10 : Covers (27058739111047558557128152055808, 16894056879379829054863223579633, [8191, 1471, 1213, 761, 751, 487, 43], 8191, 5) :=
  node (add block9 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block11 : Covers (1848379380026025443328, 1155908753323983576581, [761, 751, 607, 487, 43, 23], 761, 5) :=
  node (add block10 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block12 : Covers (2992222110744576, 1875938784977639, [563, 487, 127, 43, 23, 19], 563, 5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block13 : Covers (5305358352384, 3332040470653, [487, 127, 47, 43, 23, 19], 487, 4) :=
  node (add block12 (add block11 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block14 : Covers (6131602685952, 3852030359297, [563, 127, 61, 43, 23, 19], 563, 5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block15 : Covers (6609954668544, 4153077136933, [607, 127, 61, 47, 43, 23], 607, 4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block16 : Covers (7436199002112, 4673067025577, [683, 127, 61, 47, 43, 23], 683, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block17 : Covers (8175470247936, 5138321136469, [751, 127, 61, 43, 23, 19], 751, 4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block18 : Covers (8284186607616, 5206740858659, [761, 61, 47, 43, 23, 19], 761, 5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block19 : Covers (8414646239232, 5288844525287, [773, 127, 61, 47, 23, 19], 773, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem original : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro p hp high residue far T allowed balance W listed fixed
  have above : (2:ℕ)^88 < p := lt_of_le_of_lt (by decide : (2:ℕ)^88 ≤ 2^128) far
  have normalized : (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4=12 by decide, show (9:ℕ)^4=3^8 by decide] using balance
  have profile := BalanceProfile.extract (s:=12) (v:=8) (B:=2^88) hp high residue (by omega) above allowed normalized
  have cuts := BalanceProfile.sharp_cuts (s:=12) (v:=8) (bits:=88) profile (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply block7 T profile cuts
    unfold SharpCheck.Inv
    rw [fixed]
    decide +kernel
  · apply block13 T profile cuts
    unfold SharpCheck.Inv
    rw [fixed]
    decide +kernel
  · apply block14 T profile cuts
    unfold SharpCheck.Inv
    rw [fixed]
    decide +kernel
  · apply block15 T profile cuts
    unfold SharpCheck.Inv
    rw [fixed]
    decide +kernel
  · apply block16 T profile cuts
    unfold SharpCheck.Inv
    rw [fixed]
    decide +kernel
  · apply block17 T profile cuts
    unfold SharpCheck.Inv
    rw [fixed]
    decide +kernel
  · apply block18 T profile cuts
    unfold SharpCheck.Inv
    rw [fixed]
    decide +kernel
  · apply block19 T profile cuts
    unfold SharpCheck.Inv
    rw [fixed]
    decide +kernel


end Post127Group2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1.H1 := Post127Group2.original
