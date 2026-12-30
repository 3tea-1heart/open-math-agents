import OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step opg-chords-of-longest-cycles.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction opg-chords-of-longest-cycles.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-chords-of-longest-cycles.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean
-- Credit: @bigdegenenergy for the Boolean checker and state split,
-- following the rim labelling of @William7743.
-- Independent enumeration by @Rahpaka (team note #3325063).
/- Isolate each search subtree in a separate theorem so that the kernel
can release its intermediate reductions before checking the next one.
Each call uses the very definition in the reduction. -/
open private OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree from OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1


set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch1 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 3 15 4 819718 1577544 3703304 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch2 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 4 15 4 1081862 1609792 2097160 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch3 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 5 15 4 1344006 1609800 3703304 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch4 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 6 15 4 1606150 1610304 2097160 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch5 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 7 15 4 1868294 1610312 3703304 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch6 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 16 31 4 4227590 135794752 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch7 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 17 31 4 4489734 135794760 1606144 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch8 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 18 31 4 4751878 135795264 2097160 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch9 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 19 31 4 5014022 135795272 3703304 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch10 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 20 31 4 5276166 135827520 2097160 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch11 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 21 31 4 5538310 135827528 3703304 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch12 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 22 31 4 5800454 135828032 2097160 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch13 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 23 31 4 6062598 135828040 3703304 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch14 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 48 63 4 12616198 8725729344 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch15 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 49 63 4 12878342 8725729352 1606144 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch16 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 50 63 4 13140486 8725729856 2097160 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch17 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 51 63 4 13402630 8725729864 3703304 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch18 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 52 63 4 13664774 8725762112 2097160 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch19 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 53 63 4 13926918 8725762120 3703304 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch20 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 54 63 4 14189062 8725762624 2097160 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch21 : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.checkTree 15 55 63 4 14451206 8725762632 3703304 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  exact ⟨branch1, branch2, branch3, branch4, branch5, branch6, branch7, branch8, branch9, branch10, branch11, branch12, branch13, branch14, branch15, branch16, branch17, branch18, branch19, branch20, branch21⟩
