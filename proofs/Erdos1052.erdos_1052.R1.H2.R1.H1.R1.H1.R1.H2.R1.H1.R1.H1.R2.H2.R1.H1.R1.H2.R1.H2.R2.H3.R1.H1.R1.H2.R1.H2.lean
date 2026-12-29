import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1
import Mathlib

/-! The unique H2 state in the 991, 1531, 2207 branch. Paths name states
    relative to that root. A checked frontier consists only of earlier
    blocks. Each invocation of of_check verifies the search in the kernel. -/
open private Profile267Arm991.Covers Profile267Arm991.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1

namespace Window2207

open Profile267Arm991

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := Profile267Arm991.Covers s

private def step (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (rs : List ℕ) : State :=
  rs.foldl step
    (22568484957666818434007040, 14094592797947315454117185, [2207, 1531, 991, 127, 73, 43], 2207, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem cons {s : State} {ss : List State} (h : Covers s)
    (hs : ∀ t ∈ ss, Covers t) : ∀ t ∈ s :: ss, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block0 : Covers (walk [5503, 7927, 35311, 70621, 131071]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block1 : Covers (walk [5503, 8191, 18541, 131071, 524287, 1048447]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block2 : Covers (walk [5503, 8191, 35311, 48991, 131071, 262111, 524287]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block3 : Covers (walk [5503, 8191, 35311, 48991, 131071, 282487, 524287, 1048447]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block4 : Covers (walk [5503, 8191, 35311, 48991, 131071, 282487]) :=
  of_check (cons block3 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block5 : Covers (walk [5503, 8191, 35311, 48991, 131071, 262111]) :=
  of_check (cons block2 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block6 : Covers (walk [5503, 8191, 35311, 48991, 131071]) :=
  of_check (cons block5 (cons block4 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block7 : Covers (walk [5503, 8191, 35311, 70621, 131071, 141241, 262111, 524287]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block8 : Covers (walk [5503, 8191, 35311, 70621, 131071, 141241, 282481, 524287, 1048447, 1048573]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block9 : Covers (walk [5503, 8191, 35311, 70621, 131071, 141241, 282481, 524287, 1048447, 1397761]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block10 : Covers (walk [5503, 8191, 35311, 70621, 131071, 141241, 282481, 524287, 1048447]) :=
  of_check (cons block8 (cons block9 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block11 : Covers (walk [5503, 8191, 35311, 70621, 131071, 141241, 282481, 524287]) :=
  of_check (cons block10 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block12 : Covers (walk [5503, 8191, 35311, 70621, 131071, 141241, 262111]) :=
  of_check (cons block7 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block13 : Covers (walk [5503, 8191, 35311, 70621, 131071, 149503, 262111]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block14 : Covers (walk [5503, 8191, 35311, 70621, 131071, 149503]) :=
  of_check (cons block13 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block15 : Covers (walk [5503, 8191, 35311, 70621, 131071, 141241]) :=
  of_check (cons block12 (cons block11 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block16 : Covers (walk [5503, 8191, 35311, 70621, 131071, 195967]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block17 : Covers (walk [5503, 8191, 35311, 70621, 141241]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block18 : Covers (walk [5503, 8191, 35311, 70621, 74167]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block19 : Covers (walk [5503, 8191, 35311, 48991]) :=
  of_check (cons block6 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block20 : Covers (walk [5503, 8191, 35311, 70621]) :=
  of_check (cons block18 (cons block15 (cons block14 (cons block16 (cons block17 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block21 : Covers (walk [5503, 8191, 18541]) :=
  of_check (cons block1 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block22 : Covers (walk [5503, 8191, 35311]) :=
  of_check (cons block19 (cons block20 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block23 : Covers (walk [5503, 8191]) :=
  of_check (cons block21 (cons block22 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block24 : Covers (walk [5503, 7927]) :=
  of_check (cons block0 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block25 : Covers (walk [6143, 8191, 24571, 35311, 131071, 282487]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block26 : Covers (walk [6143, 8191, 24571, 35311, 131071, 262111]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block27 : Covers (walk [6143, 8191, 24571, 35311, 131071]) :=
  of_check (cons block26 (cons block25 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block28 : Covers (walk [6143, 8191, 24571, 35311]) :=
  of_check (cons block27 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block29 : Covers (walk [6143, 8191, 35311, 48991, 70621, 131071, 141241, 282481, 524287]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block30 : Covers (walk [6143, 8191, 35311, 48991, 70621, 131071, 141241]) :=
  of_check (cons block29 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block31 : Covers (walk [6143, 8191, 35311, 48991, 70621, 131071]) :=
  of_check (cons block30 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block32 : Covers (walk [6143, 8191, 35311]) :=
  of_check (cons block31 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block33 : Covers (walk [6143, 8191, 16381]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block34 : Covers (walk [6143, 8191, 18541]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block35 : Covers (walk [6143, 7927]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block36 : Covers (walk [6143, 8191]) :=
  of_check (cons block33 (cons block34 (cons block28 (cons block32 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block37 : Covers (walk [7927, 8191, 9343, 131071, 524287]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block38 : Covers (walk [7927, 8191, 16381, 35311, 48991, 131071, 524287, 1048573, 4194271]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block39 : Covers (walk [7927, 8191, 16381, 35311, 48991, 131071, 524287, 1129951, 4194271]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block40 : Covers (walk [7927, 8191, 16381, 35311, 48991, 131071, 524287, 1129951]) :=
  of_check (cons block39 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block41 : Covers (walk [7927, 8191, 16381, 35311, 70621, 131071, 141241, 524287, 3135487]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block42 : Covers (walk [7927, 8191, 16381, 35311, 70621, 131071, 195967, 524287]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block43 : Covers (walk [7927, 8191, 16381, 35311, 70621, 131071, 149503]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block44 : Covers (walk [7927, 8191, 16381, 35311, 70621, 131071]) :=
  of_check (cons block41 (cons block43 (cons block42 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block45 : Covers (walk [7927, 8191, 16381, 35311, 48991]) :=
  of_check (cons block38 (cons block40 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block46 : Covers (walk [7927, 8191, 16381, 35311, 70621]) :=
  of_check (cons block44 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block47 : Covers (walk [7927, 8191, 18371, 35311, 70621]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block48 : Covers (walk [7927, 8191, 18541, 35311, 48991, 131071]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block49 : Covers (walk [7927, 8191, 18541, 35311, 70621, 131071, 141241, 262111]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block50 : Covers (walk [7927, 8191, 18541, 35311, 70621, 131071]) :=
  of_check (cons block49 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block51 : Covers (walk [7927, 8191, 25111, 35311, 50221]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block52 : Covers (walk [7927, 8191, 9343]) :=
  of_check (cons block37 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block53 : Covers (walk [7927, 8191, 25111]) :=
  of_check (cons block51 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block54 : Covers (walk [7927, 8191, 16381]) :=
  of_check (cons block45 (cons block46 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block55 : Covers (walk [7927, 8191, 18541]) :=
  of_check (cons block48 (cons block50 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block56 : Covers (walk [7927, 8191, 18371]) :=
  of_check (cons block47 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block57 : Covers (walk [8191, 9343, 16381]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block58 : Covers (walk [6277]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block59 : Covers (walk [3061]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block60 : Covers (walk [7927]) :=
  of_check (cons block52 (cons block54 (cons block56 (cons block55 (cons block53 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block61 : Covers (walk [5503]) :=
  of_check (cons block24 (cons block23 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block62 : Covers (walk []) :=
  of_check (cons block59 (cons block61 (cons block35 (cons block36 (cons block58 (cons block60 (cons block57 empty))))))) (by decide +kernel)

end Window2207

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1.H2 := by
  intro p prime high mod3 far T allowed balance st member inv
  obtain rfl := List.mem_singleton.mp member
  exact Window2207.block62 p prime high mod3 far T allowed balance inv
