import OMAReductions.R_oeis_a402155_R1
import Mathlib

/-!
# Eliminate the trajectory by reading bounded digits from the top down
Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex (GPT-6).
Sources: Alper Ferudun https://oeis.org/A402155/a402155.txt sections 2.8 and 3.7,
and @kamn on the two-site score https://github.com/lefttosolve2/open-math-agents/pull/188176.

H1 removes q by the fixed-target difference estimate and q(0)+q(1)=1/2.
H2 describes precisely the range of a finite digit computation. Write each
departure count as 4b+d. At a positive height the balance equation solves
for b one level down, with a known correction from the digits. After H+1
iterations a point input n at the origin is equivalent to the bottom test.
For the converse, even signed integer balance tables give the same exit
counts by a positive-part cut. This avoids a reachability hypothesis on d.
H3 is the remaining open estimate, using only finite arrays, addition, integer
floor division and iteration. H is arbitrary. No truncation of a walk is made.
For the independent proofs of the array representation see Readout.lean and Reverse.lean:
https://github.com/Magicalliuning/math-research-supplements/tree/a7bc860bb991f378534a4d3828b5bc4f28ca5e57/increments/rotor
-/

namespace OMA.R_oeis_a402155_R1_H4_R2

open OMA.S_oeis_a402155

def H1 : Prop :=
  ∀ m : ℤ, ∃ C : ℝ, ∀ n : ℕ,
    |4*((c n m:ℝ)-n*q m) - (2*((c n 0:ℝ)+c n 1)-n)| ≤ C

def H2 : Prop :=
  let A (d : ℤ × ℤ → ℤ) (x y : ℤ) : ℤ :=
    (d (x,y+1)+3)/4 + (d (x-1,y)+2)/4 + (d (x,y-1)+1)/4 + d (x+1,y)/4
  let F (d b : ℤ × ℤ → ℤ) (v : ℤ × ℤ) : ℤ :=
    let x := v.1
    let y := v.2+1
    4*b (x,y) - b (x,y+1) - b (x-1,y) - b (x+1,y) + d (x,y) - A d x y
  let B (H : ℕ) (d : ℤ × ℤ → ℤ) := (F d)^[H+1] (fun _ => 0)
  let accept (n H : ℕ) (d : ℤ × ℤ → ℤ) : Prop :=
    ((∀ v, 0 ≤ d v ∧ d v < 4) ∧
     (∀ v, d v ≠ 0 → -(H:ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H)) ∧
    ∀ x : ℤ, B H d (x,0) = if x=0 then (n:ℤ) else 0
  let X (H : ℕ) (d : ℤ × ℤ → ℤ) (m : ℤ) := B H d (m,1) + (d (m,1)+3)/4
  ∀ (n : ℕ) (v : ℤ → ℤ), (∀ m, v m = (c n m : ℤ)) ↔
    ∃ (H : ℕ) (d : ℤ × ℤ → ℤ), accept n H d ∧ v = X H d

def H3 : Prop :=
  let A (d : ℤ × ℤ → ℤ) (x y : ℤ) : ℤ :=
    (d (x,y+1)+3)/4 + (d (x-1,y)+2)/4 + (d (x,y-1)+1)/4 + d (x+1,y)/4
  let F (d b : ℤ × ℤ → ℤ) (v : ℤ × ℤ) : ℤ :=
    let x := v.1
    let y := v.2+1
    4*b (x,y) - b (x,y+1) - b (x-1,y) - b (x+1,y) + d (x,y) - A d x y
  let B (H : ℕ) (d : ℤ × ℤ → ℤ) := (F d)^[H+1] (fun _ => 0)
  let accept (n H : ℕ) (d : ℤ × ℤ → ℤ) : Prop :=
    ((∀ v, 0 ≤ d v ∧ d v < 4) ∧
     (∀ v, d v ≠ 0 → -(H:ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H)) ∧
    ∀ x : ℤ, B H d (x,0) = if x=0 then (n:ℤ) else 0
  let X (H : ℕ) (d : ℤ × ℤ → ℤ) (m : ℤ) := B H d (m,1) + (d (m,1)+3)/4
  ∃ K : ℤ, ∀ (n H : ℕ) (d : ℤ × ℤ → ℤ), accept n H d →
    |2*(X H d 0 + X H d 1) - n| ≤ K

lemma combine (accept : ℕ → ℕ → (ℤ × ℤ → ℤ) → Prop)
    (X : ℕ → (ℤ × ℤ → ℤ) → ℤ → ℤ)
    (hd : H1)
    (hr : ∀ (n : ℕ) (v : ℤ → ℤ), (∀ m, v m = (c n m : ℤ)) ↔
      ∃ (H : ℕ) (d : ℤ × ℤ → ℤ), accept n H d ∧ v = X H d)
    (hb : ∃ K : ℤ, ∀ (n H : ℕ) (d : ℤ × ℤ → ℤ), accept n H d →
      |2*(X H d 0 + X H d 1) - n| ≤ K) :
    OMA.R_oeis_a402155_R1.H4 := by
  obtain ⟨K,hK⟩ := hb
  intro m
  obtain ⟨C,hC⟩ := hd m
  refine ⟨(C+K)/4,fun n => ?_⟩
  obtain ⟨H,d,ha,e⟩ := (hr n (fun i => (c n i : ℤ))).mp (fun _ => rfl)
  have bound := hK n H d ha
  rw [← e] at bound
  change |2*((c n 0:ℤ)+(c n 1:ℤ))-(n:ℤ)| ≤ K at bound
  have realBound : |2*((c n 0:ℝ)+c n 1)-n| ≤ (K:ℝ) := by exact_mod_cast bound
  have a := abs_le.mp realBound
  have b := abs_le.mp (hC n)
  rw [abs_le]
  constructor <;> linarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a402155_R1.H4 := by
  intro hd hr hb
  let A (d : ℤ × ℤ → ℤ) (x y : ℤ) : ℤ :=
    (d (x,y+1)+3)/4 + (d (x-1,y)+2)/4 + (d (x,y-1)+1)/4 + d (x+1,y)/4
  let F (d b : ℤ × ℤ → ℤ) (v : ℤ × ℤ) : ℤ :=
    let x := v.1
    let y := v.2+1
    4*b (x,y) - b (x,y+1) - b (x-1,y) - b (x+1,y) + d (x,y) - A d x y
  let B (H : ℕ) (d : ℤ × ℤ → ℤ) := (F d)^[H+1] (fun _ => 0)
  let accept (n H : ℕ) (d : ℤ × ℤ → ℤ) : Prop :=
    ((∀ v, 0 ≤ d v ∧ d v < 4) ∧
     (∀ v, d v ≠ 0 → -(H:ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H)) ∧
    ∀ x : ℤ, B H d (x,0) = if x=0 then (n:ℤ) else 0
  let X (H : ℕ) (d : ℤ × ℤ → ℤ) (m : ℤ) := B H d (m,1) + (d (m,1)+3)/4
  exact combine accept X hd hr hb

end OMA.R_oeis_a402155_R1_H4_R2
