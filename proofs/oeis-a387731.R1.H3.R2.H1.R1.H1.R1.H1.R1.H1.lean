import OMAReductions.R_oeis_a387731_R1_H3_R2_H1_R1_H1_R1_H1_R1

/-!
The reverse Yellowstone rule first looks down, then up. A bit mask
records the occupied positions. For a downward move it is enough to
exclude the open gap up to the old term; for an upward move every
smaller position must be unavailable.
-/
open OMA.S_oeis_a387731

private def marks : List ℕ → ℕ
  | [] => 0
  | x::xs => marks xs ||| (1 <<< x)

private theorem marked (l : List ℕ) (k : ℕ) : (marks l).testBit k = true ↔ k ∈ l := by
  induction l with
  | nil => simp [marks]
  | cons x xs ih =>
    rw [marks,Nat.testBit_or,Bool.or_eq_true,ih,Nat.shiftLeft_eq,one_mul,
      Nat.testBit_two_pow,decide_eq_true_eq,List.mem_cons]
    simp only [eq_comm,or_comm]

private def free (l : List ℕ) (p q k : ℕ) : Bool :=
  decide (0 < k) && !(marks l).testBit k && (Nat.gcd k p == 1) &&
    decide (1 < Nat.gcd k q)

private theorem free_iff (l : List ℕ) (p q k : ℕ) : free l p q k = true ↔ ok l p q k := by
  simp only [free,ok,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_iff_eq,
    ← Bool.not_eq_true,marked,and_assoc]

private def choose (c : ℕ) : List ℕ → Bool
  | p::q::t =>
    let f := free (p::q::t) p q
    f c && (if c < p then (List.range p).all fun k => decide (k ≤ c) || !f k
      else decide (p < c) && (List.range c).all fun k => !f k)
  | _ => false

private theorem next_eq (l : List ℕ) (c : ℕ) (hc : choose c l = true) :
    OMA.S_oeis_a387731.next l = c := by
  classical
  rcases l with _|⟨p,_|⟨q,t⟩⟩
  · contradiction
  · contradiction
  simp only [choose,Bool.and_eq_true,free_iff] at hc
  obtain ⟨fc,hc⟩ := hc
  unfold OMA.S_oeis_a387731.next
  dsimp only
  by_cases cp : c < p
  · rw [if_pos cp,List.all_eq_true] at hc
    have inc : c ∈ (Finset.range p).filter (fun k => ok (p::q::t) p q k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr cp,fc⟩
    have ne : ((Finset.range p).filter (fun k => ok (p::q::t) p q k)).Nonempty := ⟨c,inc⟩
    rw [dif_pos ne]
    refine Nat.le_antisymm ?_ (Finset.le_max' _ _ inc)
    have hh := Finset.mem_filter.mp (Finset.max'_mem _ ne)
    have h := hc _ (List.mem_range.mpr (Finset.mem_range.mp hh.1))
    simpa only [(free_iff _ _ _ _).mpr hh.2,Bool.not_true,Bool.or_false,decide_eq_true_eq] using h
  · rw [if_neg cp,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
    have small (k : ℕ) (lt : k < c) (h : ok (p::q::t) p q k) : False := by
      have ns := hc.2 k (List.mem_range.mpr lt)
      rw [(free_iff _ _ _ _).mpr h] at ns
      contradiction
    have empty : ¬ ((Finset.range p).filter (fun k => ok (p::q::t) p q k)).Nonempty := by
      rintro ⟨k,h⟩
      obtain ⟨a,b⟩ := Finset.mem_filter.mp h
      exact small k (lt_trans (Finset.mem_range.mp a) hc.1) b
    rw [dif_neg empty]
    let s := {k | p < k ∧ ok (p::q::t) p q k}
    have mem : c ∈ s := ⟨hc.1,fc⟩
    refine Nat.le_antisymm (Nat.sInf_le mem) ?_
    have hs := Nat.sInf_mem (show s.Nonempty from ⟨_,mem⟩)
    exact Nat.le_of_not_lt (fun h => small _ h hs.2)

private def run (l : List ℕ) (i : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => choose c l && (decide (i%2 ≠ 0) || c%2 == 0) && run (c::l) (i+1) cs

private theorem cover (cs : List ℕ) (k : ℕ) (h : run (hist k) (k+4) cs = true)
    (n : ℕ) (lo : k+4 ≤ n) (hi : n < k+4+cs.length) (even : n%2 = 0) :
    a n % 2 = 0 := by
  induction cs generalizing k with
  | nil => simp only [List.length_nil] at hi; omega
  | cons c cs ih =>
    simp only [run,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    have e := next_eq _ _ h.1.1
    have nxt : hist (k+1) = c :: hist k := by rw [hist,e]
    by_cases hn : n=k+4
    · have claim : a n = c := by
        rw [a,if_neg (by omega),show n-3=k+1 by omega,nxt]
        rfl
      rw [claim]
      rcases h.1.2 with h'|h'
      · omega
      · exact h'
    · rw [List.length_cons] at hi
      apply ih (k+1) _ (by omega) (by omega)
      rw [nxt,show k+1+4=k+4+1 by omega]
      exact h.2

private def choices : List ℕ := [4, 9, 8, 15, 14, 5, 6, 25, 24, 35, 34, 21, 20, 7, 10, 49, 48, 77, 76, 63, 62, 57, 56, 51, 50, 39, 38, 33, 32, 27, 26, 45, 44, 65, 64, 55, 54, 11, 12, 121, 120, 143, 142, 117, 116, 111, 110, 93, 92, 87, 86, 81, 80, 69, 68, 23, 22, 115, 114, 85, 84, 17, 16, 119, 118, 105, 104, 99, 98, 75, 74, 95, 94, 19, 18, 133, 132, 91, 90, 13, 28, 169, 168, 221, 220, 153, 152, 147, 146, 141, 140, 129, 128, 123, 122, 41, 40, 287, 286, 259, 258, 245, 244, 235, 234, 215, 214, 205, 204, 185, 184, 175, 174, 161, 160, 189, 188, 183, 182, 177, 176, 171, 170, 159, 158, 135, 134, 125, 124, 145, 144, 29, 30, 203, 202, 217, 216, 155, 154, 31, 36, 341, 340, 319, 318, 275, 274]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem checked : run (hist 0) 4 choices = true := by
  decide +kernel

set_option maxRecDepth 3000 in
theorem OMA.solution : OMA.R_oeis_a387731_R1_H3_R2_H1_R1_H1_R1_H1_R1.H1 := by
  rintro n _ hi ⟨j,hj⟩
  have hn : n%2 = 0 := by omega
  by_cases small : n ≤ 3
  · rw [a,if_pos small]
  rw [hn]
  have len : choices.length = 147 := by decide
  exact cover choices 0 checked n (by omega) (by omega) hn
