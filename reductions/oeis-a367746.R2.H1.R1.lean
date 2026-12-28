import OMAReductions.R_oeis_a367746_R2
import Mathlib

/-!
# Detecting returns through the signed jumps at adjacent discoveries
Credit: @Zihanbubu.
Source: https://oeis.org/A367746. We follow the listed data and the
convention of the formal statement. Uses firstStep, nextStep and grows
from the reduction of @bjquinn (PR #388419).

Group pairs of consecutive novel values by the size of their descent.
If the pair is y,z and its predecessor is u, the signed jump y+1-u
is either z or -z. Two positive contributions give the same predecessor
twice, so that at the later occurrence we can read off a return gap.
The dyadic estimate below is conjectural.
-/

namespace OMA.R_oeis_a367746_R2_H1_R1
open OMA.S_oeis_a367746 Finset

/-- A signed sum that beats its diagonal has two positive summands. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (w : ℕ → ℤ),
    0 < ∑ i ∈ s, w i →
    (∑ i ∈ s, (w i)^2) < (∑ i ∈ s, w i)^2 →
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ 0 < w i ∧ 0 < w j

/-- A dyadic test for each odd descent associated to a seen even value. -/
def H2 : Prop :=
  let y := fun n : ℕ => step (seqList n)
  let w := fun n : ℕ => (y n : ℤ) + 1 - ((seqList n).getLastD 0 : ℕ)
  ∀ x i : ℕ, 2 ≤ x → x % 2 = 0 → x ∈ seqList i →
    ∃ m : ℕ,
      let s := (range (2^m)).filter fun n =>
        y n ∉ seqList n ∧ y (n+1) ∉ seqList (n+1) ∧
        y n + 1 = x + y (n+1)
      0 < ∑ n ∈ s, w n ∧
        (∑ n ∈ s, (w n)^2) < (∑ n ∈ s, w n)^2

theorem two_gains : H1 := by
  intro s w hp hd
  obtain ⟨i, hi, hwi⟩ : ∃ i ∈ s, 0 < w i := by
    by_contra! none
    exact (not_le_of_gt hp) (sum_nonpos none)
  obtain ⟨j,hj,hwj⟩ : ∃ j ∈ s.erase i, 0 < w j := by
    by_contra! none
    have rest := sum_nonpos none
    have le : ∑ j ∈ s, w j ≤ w i := by
      rw [← add_sum_erase _ _ hi]
      exact add_le_of_nonpos_right rest
    have sq : (∑ j ∈ s, w j)^2 ≤ (w i)^2 := by nlinarith
    have one := single_le_sum (s := s) (f := fun j => (w j)^2)
      (fun j _ => sq_nonneg _) hi
    exact (not_le_of_gt hd) (sq.trans one)
  obtain ⟨ne,hjs⟩ := mem_erase.mp hj
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨j,hjs,i,hi,lt,hwj,hwi⟩
  · exact ⟨i,hi,j,hjs,gt,hwi,hwj⟩

private lemma suffix (x : ℕ) (l : List ℕ) (h : x ∈ l) :
    ∃ p r : List ℕ, l = p ++ [x] ++ r ∧ x ∉ r := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l a ih =>
    by_cases he : x = a
    · subst a
      exact ⟨l, [], by simp⟩
    have mem : x ∈ l := by simpa [he] using h
    obtain ⟨p,r,hp,hr⟩ := ih mem
    exact ⟨p,r ++ [a], by simp [hp], by simp [hr,he]⟩

private lemma decompose (n : ℕ) :
    ∃ l : List ℕ, seqList n = l ++ [(seqList n).getLastD 0] := by
  cases n with
  | zero => exact ⟨[0],rfl⟩
  | succ n => exact ⟨seqList n, by simp [seqList]⟩

/-- Invert the novel step only on the positive branch. -/
private lemma decode (x n : ℕ)
    (newY : step (seqList n) ∉ seqList n)
    (drop : step (seqList n) + 1 = x + step (seqList (n+1)))
    (pos : 0 < (step (seqList n) : ℤ) + 1 - ((seqList n).getLastD 0 : ℕ)) :
    (seqList n).getLastD 0 = x := by
  obtain ⟨l,hl⟩ := decompose n
  have h : step (seqList (n+1)) =
      ((step (seqList n) : ℤ) - ((seqList n).getLastD 0 : ℕ) + 1).natAbs := by
    let y := step (seqList n)
    change step (seqList n ++ [y]) =
      ((y : ℤ) - ((seqList n).getLastD 0 : ℕ) + 1).natAbs
    have hy : y ∉ l ++ [(seqList n).getLastD 0] := by rw [← hl]; exact newY
    exact (congrArg (fun w => step (w ++ [y])) hl).trans
      (OMA.R_oeis_a367746_R2.nextStep _ _ _ hy)
  omega

private lemma recover {x a b : ℕ} (ab : a < b)
    (ha : (seqList a).getLastD 0 = x)
    (hb : (seqList b).getLastD 0 = x) :
    ∃ l r : List ℕ, seqList b = l ++ [x] ++ r ++ [x] ∧
      x ∉ r ∧ step (seqList b) = r.length := by
  obtain ⟨p,hp⟩ := decompose a
  rw [ha] at hp
  have hm : x ∈ seqList a := by rw [hp]; simp
  cases b with
  | zero => omega
  | succ t =>
    have prior : x ∈ seqList t := OMA.R_oeis_a367746_R2.grows (by omega) hm
    obtain ⟨l,r,hr,hxr⟩ := suffix x _ prior
    have htx : step (seqList t) = x := by simpa [seqList] using hb
    have full : seqList (t+1) = l ++ [x] ++ r ++ [x] := by
      rw [seqList, htx, hr]
    refine ⟨l,r,full,hxr,?_⟩
    rw [full, OMA.R_oeis_a367746_R2.firstStep _ _ _ hxr]

theorem main : H1 → H2 → OMA.R_oeis_a367746_R2.H1 := by
  intro h₁ h₂ x i hx he hi
  obtain ⟨m,hp,hd⟩ := h₂ x i hx he hi
  obtain ⟨a,ha,b,hb,ab,pa,pb⟩ := h₁ _ _ hp hd
  obtain ⟨ay,_,ad⟩ := (mem_filter.mp ha).2
  obtain ⟨by',bz,bd⟩ := (mem_filter.mp hb).2
  have hax := decode x a ay ad pa
  have hbx := decode x b by' bd pb
  obtain ⟨l,r,hr,hxr,gap⟩ := recover ab hax hbx
  change step (seqList b) + 1 = x + step (seqList (b+1)) at bd
  refine ⟨b,l,r,hr,hxr,by omega,?_,?_⟩
  · rw [← gap]
    exact by'
  · rw [show r.length + 1 - x = step (seqList (b+1)) by omega]
    exact fun h => bz (OMA.R_oeis_a367746_R2.grows (Nat.le_succ b) h)

end OMA.R_oeis_a367746_R2_H1_R1
