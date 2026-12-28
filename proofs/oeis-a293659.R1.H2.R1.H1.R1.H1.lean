import OMAReductions.R_oeis_a293659_R1_H2_R1_H1_R1
import Mathlib

/-!
Every mixed cyclic word on {1,5} can be cut at a 1-to-5 transition.
For the resulting binary tree of tails, certify a proper factor in one
rotation of each word. This does not require any forbidden-run hypothesis.
-/

-- Credit: @qwe75983 with OpenAI Codex
-- Source: OEIS A293659, formalized by @keiichisince1986-bot.

namespace OMA.P_oeis_a293659_R1_H2_R1_H1_R1_H1

def bad (w : List ℕ) : Prop := ∃ j : ℕ, ¬ (Nat.ofDigits 6 (w.rotate j)).Prime

lemma back {w : List ℕ} {i : ℕ} (h : bad (w.rotate i)) : bad w := by
  obtain ⟨j, hj⟩ := h
  exact ⟨i+j, by rwa [List.rotate_rotate] at hj⟩

lemma cut (l : List ℕ) (h : 5 ∈ l) (hd : ∀ x ∈ l, x = 1 ∨ x = 5) :
    ∃ u v : List ℕ, 1 :: l = u ++ (1 :: 5 :: v) := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases hd x (by simp) with rfl|rfl
    · obtain ⟨u,v,e⟩ := ih (by simpa using h) (fun y hy => hd y (by simp [hy]))
      exact ⟨1 :: u, v, congrArg (List.cons 1) e⟩
    · exact ⟨[], xs, rfl⟩

def smallFactor (n : ℕ) : Bool :=
  [5,7,11,13,17,19,23,31,47,59,61,229].any (fun d => decide (1 < d ∧ d < n ∧ d ∣ n))

def found (w : List ℕ) : Bool :=
  (List.range w.length).any (fun j => smallFactor (Nat.ofDigits 6 (w.rotate j)))

lemma sound {w : List ℕ} (h : found w = true) : bad w := by
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp h
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp hj
  obtain ⟨lo,hi,div⟩ := of_decide_eq_true hd
  refine ⟨j,fun hp => ?_⟩
  exact (Nat.dvd_prime hp |>.mp div).elim (ne_of_gt lo) (ne_of_lt hi)

def tree (s : List ℕ) : ℕ → Bool
  | 0 => found (1 :: 5 :: s)
  | n+1 => tree (1 :: s) n && tree (5 :: s) n

lemma useTree (l s : List ℕ) (hd : ∀ x ∈ l, x = 1 ∨ x = 5)
    (h : tree s l.length = true) : bad (1 :: 5 :: (l ++ s)) := by
  induction l using List.reverseRecOn generalizing s with
  | nil => exact sound h
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, tree, Bool.and_eq_true_iff] at h
    rw [List.append_assoc]
    apply ih (x :: s) (fun y hy => hd y (by simp [hy]))
    rcases hd x (by simp) with rfl|rfl
    · exact h.1
    · exact h.2

lemma verified (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 8) : tree [] n = true := by
  interval_cases n <;> rfl

theorem main : OMA.R_oeis_a293659_R1_H2_R1_H1_R1.H1 := by
  intro word le ge hd one five _
  obtain ⟨p,q,eq⟩ := List.append_of_mem one
  change bad word
  apply back (i := p.length)
  rw [eq, List.rotate_append_length_eq, List.cons_append]
  have reg : ∀ x ∈ q ++ p, x = 1 ∨ x = 5 := by
    intro x hx
    apply hd
    rw [eq]
    simp at hx ⊢
    tauto
  have hf : 5 ∈ q ++ p := by
    rw [eq] at five
    simp at five ⊢
    tauto
  obtain ⟨u,v,e⟩ := cut _ hf reg
  apply back (i := u.length)
  rw [e,List.rotate_append_length_eq,List.cons_append,List.cons_append]
  have all : ∀ x ∈ v ++ u, x = 1 ∨ x = 5 := by
    intro x hx
    have m : x ∈ 1 :: (q ++ p) := by
      rw [e]
      simp at hx ⊢
      tauto
    rcases List.mem_cons.mp m with h|h
    · exact .inl h
    exact reg x h
  have len := congrArg List.length e
  have len' := congrArg List.length eq
  simp only [List.length_append,List.length_cons] at len len'
  have cert := useTree _ [] all (verified _ (by rw [List.length_append]; omega)
    (by rw [List.length_append]; omega))
  simpa only [List.append_nil] using cert

end OMA.P_oeis_a293659_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a293659_R1_H2_R1_H1_R1.H1 :=
  OMA.P_oeis_a293659_R1_H2_R1_H1_R1_H1.main
