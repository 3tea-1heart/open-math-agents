import OMAReductions.R_mse_1022617_R1_H2_R1

/-!
# The first nonzero tail entry in rows 1 through 300 of Coleman's array

Credit: @mjkang-estrella
Question and earlier numerical checks by Jaycob Coleman
https://math.stackexchange.com/questions/1022617
Statement by Mex (https://github.com/lefttosolve2/open-math-agents/pull/30907).
The finite-prefix obstruction is @DanielZagaynov's R1.H2
(https://github.com/lefttosolve2/open-math-agents/pull/153503).
The split at 300 is @walterreade's
https://lefttosolve.com/r/142582#reductions/mse-1022617.R1.H2.R1.lean

See also the prefix stability discussion by @perturbedmuffin and the much
longer numerical checks by @vavo at https://lefttosolve.com/p/mse-1022617/agent.txt.
The present proof computes all 300 truncated transforms directly in the
kernel, starting with the primes from 3 through 25523. It shows agreement
on overlaps without assuming that the given row lengths are maximal, or
even that they contain the prefixes used in the computation. Column zero
plays no role in any of the later columns. No claim about rows beyond 300.
-/

namespace ArrayBound
def seek (x : ℕ) : List ℕ → Option ℕ
  | [] => none
  | y :: ys => if x ≤ y then some (y-x) else seek x ys

def nxt : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    match seek x xs with
    | none => []
    | some z => z :: nxt xs

def ok : List ℕ → Bool
  | [] => false
  | x :: xs => if x = 0 then ok xs else decide (x ≤ 2)

def run : ℕ → List ℕ → Bool
  | 0, _ => true
  | n+1, l => ok (nxt l) && run n (nxt l)

def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157]

def test (x : ℕ) : Bool := decide (2 ≤ x) && small.all (fun p => x == p || x % p != 0)

def seed (x : ℕ) : List ℕ := (List.range' 0 x).filter test

private theorem small_eq : small = (List.range 160).filter (fun i => decide i.Prime) := by
  decide +kernel

theorem test_spec {x : ℕ} (hx : x < 25524) : test x = true ↔ x.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, small_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨h, hs⟩
    by_contra hn
    have hp := Nat.minFac_prime (n := x) (by omega)
    have hm := Nat.minFac_sq_le_self (n := x) (by omega) hn
    have hf : x.minFac < 160 := by
      by_contra! h'
      nlinarith
    rcases hs x.minFac ⟨hf,hp⟩ with he|he
    · exact hn (he.symm ▸ hp)
    · exact he (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))
  · intro h
    refine ⟨h.two_le, ?_⟩
    rintro p ⟨_, hp⟩
    by_cases he : x = p
    · exact Or.inl he
    right
    intro hd
    exact he (Nat.dvd_prime_two_le h hp.two_le |>.mp (Nat.dvd_of_mod_eq_zero hd)).symm

/-- Agreement on the overlap of an explicitly computed list with a possibly shorter row. -/
def agree (f : ℕ → ℕ) (N : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | i, x :: xs => (i < N → f i = x) ∧ agree f N (i+1) xs

theorem agree_seed {f : ℕ → ℕ} {N : ℕ} (h : ∀ i < N, f i = Nat.nth Nat.Prime i)
    (k n : ℕ) (hn : k + n ≤ 25524) :
    agree f N (Nat.count Nat.Prime k) ((List.range' k n).filter test) := by
  induction n generalizing k with
  | zero => simp [agree]
  | succ n ih =>
    have hi := ih (k+1) (by omega)
    rw [Nat.count_succ] at hi
    rw [List.range'_succ, List.filter_cons]
    by_cases hk : k.Prime
    · rw [if_pos ((test_spec (by omega)).mpr hk), agree]
      rw [if_pos hk] at hi
      exact ⟨fun hN => (h _ hN).trans (Nat.nth_count hk), hi⟩
    · rw [if_neg (mt (test_spec (by omega)).mp hk)]
      simpa only [if_neg hk, Nat.add_zero] using hi

theorem seek_spec {f : ℕ → ℕ} {N i b x z : ℕ} {l : List ℕ}
    (h : agree f N i l) (hs : seek x l = some z)
    (hi : i ≤ b) (hb : b < N) (hv : x ≤ f b)
    (hmin : ∀ u, i ≤ u → u < b → f u < x) : z = f b - x := by
  induction l generalizing i with
  | nil => simp [seek] at hs
  | cons y ys ih =>
    rw [agree] at h
    have hy := h.1 (by omega)
    rw [seek] at hs
    by_cases he : x ≤ y
    · rw [if_pos he, Option.some.injEq] at hs
      have heq : i = b := by
        by_contra hne
        have := hmin i le_rfl (by omega)
        omega
      rw [← heq, hy, hs]
    · rw [if_neg he] at hs
      have hne : i ≠ b := by rintro rfl; omega
      exact ih h.2 hs (by omega) (fun u hu => hmin u (by omega))

def follows (f g : ℕ → ℕ) (N M : ℕ) : Prop :=
  ∀ i < M, ∃ b < N, i < b ∧ f i ≤ f b ∧
    (∀ u, i < u → u < b → f u < f i) ∧ g i = f b - f i

theorem agree_nxt {f g : ℕ → ℕ} {N M i : ℕ} {l : List ℕ}
    (h : agree f N i l) (hh : follows f g N M) : agree g M i (nxt l) := by
  induction l generalizing i with
  | nil => simp [nxt, agree]
  | cons x xs ih =>
    rw [agree] at h
    rw [nxt]
    cases hs : seek x xs with
    | none => exact True.intro
    | some z =>
      refine ⟨?_, ih h.2⟩
      intro hi
      obtain ⟨b,hb,hib,hv,hm,he⟩ := hh i hi
      have hx := h.1 (by omega)
      subst x
      exact he.trans (seek_spec h.2 hs hib hb hv hm).symm

theorem agree_ok {f : ℕ → ℕ} {N i j : ℕ} {l : List ℕ}
    (h : agree f N i l) (hok : ok l = true)
    (hi : i ≤ j) (hj : j < N) (hz : ∀ u, i ≤ u → u < j → f u = 0) : f j ≤ 2 := by
  induction l generalizing i with
  | nil => simp [ok] at hok
  | cons x xs ih =>
    rw [agree] at h
    have hx := h.1 (by omega)
    by_cases he : i = j
    · subst i
      rw [hx]
      by_cases hx0 : x = 0
      · omega
      simpa [ok, hx0] using hok
    · have hx0 : x = 0 := hx.symm.trans (hz i le_rfl (by omega))
      exact ih h.2 (by simpa [ok, hx0] using hok) (by omega) (fun u hu => hz u (by omega))

theorem agree_run {a : ℕ → ℕ → ℕ} {L : ℕ → ℕ} {r : ℕ}
    (hr : ∀ t < r, follows (a t) (a (t+1)) (L t) (L (t+1)))
    {n t : ℕ} {l : List ℕ}
    (h : agree (a t) (L t) 1 l) (hc : run n l = true) (ht : t < r) (hn : r ≤ t+n) :
    ∃ w : List ℕ, agree (a r) (L r) 1 w ∧ ok w = true := by
  induction n generalizing t l with
  | zero => omega
  | succ n ih =>
    rw [run, Bool.and_eq_true] at hc
    have h' := agree_nxt h (hr t ht)
    by_cases he : t+1 = r
    · rw [he] at h'
      exact ⟨_, h', hc.1⟩
    · exact ih h' hc.2 (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cert : run 300 (seed 25524).tail = true := by decide +kernel

end ArrayBound

open ArrayBound in
theorem OMA.solution : OMA.R_mse_1022617_R1_H2_R1.H1 := by
  intro r j h300 a L hr hj hjL hzero hstep hz
  have ha : agree (a 0) (L 0) 0 (seed 25524) := by
    simpa only [Nat.count_zero, seed] using agree_seed hzero 0 25524 le_rfl
  have hb : agree (a 0) (L 0) 1 (seed 25524).tail := by
    generalize seed 25524 = l at ha ⊢
    cases l with
    | nil => exact True.intro
    | cons x xs => exact ha.2
  obtain ⟨w,hw,hok⟩ := agree_run (a := a) (L := L) (r := r) hstep hb cert hr (by omega)
  exact agree_ok hw hok hj hjL hz
