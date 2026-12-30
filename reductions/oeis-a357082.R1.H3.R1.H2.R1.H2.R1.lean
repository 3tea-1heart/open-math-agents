import OMAReductions.R_oeis_a357082_R1_H3_R1_H2_R1

-- Credit: @qtyan0721 (AI-assisted by OpenAI Codex, GPT-6)
-- OEIS A357082 by S. R. Shannon. Statement by @jarrettbranch.
-- Uses the dyadic word proof of @damred (#379138), reproduced below,
-- and the earlier greedy steps of @qtyan0721 (#377842).

namespace OMA.R_oeis_a357082_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a357082 List
open OMA.R_oeis_a357082_R1_H3_R1_H2_R1

/-- A deterministic coverage lemma. A block of previously visited rows,
with successors at least L, covers low sums if the unused values have
no long gaps up to L. No marker, radius or recurrent event occurs here. -/
def H1 : Prop :=
  ∀ n L l : ℕ, 0 < L → L < l →
    (∀ x, L ≤ x → x < l → ∃ j < n, a j = x ∧ L ≤ a (j+1)) →
    (∀ v, 0 < v → v+(l-L) ≤ L → v ∉ pre (n+1) →
      ∃ w, v < w ∧ w ≤ v+(l-L) ∧ w ∉ pre (n+1)) →
    ∀ s v, 0 < v → v ∉ pre (n+1) → l+v ≤ s → s ≤ 2*L →
      bin s <:+: (pre (n+1)).flatMap bin

/-- A recurrence condition on past integers only. A jump from L over
the midpoint, a visited block in any order, and an upper bound on gaps
between unused values. No substring tests or future terms. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ k n L l i : ℕ, 0 < L ∧ L < l ∧ l+b < 2^k ∧
    a n = l ∧ (∀ j < n, 0 < a (j+1)) ∧ (∀ j ≤ n, a j < 2*2^k) ∧
    (∀ v, l < v → l+v ≤ 2*2^k → v ∉ pre (n+1)) ∧
    i < n ∧ a i = L ∧ 2*2^k ≤ L+a (i+1) ∧
    (∀ w, L < w → L+w < 2*2^k → w ∉ pre (i+1)) ∧
    (∀ x, L ≤ x → x < l → ∃ j < n, a j = x ∧ L ≤ a (j+1)) ∧
    (∀ v, 0 < v → v+(l-L) ≤ L → v ∉ pre (n+1) →
      ∃ w, v < w ∧ w ≤ v+(l-L) ∧ w ∉ pre (n+1))

-- Credit: @damred
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379138

namespace DyadicWord

-- Work least significant digit first. The final digit is 1, with at most k
-- lower digits. Exactly k lower zeroes characterize the power of two.
lemma bits (k x : Nat) (hx : 0 < x) (hb : x < 2 * 2^k) :
    ∃ l : List Nat, Nat.digits 2 x = l ++ [1] ∧ l.length ≤ k ∧
      (l = replicate k 0 ↔ x = 2^k) := by
  have one : Nat.digits 2 1 = [1] := by
    rw [Nat.digits_def' (by decide : 1 < 2) (by decide : 0 < 1)]
    rfl
  induction k generalizing x with
  | zero =>
    have h : x = 1 := by rw [Nat.pow_zero] at hb; omega
    subst x
    exact ⟨[], one, Nat.le_refl _, Iff.intro (fun _ => rfl) (fun _ => rfl)⟩
  | succ k ih =>
    rw [Nat.pow_succ] at hb ⊢
    by_cases h : x = 1
    · subst x
      refine ⟨[], one, Nat.zero_le _, ?_⟩
      rw [replicate_succ]
      constructor
      · intro e; cases e
      · intro e; omega
    obtain ⟨l, hl, hn, he⟩ := ih (x/2) (by omega) (by omega)
    refine ⟨x%2 :: l, ?_, Nat.succ_le_succ hn, ?_⟩
    · rw [Nat.digits_def' (by decide : 1 < 2) hx, hl]
      rfl
    · rw [replicate_succ, List.cons.injEq, he]
      omega

-- A string of zeroes cannot cross the leading 1 of the new word.
private lemma zeros (k : Nat) (w u v : List Nat)
    (h : replicate k 0 ++ u = w ++ (1 :: v)) :
    ∃ t, replicate k 0 ++ t = w := by
  induction k generalizing w with
  | zero => exact ⟨w, rfl⟩
  | succ k ih =>
    rw [replicate_succ, cons_append] at h
    cases w with
    | nil => cases h
    | cons a w =>
      obtain ⟨rfl, e⟩ := List.cons.inj h
      obtain ⟨t, ht⟩ := ih w e
      exact ⟨t, congrArg (List.cons 0) ht⟩

private lemma preserve (k : Nat) (w v : List Nat) (hv : v.length ≤ k)
    (ne : v ≠ replicate k 0) (old : ¬ (1 :: replicate k 0) <:+: w) :
    ¬ (1 :: replicate k 0) <:+: w ++ (1 :: v) := by
  induction w with
  | nil =>
    rintro ⟨s,t,e⟩
    have len := congrArg List.length e
    simp only [length_append, length_cons, length_replicate, length_nil] at len
    have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
    have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hs, ht, nil_append, append_nil, nil_append] at e
    exact ne (List.cons.inj e).2.symm
  | cons a w ih =>
    rintro ⟨s,t,e⟩
    cases s with
    | nil =>
      obtain ⟨rfl, eq⟩ := List.cons.inj e
      obtain ⟨u, hu⟩ := zeros k w t v eq
      exact old ⟨[], u, congrArg (List.cons 1) hu⟩
    | cons b s =>
      apply ih _ ⟨s,t,(List.cons.inj e).2⟩
      rintro ⟨p,q,h⟩
      exact old ⟨a :: p, q, congrArg (List.cons a) h⟩

lemma safe (k : Nat) (w : List Nat) (x : Nat) (hx : 0 < x)
    (hb : x < 2 * 2^k) (hne : x ≠ 2^k) (hw : ¬ bin (2^k) <:+: w) :
    ¬ bin (2^k) <:+: w ++ bin x := by
  have hp : 0 < 2^k := Nat.pow_pos Nat.zero_lt_two
  obtain ⟨p, ep, _, zp⟩ := bits k (2^k) hp (by omega)
  obtain ⟨l, el, len, zero⟩ := bits k x hx hb
  have marker : bin (2^k) = 1 :: replicate k 0 := by
    rw [bin, if_neg (Nat.ne_of_gt hp), ep, zp.mpr rfl, reverse_append, reverse_replicate]
    rfl
  rw [marker] at hw ⊢
  rw [bin, if_neg (Nat.ne_of_gt hx), el, reverse_append]
  apply preserve k w l.reverse (by rw [length_reverse]; exact len) _ hw
  intro e
  apply hne
  apply zero.mp
  rw [← reverse_reverse l, e, reverse_replicate]

end DyadicWord


lemma keep : OMA.R_oeis_a357082_R1_H3_R1_H2_R1.H1 := DyadicWord.safe

lemma noMarker {k n : ℕ} (pos : ∀ i : ℕ, i < n → 0 < a (i+1))
    (cap : ∀ i ≤ n, a i < 2*2^k)
    (avoid : 2^k ∉ pre (n+1)) : ¬ bin (2^k) <:+: (pre (n+1)).flatMap bin := by
  have hp : 0 < 2^k := Nat.pow_pos Nat.zero_lt_two
  have clear (t : ℕ) (ht : t ≤ n+1) : ¬ bin (2^k) <:+: (pre t).flatMap bin := by
    induction t with
    | zero =>
      obtain ⟨s, hs, _, _⟩ := DyadicWord.bits k (2^k) hp (by omega)
      rw [bin, if_neg hp.ne', hs, reverse_append]
      rintro ⟨u, v, e⟩
      have mem : (1:ℕ) ∈ (pre 0).flatMap bin := by rw [← e]; simp
      simp [pre] at mem
    | succ t ih =>
      have old := ih (by omega)
      have ne : a t ≠ 2^k := by
        intro e
        exact avoid (OMA.R_oeis_a357082_R1_H3_R1.before.mpr ⟨t, ht, e⟩)
      have eq : pre (t+1) = pre t ++ [a t] := rfl
      rw [eq, flatMap_append, flatMap_singleton]
      cases t with
      | zero =>
        have hz : a 0 = 0 := by simp [a, pre, OMA.S_oeis_a357082.next]
        rw [hz]
        change ¬ bin (2^k) <:+: [0]
        obtain ⟨s, hs, _, _⟩ := DyadicWord.bits k (2^k) hp (by omega)
        rw [bin, if_neg hp.ne', hs, reverse_append]
        rintro ⟨u, v, e⟩
        have mem : (1:ℕ) ∈ ([0] : List ℕ) := by rw [← e]; simp
        simp at mem
      | succ i => exact keep k _ _ (pos i (by omega)) (cap _ (by omega)) ne old
  exact clear _ (Nat.le_refl _)

lemma pastSum {i n w : ℕ} (hi : i ≤ n) (hw : 0 < w) (lt : w < a (i+1))
    (unused : w ∉ pre (i+1)) : bin (a i+w) <:+: (pre (n+1)).flatMap bin := by
  suffices h : bin (a i+w) <:+: (pre (i+1)).flatMap bin from
    h.trans (OMA.R_oeis_a357082_R1_H3_R1.persists (by omega))
  by_contra missing
  let S : Set ℕ := {z | 0 < z ∧ z ∉ pre (i+1) ∧
    ¬ bin (a i + z) <:+: (pre (i+1)).flatMap bin}
  have mem : w ∈ S := ⟨hw,unused,missing⟩
  have step : a (i+1) = sInf S := by
    have hl : pre (i+1) = pre i ++ [a i] := rfl
    have ne : pre (i+1) ≠ [] := by simp [hl]
    have last : (pre (i+1)).getLastD 0 = a i := by rw [hl, getLastD_concat]
    unfold a OMA.S_oeis_a357082.next
    rw [if_neg ne, last]
  exact (not_le_of_gt lt) (step.trans_le (Nat.sInf_le mem))

theorem main : H1 → H2 → OMA.R_oeis_a357082_R1_H3_R1_H2_R1.H2 := by
  intro band supply b
  obtain ⟨k,n,L,l,i,pos,lt,far,atL,positive,cap,empty,hi,atI,jump,unused,exits,gaps⟩ := supply b
  have miss := noMarker positive cap (empty (2^k) (by omega) (by omega))
  refine ⟨k,n,l,2*2^k-l,by omega,far,by omega,atL,?_,miss,?_⟩
  · intro v hv h
    exact empty v hv (by omega)
  · intro v hv fresh u left _ _ lim
    by_cases low : u+v ≤ 2*L
    · exact band n L l pos lt exits gaps (u+v) v hv fresh (by omega) low
    · have up := pastSum (n:=n) (i:=i) (w:=u+v-L) (by omega) (by omega) (by omega)
        (unused _ (by omega) (by omega))
      rwa [show a i+(u+v-L)=u+v by omega] at up

end OMA.R_oeis_a357082_R1_H3_R1_H2_R1_H2_R1
