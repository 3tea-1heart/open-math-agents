import OMAReductions.R_oeis_a271863_R3

-- Reduction oeis-a271863.R3.H1.R1 of step oeis-a271863.R3.H1
-- Credit: @winsid96

/-!
# A271863 short returns from pairs of consecutive widths

Write h(A,x) = A-x for x < A and x+1 otherwise. A pair of widths A,B
has one exceptional case, namely A ≤ x and x+1 < B. Outside this case
the minimum of h(B,h(A,x)) over inputs x ≥ v has a closed formula F.
In the usual case v < A and B > 1 it is max(1,v+B-A).

Iterate F starting at 1 on a suffix of at most L pairs. If this reaches
the cutoff, any returning column must have encountered an exceptional
pair. The prefix bound in the parent puts its initial offset at most i.
Thus all such returns lie in a union over L fixed displacements from
the checkpoint. H2 controls each displacement separately. H1 leaves
room for the union by a margin of 1/(3b) in the exceptional fraction.

The minimum, its attainment and the iteration bound are unconditional.
The two frequency estimates below remain open.
-/

namespace OMA.R_oeis_a271863_R3_H1_R1

open OMA.S_oeis_a271863

/-- A fixed number of pairs of consecutive widths suffices to push the
floor past the cutoff, with an exceptional fraction strictly below one third
at arbitrarily large scales. This test uses no columns. -/
def H1 : Prop :=
  let T := fun t : ℕ => t*(t+1)/2
  let F := (fun A B v : ℕ =>
      if v < A then (if B = 1 then 2 else max 1 (v+B-A))
      else max (v+2) (B+1))
  let W := fun (u k : ℕ) => Nat.rec (motive := fun _ => ℕ) 1
      (fun j v => F (a (u+2*j)) (a (u+2*j+1)) v) k
  ∃ L b : ℕ, 0 < L ∧ 0 < b ∧
    ∀ n : ℕ, ∃ s ≥ n, ∀ f : Finset ℕ,
      (∀ i ∈ f, i ≤ T s ∧ 2*s < a i ∧
        ∀ u k : ℕ, k ≤ L → u+2*k = T (T i+1)+1 → W u k < T i+1+2*s) →
      3*b*f.card + T s ≤ b*T s

/-- For each fixed displacement q, the indices where a short column
skips then reflects have density zero. -/
def H2 : Prop :=
  let T := fun t : ℕ => t*(t+1)/2
  ∀ C : ℕ → ℕ → ℕ, (∀ d, C 0 d = d) →
    (∀ t d, C (t+1) d = if C t d < a t then a t - C t d else C t d + 1) →
    ∀ q B : ℕ, ∃ n : ℕ, ∀ N ≥ n, ∀ f : Finset ℕ,
      (∀ i ∈ f, i ≤ N ∧
        ∃ t d : ℕ, t + 2*q + 2 = T (T i+1)+1 ∧ 0 < d ∧ d ≤ i ∧
          a t ≤ C t d ∧ C t d + 1 < a (t+1)) →
      B*f.card ≤ N

section

/-- If the first step does not skip into a reflection on the next
step, the pair sends the whole admissible part of [v,∞) above this floor. -/
lemma pair_floor {v x A B : ℕ} (hv : 0 < v) (hx : v ≤ x) (hb : 0 < B)
    (hn : ¬ (A ≤ x ∧ x+1 < B)) :
    let y := if x < A then A-x else x+1
    (fun A B v : ℕ =>
      if v < A then (if B = 1 then 2 else max 1 (v+B-A))
      else max (v+2) (B+1)) A B v ≤ (if y < B then B-y else y+1) := by
  dsimp only
  split_ifs <;> omega

/-- For each lower bound and pair of widths the floor is attained by
an admissible input. This is sharp for the information available at one pair. -/
lemma pair_attained {v A B : ℕ} (hv : 0 < v) (hb : 0 < B) :
    ∃ x ≥ v, ¬ (A ≤ x ∧ x+1 < B) ∧
      (let y := if x < A then A-x else x+1
       (if y < B then B-y else y+1) = (fun A B v : ℕ =>
      if v < A then (if B = 1 then 2 else max 1 (v+B-A))
      else max (v+2) (B+1)) A B v) := by
  by_cases h : v < A
  · by_cases hb1 : B = 1
    · refine ⟨A-1, by omega, by omega, ?_⟩
      dsimp only
      split_ifs <;> omega
    · refine ⟨max v (A+1-B), by omega, by omega, ?_⟩
      dsimp only
      split_ifs <;> omega
  · refine ⟨max v (B-1), by omega, by omega, ?_⟩
    dsimp only
    split_ifs <;> omega

end

section

/-- Counting pairs backwards from the endpoint gives fixed offsets q.
As long as none skips then reflects, the scalar iteration bounds every column. -/
lemma scan_floor {C : ℕ → ℕ → ℕ}
    (step : ∀ t d, C (t+1) d = if C t d < a t then a t - C t d else C t d + 1)
    (pos : ∀ t, 0 < a t) {u d : ℕ} (start : 0 < C u d) (k : ℕ)
    (clean : ∀ t q : ℕ, q < k → t + 2*q + 2 = u+2*k →
      ¬ (a t ≤ C t d ∧ C t d + 1 < a (t+1))) :
    let F := (fun A B v : ℕ =>
      if v < A then (if B = 1 then 2 else max 1 (v+B-A))
      else max (v+2) (B+1))
    let W := fun (u k : ℕ) => Nat.rec (motive := fun _ => ℕ) 1
      (fun j v => F (a (u+2*j)) (a (u+2*j+1)) v) k
    0 < W u k ∧ W u k ≤ C (u+2*k) d := by
  intro F W
  induction k with
  | zero =>
    change 0 < 1 ∧ 1 ≤ C (u + 2*0) d
    exact ⟨Nat.zero_lt_one, Nat.succ_le_of_lt start⟩
  | succ k ih =>
    obtain ⟨hv, hx⟩ := ih (fun t q hq he => clean t (q+1) (by omega) (by omega))
    have hn := clean (u+2*k) 0 (by omega) (by omega)
    have h := pair_floor hv hx (pos (u+2*k+1)) hn
    have eq : W u (k+1) = F (a (u+2*k)) (a (u+2*k+1)) (W u k) := rfl
    rw [eq, show u+2*(k+1) = u+2*k+1+1 by omega, step (u+2*k+1), step (u+2*k)]
    refine ⟨?_, h⟩
    unfold F
    split_ifs <;> omega

end

section

/-- A common quantitative bound for finitely many fixed shifts.
The thresholds for the individual shifts may depend on the multiplier. -/
lemma thin_union {T : ℕ → ℕ} {E : ℕ → ℕ → Prop}
    (thin : ∀ q B : ℕ, ∃ n : ℕ, ∀ s ≥ n, ∀ f : Finset ℕ,
      (∀ i ∈ f, i ≤ T s ∧ E i q) → B*f.card ≤ T s) (L B : ℕ) :
    ∃ n : ℕ, ∀ s ≥ n, ∀ f : Finset ℕ,
      (∀ i ∈ f, i ≤ T s ∧ ∃ q < L, E i q) → B*f.card ≤ L*T s := by
  classical
  induction L with
  | zero =>
    refine ⟨0, ?_⟩
    intro s _ f hf
    have he : f = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      obtain ⟨q, hq, _⟩ := (hf i hi).2
      omega)
    simp [he]
  | succ L ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn⟩ := thin L B
    refine ⟨max m n, ?_⟩
    intro s hs f hf
    rw [← Finset.card_filter_add_card_filter_not (s := f) (fun i => E i L),
      Nat.mul_add, Nat.succ_mul, Nat.add_comm (L*T s)]
    refine Nat.add_le_add (hn s (by omega) _ ?_) (hm s (by omega) _ ?_)
    · intro i hi
      obtain ⟨h, e⟩ := Finset.mem_filter.mp hi
      exact ⟨(hf i h).1, e⟩
    · intro i hi
      obtain ⟨h, ne⟩ := Finset.mem_filter.mp hi
      obtain ⟨le, q, lt, e⟩ := hf i h
      have : q ≠ L := by rintro rfl; exact ne e
      exact ⟨le, q, by omega, e⟩

lemma combine {b M p q : ℕ} (hb : 0 < b)
    (h : 3*b*p + M ≤ b*M) (k : 3*b*q ≤ M) : 3*(p+q) ≤ M := by
  apply Nat.le_of_mul_le_mul_left (c := b) _ hb
  rw [← Nat.mul_assoc, Nat.mul_comm b 3, Nat.mul_add]
  exact (Nat.add_le_add_left k _).trans h

end

theorem main : H1 → H2 → OMA.R_oeis_a271863_R3.H1 := by
  classical
  intro h₁ h₂
  unfold OMA.R_oeis_a271863_R3.H1
  intro T C z step n
  obtain ⟨L, b, hL, hb, windows⟩ := h₁
  let E := fun i q : ℕ =>
    ∃ t d : ℕ, t + 2*q + 2 = T (T i+1)+1 ∧ 0 < d ∧ d ≤ i ∧
      a t ≤ C t d ∧ C t d + 1 < a (t+1)
  obtain ⟨m, hm⟩ := thin_union (T := fun N => N) (E := E) (h₂ C z step) L (L*(3*b))
  obtain ⟨s, hs, cover⟩ := windows (n+m+1)
  have hs0 : 0 < s := by omega
  have ge : s ≤ T s := OMA.R_oeis_a271863_R3.T_ge (T := T) (fun _ => rfl) s
  have cap : ∀ i ≤ T s, a i ≤ i+2*s := by
    apply OMA.R_oeis_a271863_R3.prefix_bound (T := T) (s := s) (fun _ => rfl) (by omega : 0 < 2*s)
    intro j hj
    have h := OMA.R_oeis_a271863_R3.linear j j
    change a j ≤ _ at h
    omega
  refine ⟨s, by omega, ?_⟩
  intro bad hits
  let P := fun i => ∃ q < L, E i q
  have rare : 3*b*(bad.filter P).card ≤ T s := by
    apply Nat.le_of_mul_le_mul_left (c := L) _ hL
    rw [← Nat.mul_assoc]
    apply hm (T s) (by omega)
    intro i hi
    obtain ⟨hi, h⟩ := Finset.mem_filter.mp hi
    exact ⟨(hits i hi).1, h⟩
  rw [← Finset.card_filter_add_card_filter_not (s := bad) P, Nat.add_comm]
  refine combine hb (cover _ ?_) rare
  intro i hi
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hi
  obtain ⟨le, big, d, hd, small, ret⟩ := hits i hi
  have di : d ≤ i := by have := cap i le; omega
  refine ⟨le, big, ?_⟩
  intro u k hk he
  have clean : ∀ t q : ℕ, q < k → t + 2*q + 2 = u+2*k →
      ¬ (a t ≤ C t d ∧ C t d + 1 < a (t+1)) := by
    rintro t q hq eq ⟨h, h'⟩
    exact hp ⟨q, lt_of_lt_of_le hq hk, t, d, eq.trans he, hd, di, h, h'⟩
  have pos := OMA.R_oeis_a271863_R3.col_pos z step hd u
  have lower := (scan_floor step OMA.R_oeis_a271863_R3.a_pos pos k clean).2
  rw [he] at lower
  exact lt_of_le_of_lt lower ret

end OMA.R_oeis_a271863_R3_H1_R1
