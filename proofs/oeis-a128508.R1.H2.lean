import OMAReductions.R_oeis_a128508_R1
import Mathlib

namespace OMA.A128508Proof

open OMA.S_oeis_a128508

abbrev PP (t : ℕ) (s : Multiset ℕ) : Prop := s ≠ 0 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≤ y + t

abbrev QQ (t : ℕ) (s : Multiset ℕ) : Prop := ∀ x ∈ s, x ≤ t

def D (t n : ℕ) : ℕ := (Finset.univ.filter (fun p : Nat.Partition n => PP t p.parts)).card

def Q (t n : ℕ) : ℕ := (Finset.univ.filter (fun p : Nat.Partition n => QQ t p.parts)).card

theorem ex_min (s : Multiset ℕ) (h : s ≠ 0) : ∃ m ∈ s, ∀ y ∈ s, m ≤ y := by
  simpa using s.toFinset.exists_min_image id (Multiset.toFinset_nonempty.2 h)

theorem sup_mem (s : Multiset ℕ) (h : s ≠ 0) : s.sup ∈ s := by
  obtain ⟨M, hM, h2⟩ : ∃ M ∈ s, ∀ y ∈ s, y ≤ M := by
    simpa using s.toFinset.exists_max_image id (Multiset.toFinset_nonempty.2 h)
  rwa [le_antisymm (Multiset.sup_le.2 h2) (Multiset.le_sup hM)]

def down (t n : ℕ) (q : Nat.Partition (n + t)) (h : t < q.parts.sup) : Nat.Partition n where
  parts := (q.parts.sup - t) ::ₘ q.parts.erase q.parts.sup
  parts_pos := fun hi => Multiset.forall_mem_cons.2
    ⟨by omega, fun _ hi => q.parts_pos (Multiset.mem_of_mem_erase hi)⟩ _ hi
  parts_sum := by
    have h1 := Multiset.sum_erase (sup_mem q.parts fun h0 => by simp [h0] at h)
    rw [q.parts_sum] at h1
    rw [Multiset.sum_cons]
    omega

theorem D_rec (t n : ℕ) (ht : 1 ≤ t) : D t (n + t) = Q t (n + t) + D t n := by
  unfold D Q
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter
    (fun p : Nat.Partition (n + t) => PP t p.parts)) (fun p => QQ t p.parts),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · congr 1
    refine Finset.filter_congr fun p _ => and_iff_right_of_imp fun hq =>
      ⟨fun h0 => ?_, fun x hx y hy => ?_⟩
    · have := p.parts_sum
      rw [h0, Multiset.sum_zero] at this
      omega
    · have := hq x hx
      have := p.parts_pos hy
      omega
  · have key : ∀ q ∈ Finset.univ.filter
        (fun p : Nat.Partition (n + t) => PP t p.parts ∧ ¬ QQ t p.parts), t < q.parts.sup :=
      fun q hq => not_le.1 fun h => (Finset.mem_filter.1 hq).2.2 (Multiset.sup_le.1 h)
    have low : ∀ (q : Nat.Partition (n + t)) h, PP t q.parts →
        ∀ x ∈ (down t n q h).parts, q.parts.sup - t ≤ x := by
      intro q h hq x hx
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · have := hq.2 _ (sup_mem _ hq.1) _ (Multiset.mem_of_mem_erase hx)
        omega
    apply Finset.card_bij (fun q hq => down t n q (key q hq))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      obtain ⟨⟨hne, hpw⟩, _⟩ := hq
      refine ⟨Multiset.cons_ne_zero, fun u hu v hv => ?_⟩
      simp only [down, Multiset.mem_cons] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · omega
      · have := hpw _ (sup_mem _ hne) _ (Multiset.mem_of_mem_erase hv); omega
      · have := Multiset.le_sup (Multiset.mem_of_mem_erase hu); omega
      · exact hpw _ (Multiset.mem_of_mem_erase hu) _ (Multiset.mem_of_mem_erase hv)
    · intro q1 hq1 q2 hq2 heq
      have h1 := (Finset.mem_filter.1 hq1).2.1
      have h2 := (Finset.mem_filter.1 hq2).2.1
      have ge1 := low q1 (key q1 hq1) h1 (q2.parts.sup - t)
        (by rw [heq]; exact Multiset.mem_cons_self _ _)
      have ge2 := low q2 (key q2 hq2) h2 (q1.parts.sup - t)
        (by rw [← heq]; exact Multiset.mem_cons_self _ _)
      have hLL : q1.parts.sup = q2.parts.sup := by
        have := key q1 hq1
        have := key q2 hq2
        omega
      have hp := congrArg Nat.Partition.parts heq
      simp only [down] at hp
      rw [hLL, Multiset.cons_inj_right] at hp
      apply Nat.Partition.ext
      rw [← Multiset.cons_erase (sup_mem _ h1.1), ← Multiset.cons_erase (sup_mem _ h2.1), hLL, hp]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hne, hpw⟩ := hp
      obtain ⟨m, hm, hmin⟩ := ex_min _ hne
      have hmpos := p.parts_pos hm
      let q : Nat.Partition (n + t) :=
        { parts := (m + t) ::ₘ p.parts.erase m
          parts_pos := fun hi => Multiset.forall_mem_cons.2
            ⟨by omega, fun _ hi => p.parts_pos (Multiset.mem_of_mem_erase hi)⟩ _ hi
          parts_sum := by
            have h1 := Multiset.sum_erase hm
            rw [p.parts_sum] at h1
            rw [Multiset.sum_cons]
            omega }
      have hqmax : ∀ y ∈ q.parts, y ≤ m + t := Multiset.forall_mem_cons.2
        ⟨le_rfl, fun y hy => hpw _ (Multiset.mem_of_mem_erase hy) _ hm⟩
      have hqsup : q.parts.sup = m + t := le_antisymm (Multiset.sup_le.2 hqmax)
        (Multiset.le_sup (Multiset.mem_cons_self _ _))
      refine ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨Multiset.cons_ne_zero,
        fun u hu v hv => ?_⟩, fun h => ?_⟩, Nat.Partition.ext ?_⟩
      · have := hqmax u hu
        rcases Multiset.mem_cons.1 hv with rfl | hv
        · omega
        · have := hmin _ (Multiset.mem_of_mem_erase hv); omega
      · have := h (m + t) (Multiset.mem_cons_self _ _)
        omega
      · simp only [down, hqsup]
        simp [q, Multiset.cons_erase hm]

def eraseP (t n : ℕ) (q : Nat.Partition (n + t + 1)) (h : t + 1 ∈ q.parts) : Nat.Partition n where
  parts := q.parts.erase (t + 1)
  parts_pos := fun hi => q.parts_pos (Multiset.mem_of_mem_erase hi)
  parts_sum := by
    have h1 := Multiset.sum_erase h
    rw [q.parts_sum] at h1
    omega

theorem Q_rec (t n : ℕ) : Q (t + 1) (n + t + 1) = Q t (n + t + 1) + Q (t + 1) n := by
  unfold Q
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter
    (fun p : Nat.Partition (n + t + 1) => QQ (t + 1) p.parts)) (fun p => t + 1 ∈ p.parts),
    add_comm, Finset.filter_filter, Finset.filter_filter]
  congr 1
  · congr 1
    refine Finset.filter_congr fun p _ => ⟨fun ⟨h1, h2⟩ x hx => ?_,
      fun h => ⟨fun x hx => (h x hx).trans (by omega), fun hm => by have := h _ hm; omega⟩⟩
    have := h1 x hx
    have : x ≠ t + 1 := fun h => h2 (h ▸ hx)
    omega
  · apply Finset.card_bij (fun q hq => eraseP t n q (Finset.mem_filter.1 hq).2.2)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact fun x hx => hq.1 x (Multiset.mem_of_mem_erase hx)
    · intro q1 hq1 q2 hq2 heq
      have hp := congrArg Nat.Partition.parts heq
      simp only [eraseP] at hp
      apply Nat.Partition.ext
      rw [← Multiset.cons_erase (Finset.mem_filter.1 hq1).2.2,
        ← Multiset.cons_erase (Finset.mem_filter.1 hq2).2.2, hp]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨(t + 1) ::ₘ p.parts, fun hi => Multiset.forall_mem_cons.2
        ⟨by omega, fun _ => p.parts_pos⟩ _ hi, by rw [Multiset.sum_cons, p.parts_sum]; omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Multiset.forall_mem_cons.2 ⟨le_rfl, hp⟩,
        Multiset.mem_cons_self _ _⟩, Nat.Partition.ext (Multiset.erase_cons_head _ _)⟩

theorem Q1 (n : ℕ) : Q 1 n = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : Q 0 (n + 1) = 0 := Finset.card_eq_zero.2 <| Finset.filter_eq_empty_iff.2 fun p _ h => by
      have := Multiset.sum_eq_zero fun x hx => Nat.le_zero.1 (h x hx)
      rw [p.parts_sum] at this
      omega
    exact (Q_rec 0 n).trans (by simp [h, ih])

theorem Q_small (t m : ℕ) (h : m ≤ t) : Q (t + 1) m = Q t m :=
  congrArg Finset.card <| Finset.filter_congr fun p _ =>
    ⟨fun _ x hx => (Nat.Partition.le_of_mem_parts hx).trans h, fun h2 x hx => (h2 x hx).trans t.le_succ⟩

theorem D_small (t m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ t) : D t m = Q t m :=
  congrArg Finset.card <| Finset.filter_congr fun p _ => by
    have hQ : QQ t p.parts := fun x hx => (Nat.Partition.le_of_mem_parts hx).trans h2
    refine iff_of_true ⟨fun h0 => ?_, fun x hx y hy => (hQ x hx).trans (Nat.le_add_left _ _)⟩ hQ
    have := p.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega

theorem Q2 (n : ℕ) : Q 2 n = n / 2 + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => exact (Q_small 1 1 le_rfl).trans (Q1 1)
  | more n ih _ =>
    rw [show Q 2 (n + 2) = Q 1 (n + 2) + Q 2 n from Q_rec 1 n, Q1, ih]
    omega

theorem a_split (n : ℕ) : D 3 n = a n + D 2 n := by
  unfold D a
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter
    (fun p : Nat.Partition n => PP 3 p.parts)) (fun p => PP 2 p.parts), add_comm,
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · congr 1
    refine Finset.filter_congr fun p _ => ⟨fun ⟨⟨hne, hpw⟩, h2⟩ => ?_, fun ⟨x, hx, hx3, hall⟩ => ?_⟩
    · obtain ⟨m, hm, hmin⟩ := ex_min _ hne
      obtain ⟨z, hz, w, hw, hzw⟩ : ∃ z ∈ p.parts, ∃ w ∈ p.parts, w + 2 < z := by
        simpa [PP, hne] using h2
      have := hpw z hz m hm
      have := hmin w hw
      obtain rfl : z = m + 3 := by omega
      exact ⟨m, Multiset.mem_toFinset.2 hm, hz, fun y hy => ⟨hmin y hy, hpw y hy m hm⟩⟩
    · rw [Multiset.mem_toFinset] at hx
      refine ⟨⟨fun h0 => by simp [h0] at hx, fun u hu v hv => ?_⟩, fun h => ?_⟩
      · have := hall u hu
        have := hall v hv
        omega
      · have := h.2 _ hx3 _ hx
        omega
  · congr 1
    exact Finset.filter_congr fun p _ => and_iff_right_of_imp fun h =>
      ⟨h.1, fun x hx y hy => by have := h.2 x hx y hy; omega⟩

theorem a_step (n : ℕ) : a (n + 6) + 3 * (n / 2) + 9 = a n + Q 3 (n + 6) + Q 3 (n + 3) := by
  have := a_split n
  have := a_split (n + 6)
  have : D 3 (n + 6) = Q 3 (n + 6) + D 3 (n + 3) := D_rec 3 (n + 3) (by norm_num)
  have : D 3 (n + 3) = Q 3 (n + 3) + D 3 n := D_rec 3 n (by norm_num)
  have : D 2 (n + 6) = Q 2 (n + 6) + D 2 (n + 4) := D_rec 2 (n + 4) (by norm_num)
  have : D 2 (n + 4) = Q 2 (n + 4) + D 2 (n + 2) := D_rec 2 (n + 2) (by norm_num)
  have : D 2 (n + 2) = Q 2 (n + 2) + D 2 n := D_rec 2 n (by norm_num)
  simp only [Q2] at *
  omega

theorem Q3f (n : ℕ) : Q 3 n = ((n + 3) ^ 2 + 6) / 12 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have e : ∀ m, Q 3 (m + 3) = Q 2 (m + 3) + Q 3 m := Q_rec 2
    rcases Nat.lt_or_ge n 6 with h | h
    · have h0 : Q 3 0 = 1 := by decide
      have h1 : Q 3 1 = 1 := by rw [Q_small 2 1 (by omega), Q2]
      have h2 : Q 3 2 = 2 := by rw [Q_small 2 2 le_rfl, Q2]
      interval_cases n <;> simp [e, Q2, h0, h1, h2]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [show m + 6 = m + 3 + 3 from rfl, e, e, Q2, Q2, ih m (by omega),
        show (m + 3 + 3 + 3) ^ 2 + 6 = (m + 3) ^ 2 + 6 + 12 * (m + 6) by ring,
        Nat.add_mul_div_left _ _ (by norm_num : 0 < 12)]
      omega

theorem a_vals (n : ℕ) (h : n < 6) : a n = n / 5 := by
  have s := a_split n
  have e3 : ∀ m, D 3 (m + 3) = Q 3 (m + 3) + D 3 m := fun m => D_rec 3 m (by norm_num)
  have e2 : ∀ m, D 2 (m + 2) = Q 2 (m + 2) + D 2 m := fun m => D_rec 2 m (by norm_num)
  interval_cases n
  · decide
  all_goals
    simp [e3, e2, D_small, Q2, Q3f, show D 3 0 = 0 by decide, show D 2 0 = 0 by decide] at s
    omega

theorem a_form (k : ℕ) : a (6 * k) + k = 2 * k ^ 3 ∧ a (6 * k + 1) = 2 * k ^ 3 + k ^ 2 ∧
    a (6 * k + 2) + k = 2 * k ^ 3 + 2 * k ^ 2 ∧ a (6 * k + 3) = 2 * k ^ 3 + 3 * k ^ 2 + 2 * k ∧
    a (6 * k + 4) = 2 * k ^ 3 + 4 * k ^ 2 + k ∧ a (6 * k + 5) = 2 * k ^ 3 + 5 * k ^ 2 + 4 * k + 1 := by
  induction k with
  | zero => simp [a_vals]
  | succ k ih =>
    have q : ∀ c, Q 3 (6 * k + c) = ((c + 3) ^ 2 + 6) / 12 + 3 * k ^ 2 + (c + 3) * k := fun c => by
      rw [Q3f, show (6 * k + c + 3) ^ 2 + 6 = (c + 3) ^ 2 + 6 + 12 * (3 * k ^ 2 + (c + 3) * k) by ring,
        Nat.add_mul_div_left _ _ (by norm_num : 0 < 12), add_assoc]
    have s0 := a_step (6 * k)
    have s1 := a_step (6 * k + 1)
    have s2 := a_step (6 * k + 2)
    have s3 := a_step (6 * k + 3)
    have s4 := a_step (6 * k + 4)
    have s5 := a_step (6 * k + 5)
    simp only [add_assoc, Nat.reduceAdd, q] at s0 s1 s2 s3 s4 s5
    norm_num at s0 s1 s2 s3 s4 s5
    ring_nf at *
    omega

theorem conj (n : ℕ) : a (n + 1) = a n + d n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 6 with h | h
    · have := a_form 1
      norm_num at this
      interval_cases n <;> simp [a_vals, d] <;> omega
    · obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 6 ∧ n = 6 * k + r + 6 :=
        ⟨(n - 6) / 6, (n - 6) % 6, Nat.mod_lt _ (by norm_num), by omega⟩
      have := a_form k
      have := a_form (k + 1)
      have := a_form (k + 2)
      have := ih (6 * k + r + 1) (by omega)
      have := ih (6 * k + r + 4) (by omega)
      rw [d]
      split_ifs <;> interval_cases r <;> ring_nf at * <;> omega

end OMA.A128508Proof

theorem OMA.solution : OMA.R_oeis_a128508_R1.H2 := by
  exact fun n _ => OMA.A128508Proof.conj n
