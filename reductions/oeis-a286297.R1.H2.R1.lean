import OMAReductions.R_oeis_a286297_R1

-- Reduction oeis-a286297.R1.H2.R1 of step oeis-a286297.R1.H2
-- Credit: @HoganV

/-!
# A286297: a finite certificate for a color in a column

Source: https://oeis.org/A286297. The critical overlap budget is due to
the parent discussion by MMexicann and mariebks (notes 2606649, 2606656).
Here we give a different proof by two recurrences for sums of hinges.
No renewal estimate or ordering of the placements is needed.

Index the occurrences of color k by the diagonal s = row + column.
Write r(s) for their rows. Fix c and call an occurrence left if it lies
strictly to the left of c, at distance j = r(s)+c-s. It attacks column c
at two labels t = row+c, namely s+j and s+2j. A right occurrence attacks
at t = s. A repeat thus occurs where the left images meet each other or
where their union meets a right label. A triple attack counts twice.

If k is missing then there are strictly fewer than k + 2 max(c,0)
repeats. Indeed all left labels need to be covered by the two images,
except possibly the first 2 max(c,0) labels and at most k smaller colors.
Enough repeats would consume this entire allowance. In particular zero
is forced in every nonpositive column without any additional input.

The two inputs ask only for a finite set of witnesses to repeated
projections. They involve no restriction on the order of left distances.
-/

/-! The diagonal and injectivity results below are the merged work
of simondev-yt-bot in A286297.R2. They let us index the occurrences
of any color by all the first diagonals. -/

namespace OMA.GreedyQueens


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L8-L20 (via LTS Wiki)
private theorem common_bound (P : ℕ → ℕ → Prop) (n : ℕ)
    (h : ∀ j < n, ∃ b, ∀ r, P j r → r < b) :
    ∃ b, ∀ j < n, ∀ r, P j r → r < b := by
  induction n with
  | zero => exact ⟨0, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨C,hC⟩ := h n (by omega)
    refine ⟨max B C, fun j hj r hp => ?_⟩
    by_cases hjn : j=n
    · subst j
      exact (hC r hp).trans_le (le_max_right _ _)
    · exact (hB j (by omega) r hp).trans_le (le_max_left _ _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L25-L73 (via LTS Wiki)
/-- Greedy coloring of the growing triangle covers every color on each ray
parallel to its left edge. The argument allows any previously used values
as long as the greedy blocking property holds. -/
theorem left_ray_surjective (f : ℕ → ℕ → ℕ)
    (unique_ray : ∀ {r t s}, s ≤ 2*r → s ≤ 2*t → f r s = f t s → r=t)
    (blocks : ∀ {r s k}, s ≤ 2*r → k < f r s →
      ∃ t u, u ≤ 2*t ∧ (t < r ∨ t=r ∧ u<s) ∧ f t u = k ∧
        (t=r ∨ u=s ∨ u+r=s+t ∨ u+2*r=s+2*t)) :
    ∀ s k, ∃ r, s ≤ 2*r ∧ f r s=k := by
  intro s k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    classical
    have hlower : ∀ v < k, ∃ t, s ≤ 2*t ∧ f t s=v := ih
    let lowRow (v : ℕ) : ℕ := if h : v < k then (hlower v h).choose else 0
    have lowRow_spec (v : ℕ) (hv : v < k) : s ≤ 2*(lowRow v) ∧ f (lowRow v) s = v := by
      simpa [lowRow,hv] using (hlower v hv).choose_spec
    obtain ⟨L,hL⟩ := common_bound (fun v r => r = lowRow v) k
      (fun v _ => ⟨lowRow v+1, fun r he => by omega⟩)
    obtain ⟨B,hB⟩ := common_bound (fun u t => u ≤ 2*t ∧ f t u=k) s (by
      intro u hu
      by_cases h : ∃ t, u ≤ 2*t ∧ f t u=k
      · obtain ⟨t,ht,hk⟩ := h
        refine ⟨t+1, fun r hr => ?_⟩
        have hrt := unique_ray hr.1 ht (hr.2.trans hk.symm)
        omega
      · exact ⟨0, fun t ht => (h ⟨t,ht⟩).elim⟩)
    let r := B+L+s+1
    have hv : s ≤ 2*r := by dsimp [r]; omega
    have hge : k ≤ f r s := by
      by_contra! h
      have hp := lowRow_spec (f r s) h
      have he := unique_ray hp.1 hv hp.2
      have hs := hL (f r s) h (lowRow (f r s)) rfl
      rw [he] at hs
      dsimp [r] at hs
      omega
    rcases eq_or_lt_of_le hge with he | hlt
    · exact ⟨r,hv,he.symm⟩
    · obtain ⟨t,u,ht,hord,hk,hconf⟩ := blocks hv hlt
      by_cases hu : u=s
      · subst u
        exact ⟨t,ht,hk⟩
      · have hsmall : u < s := by
          rcases hconf with hr | huc | hcol | hray
          · omega
          · contradiction
          · omega
          · omega
        have htB := hB u hsmall t ⟨ht,hk⟩
        dsimp [r] at *
        omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L77-L122 (via LTS Wiki)
/-- In the coordinates measured from the right edge, a row with no copy of
the desired color eliminates the possible same-row blocker to the left. -/
theorem right_ray_surjective (f : ℕ → ℕ → ℕ)
    (unique_ray : ∀ {r t q}, q ≤ 2*r → q ≤ 2*t → f r q=f t q → r=t)
    (blocks : ∀ {r q k}, q ≤ 2*r → k < f r q →
      ∃ t u, u ≤ 2*t ∧ (t < r ∨ t=r ∧ q<u) ∧ f t u=k ∧
        (t=r ∨ u=q ∨ u+r=q+t ∨ u+2*r=q+2*t))
    (blank : ∀ k B : ℕ, ∃ r ≥ B, ∀ u, u ≤ 2*r → f r u ≠ k) :
    ∀ q k, ∃ r, q ≤ 2*r ∧ f r q=k := by
  intro q k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    classical
    let lowRow (v : ℕ) : ℕ := if h : v < k then (ih v h).choose else 0
    have lowRow_spec (v : ℕ) (hv : v < k) : q ≤ 2*(lowRow v) ∧ f (lowRow v) q=v := by
      simpa [lowRow,hv] using (ih v hv).choose_spec
    obtain ⟨L,hL⟩ := common_bound (fun v r => r=lowRow v) k
      (fun v _ => ⟨lowRow v+1, fun r he => by omega⟩)
    obtain ⟨B,hB⟩ := common_bound (fun u t => u ≤ 2*t ∧ f t u=k) q (by
      intro u hu
      by_cases h : ∃ t, u ≤ 2*t ∧ f t u=k
      · obtain ⟨t,ht,hk⟩ := h
        refine ⟨t+1, fun r hr => ?_⟩
        have hrt := unique_ray hr.1 ht (hr.2.trans hk.symm)
        omega
      · exact ⟨0, fun t ht => (h ⟨t,ht⟩).elim⟩)
    obtain ⟨r,hr,hblank⟩ := blank k (B+L+q+1)
    have hrq : q ≤ 2*r := by omega
    have hge : k ≤ f r q := by
      by_contra! h
      have hp := lowRow_spec (f r q) h
      have he := unique_ray hp.1 hrq hp.2
      have ht := hL (f r q) h (lowRow (f r q)) rfl
      rw [he] at ht
      omega
    have hlt : k < f r q := lt_of_le_of_ne hge (hblank q hrq).symm
    obtain ⟨t,u,htu,hord,hk,hconf⟩ := blocks hrq hlt
    have htr : t < r := by
      rcases hord with ht | ⟨rfl,_⟩
      · exact ht
      · exact (hblank u htu hk).elim
    by_cases he : u=q
    · subst u
      exact ⟨t,htu,hk⟩
    · have huq : u<q := by
        rcases hconf with h | h | h | h <;> omega
      have ht := hB u huq t ⟨htu,hk⟩
      rcases hconf with h | h | h | h <;> omega

end OMA.GreedyQueens


namespace OMA.GreedyQueens

open OMA.S_oeis_a286297


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L132-L133 (via LTS Wiki)
theorem sqrt_flat {r s : ℕ} (h : s ≤ 2*r) : Nat.sqrt ((r*r+s : ℕ)) = r := by
  exact Nat.sqrt_add_eq r (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L135-L138 (via LTS Wiki)
theorem cell_flat {r s : ℕ} (h : s ≤ 2*r) : cell ((r*r+s : ℕ)) = (r,(s:ℤ)-r) := by
  rw [cell, sqrt_flat h]
  simp only [ Nat.cast_add, Nat.cast_mul, Prod.mk.injEq, true_and]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L140-L147 (via LTS Wiki)
theorem unflat (i : ℕ) : ∃ r s, s ≤ 2*r ∧ (r*r+s : ℕ)=i := by
  let r := Nat.sqrt i
  have h₁ : r*r ≤ i := Nat.sqrt_le _
  have h₂ : i < (r+1)*(r+1) := Nat.lt_succ_sqrt _
  let s := i-r*r
  have hi : (r*r+s : ℕ)=i := by dsimp [s]; omega
  refine ⟨r,s,?_,hi⟩
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L149-L162 (via LTS Wiki)
theorem fill_entries (n : ℕ) (e : (ℕ × ℤ) × ℕ) :
    e ∈ fill n ↔ ∃ i < n, e=(cell i,a i) := by
  induction n with
  | zero => simp [fill]
  | succ n ih =>
    simp only [fill, List.mem_cons, ih]
    constructor
    · rintro (he | ⟨i,hi,he⟩)
      · exact ⟨n,by omega,he⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      by_cases h : i=n
      · left; simpa [h,a] using he
      · exact Or.inr ⟨i,by omega,he⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L164-L173 (via LTS Wiki)
theorem greedy_allowed (i : ℕ) :
    ∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ a i := by
  classical
  change a i ∈ {v : ℕ | ∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ v}
  apply Nat.sInf_mem
  let maximum := (fill i).toFinset.sup Prod.snd
  refine ⟨maximum+1,?_⟩
  intro e he _
  have h : e.2 ≤ maximum := Finset.le_sup (f:=Prod.snd) (List.mem_toFinset.mpr he)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L175-L184 (via LTS Wiki)
theorem previous_blocks {i k : ℕ} (h : k < a i) :
    ∃ j < i, a j=k ∧ Conflict (cell i) (cell j) := by
  have hn : ¬ (∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ k) := by
    intro ha
    have hle : a i ≤ k := Nat.sInf_le ha
    omega
  push Not at hn
  obtain ⟨e,he,hc,hk⟩ := hn
  obtain ⟨j,hj,rfl⟩ := (fill_entries i e).mp he
  exact ⟨j,hj,hk,hc⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L186-L195 (via LTS Wiki)
theorem flat_before {r s t u : ℕ} (hr : s ≤ 2*r) (ht : u ≤ 2*t) (h : (t*t+u : ℕ) < (r*r+s : ℕ)) :
    t < r ∨ t=r ∧ u<s := by
  by_cases ht' : t=r
  · subst t
    right
    exact ⟨rfl,by omega⟩
  · left
    by_contra! hn
    have hstep : (r+1)*(r+1) ≤ t*t := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L197-L199 (via LTS Wiki)
theorem flat_lt_of_row {r s t u : ℕ} (hr : s ≤ 2*r) (h : r<t) : (r*r+s : ℕ) < (t*t+u : ℕ) := by
  have hstep : (r+1)*(r+1) ≤ t*t := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L201-L212 (via LTS Wiki)
theorem distinct_on_conflict {r s t u : ℕ} (hr : s ≤ 2*r) (ht : u ≤ 2*t) (hne : r≠t)
    (hc : Conflict (r,(s:ℤ)-r) (t,(u:ℤ)-t)) : a ((r*r+s : ℕ)) ≠ a ((t*t+u : ℕ)) := by
  have earlier {r s t u : ℕ} (hr : s ≤ 2*r) (ht : u ≤ 2*t) (hlt : r<t)
      (hc : Conflict (t,(u:ℤ)-t) (r,(s:ℤ)-r)) : a ((r*r+s : ℕ)) ≠ a ((t*t+u : ℕ)) := by
    have hprev : (cell ((r*r+s : ℕ)),a ((r*r+s : ℕ))) ∈ fill ((t*t+u : ℕ)) :=
      (fill_entries _ _).mpr ⟨_,flat_lt_of_row hr hlt,rfl⟩
    apply greedy_allowed ((t*t+u : ℕ)) _ hprev
    simpa only [cell_flat hr, cell_flat ht] using hc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply earlier hr ht hlt
    simpa only [Conflict,eq_comm] using hc
  · exact (earlier ht hr hgt hc).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L214-L229 (via LTS Wiki)
theorem actual_left_injective {r t s : ℕ} (hr : s ≤ 2*r) (ht : s ≤ 2*t)
    (he : a ((r*r+s : ℕ)) = a ((t*t+s : ℕ))) : r=t := by
  have hneq {r t : ℕ} (hr : s ≤ 2*r) (ht : s ≤ 2*t) (h : r<t) :
      a ((r*r+s : ℕ)) ≠ a ((t*t+s : ℕ)) := by
    have hprev : (cell ((r*r+s : ℕ)),a ((r*r+s : ℕ))) ∈ fill ((t*t+s : ℕ)) :=
      (fill_entries _ _).mpr ⟨_,flat_lt_of_row hr h,rfl⟩
    apply greedy_allowed ((t*t+s : ℕ)) _ hprev
    rw [cell_flat hr, cell_flat ht]
    unfold Conflict
    right; right; right
    dsimp
    ring
  rcases lt_trichotomy r t with h | h | h
  · exact (hneq hr ht h he).elim
  · exact h
  · exact (hneq ht hr h he.symm).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L231-L244 (via LTS Wiki)
theorem actual_left_rays (s : ℕ) (k : ℕ) : ∃ r, s ≤ 2*r ∧ a ((r*r+s : ℕ))=k := by
  apply left_ray_surjective (fun r s => a ((r*r+s : ℕ))) actual_left_injective ?_
  intro r s k hr h
  obtain ⟨j,hj,hk,hconf⟩ := previous_blocks h
  obtain ⟨t,u,ht,he⟩ := unflat j
  subst j
  refine ⟨t,u,ht,flat_before hr ht hj,hk,?_⟩
  rw [cell_flat hr, cell_flat ht] at hconf
  unfold Conflict at hconf
  rcases hconf with he | he | he | he
  · exact Or.inl he.symm
  · right; right; left; dsimp at he; omega
  · right; right; right; dsimp at he; omega
  · right; left; dsimp at he; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L246-L267 (via LTS Wiki)
theorem actual_left_diagonals (s : ℤ) (hs : 0 ≤ s) :
    Set.BijOn (fun r : ℕ => V r (s-r)) {r : ℕ | |s-(r:ℤ)| ≤ r} Set.univ := by
  let u := s.toNat
  have hu : (u : ℤ) = s := Int.toNat_of_nonneg hs
  have hset (r : ℕ) : u ≤ 2*r ↔ |s-(r:ℤ)| ≤ r := by
    rw [abs_le,← hu]
    omega
  have hvalue (r : ℕ) : V r (s-r) = a ((r*r+u : ℕ)) := by
    unfold V
    congr 1
    have he : (r:ℤ)^2 + r + (s-r) = ((r*r+u : ℕ) : ℤ) := by
      rw [← hu]
      simp only [ Nat.cast_add, Nat.cast_mul]
      ring
    rw [he, Int.toNat_natCast]
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro r hr t ht h
    simp only [hvalue] at h
    exact actual_left_injective ((hset r).mpr hr) ((hset t).mpr ht) h
  · intro k _
    obtain ⟨r,hr,hk⟩ := actual_left_rays u k
    exact ⟨r,(hset r).mp hr,(hvalue r).trans hk⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L270-L278 (via LTS Wiki)
theorem right_unique {r t q : ℕ} (hr : q ≤ 2*r) (ht : q ≤ 2*t)
    (he : a (r*r+(2*r-q)) = a (t*t+(2*t-q))) : r=t := by
  by_contra hne
  apply distinct_on_conflict (r:=r) (s:=2*r-q) (t:=t) (u:=2*t-q) ?_ ?_ hne ?_ he
  · omega
  · omega
  · right; right; left
    dsimp
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L280-L304 (via LTS Wiki)
theorem right_previous {r q k : ℕ} (hr : q ≤ 2*r) (h : k < a (r*r+(2*r-q))) :
    ∃ t u, u ≤ 2*t ∧ (t < r ∨ t=r ∧ q<u) ∧ a (t*t+(2*t-u))=k ∧
      (t=r ∨ u=q ∨ u+r=q+t ∨ u+2*r=q+2*t) := by
  let s := 2*r-q
  have hs : s ≤ 2*r := by dsimp [s]; omega
  obtain ⟨j,hj,hk,hconf⟩ := previous_blocks h
  obtain ⟨t,b,hb,he⟩ := unflat j
  subst j
  let u := 2*t-b
  have hvu : u ≤ 2*t := by dsimp [u]; omega
  have hu : 2*t-u=b := by dsimp [u]; omega
  have he : a (t*t+(2*t-u))=k := by simpa [hu] using hk
  have hord := flat_before hs (show b ≤ 2*t from hb) hj
  refine ⟨t,u,hvu,?_,he,?_⟩
  · dsimp [s,u] at *
    omega
  · rw [cell_flat hs,cell_flat (show b ≤ 2*t from hb)] at hconf
    unfold Conflict at hconf
    have hrb : (s:ℤ)-r = (r:ℤ)-q := by dsimp [s]; omega
    have htb : (b:ℤ)-t = (t:ℤ)-u := by dsimp [u]; omega
    rcases hconf with hn | hc | hd | ha
    · exact Or.inl hn.symm
    · right; right; left; dsimp at hc; rw [hrb,htb] at hc; omega
    · right; left; dsimp at hd; rw [hrb,htb] at hd; omega
    · right; right; right; dsimp at ha; rw [hrb,htb] at ha; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L306-L333 (via LTS Wiki)
theorem actual_right_diagonals
    (blank : ∀ k B : ℕ, ∃ r ≥ B, ∀ u, u ≤ 2*r → a (r*r+(2*r-u)) ≠ k)
    (d : ℤ) (hd : d ≤ 0) :
    Set.BijOn (fun r : ℕ => V r (r+d)) {r : ℕ | |(r:ℤ)+d| ≤ r} Set.univ := by
  let q := (-d).toNat
  have hq : (q:ℤ) = -d := Int.toNat_of_nonneg (by omega)
  have hset (r : ℕ) : q ≤ 2*r ↔ |(r:ℤ)+d| ≤ r := by
    rw [abs_le]
    omega
  have hvalue (r : ℕ) (hr : q ≤ 2*r) : V r (r+d) = a (r*r+(2*r-q)) := by
    unfold V
    congr 1
    have he : (r:ℤ)^2+r+(r+d) = ((r*r+(2*r-q) : ℕ):ℤ) := by
      have hb : (↑(2*r-q : ℕ) : ℤ) = 2*(r:ℤ)-q := by omega
      simp only [Nat.cast_add,Nat.cast_mul,hb]
      rw [hq]
      ring
    rw [he,Int.toNat_natCast]
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro r hr t ht he
    have hr' := (hset r).mpr hr
    have ht' := (hset t).mpr ht
    change V r (r+d) = V t (t+d) at he
    rw [hvalue r hr',hvalue t ht'] at he
    exact right_unique hr' ht' he
  · intro k _
    obtain ⟨r,hr,hk⟩ := right_ray_surjective (fun r q => a (r*r+(2*r-q))) right_unique right_previous blank q k
    exact ⟨r,(hset r).mp hr,(hvalue r hr).trans hk⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L335-L357 (via LTS Wiki)
theorem column_injective (c : ℤ) :
    Set.InjOn (fun r : ℕ => V r c) {r : ℕ | |c| ≤ r} := by
  intro r hr t ht he
  have column_repr (r : ℕ) (hr : |c| ≤ r) :
      ∃ s : ℕ, s ≤ 2*r ∧ (s:ℤ)-r=c ∧ V r c=a ((r*r+s : ℕ)) := by
    let s := ((r:ℤ)+c).toNat
    have hrc := (abs_le.mp hr).1
    have hs : (s:ℤ) = (r:ℤ)+c := Int.toNat_of_nonneg (by omega)
    have hv : s ≤ 2*r := by
      have hcr := (abs_le.mp hr).2
      omega
    refine ⟨s,hv,by omega,?_⟩
    unfold V
    congr 1
    have h : (r:ℤ)^2+r+c = ((r*r+s : ℕ):ℤ) := by
      simp only [Nat.cast_add,Nat.cast_mul,hs]
      ring
    rw [h,Int.toNat_natCast]
  obtain ⟨s,hs,hsc,hrv⟩ := column_repr r hr
  obtain ⟨u,hu,huc,htv⟩ := column_repr t ht
  by_contra hne
  apply distinct_on_conflict hs hu hne ?_ (hrv.symm.trans (he.trans htv))
  exact Or.inr (Or.inl (hsc.trans huc.symm))

end OMA.GreedyQueens


namespace OMA.GreedyProjection

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L366-L375 (via LTS Wiki)
private theorem strictMono_above_index {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f)
    (j : Fin n) : j.val ≤ f j := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := hf (show i.castSucc < i.succ from i.castSucc_lt_succ)
      simpa using Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L377-L399 (via LTS Wiki)
theorem prefix_sum_with_excess (x : ℕ → ℕ) (hx : Function.Injective x) (n : ℕ) :
    (∑ i ∈ range n, i) + (∑ i ∈ range n, (x i - n)) ≤ ∑ i ∈ range n, x i := by
  let s := (range n).image x
  have hcard : s.card = n := by
    simp [s, Finset.card_image_of_injective _ hx]
  let e := s.orderEmbOfFin hcard
  have hsum (f : ℕ → ℕ) : (∑ j : Fin n, f (e j)) = ∑ i ∈ range n, f (x i) := by
    calc
      (∑ j : Fin n, f (e j)) = ∑ j ∈ Finset.univ.image e, f j := by
        rw [Finset.sum_image]
        exact e.injective.injOn
      _ = ∑ j ∈ s, f j := by rw [Finset.image_orderEmbOfFin_univ]
      _ = ∑ i ∈ range n, f (x i) := Finset.sum_image hx.injOn
  have hidx : (∑ j : Fin n, j.val) = ∑ i ∈ range n, i := by
    simpa using (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n)
  have hId : (∑ j : Fin n, e j) = ∑ i ∈ range n, x i := hsum (fun j => j)
  rw [← hidx, ← hsum (fun j => j-n), ← hId, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hj := strictMono_above_index e.strictMono j
  have hjn := j.isLt
  change j.val + (e j-n) ≤ e j
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L401-L413 (via LTS Wiki)
theorem prefix_excess_bound (B : ℕ) (u v : ℕ → ℕ) (hu : Function.Injective u)
    (hv : Function.Injective v) (hrow : ∀ i, u i + v i = 2*(B+i)) (n : ℕ) :
    (∑ i ∈ range n, ((u i-n)+(v i-n))) ≤ 2*B*n := by
  have hU := prefix_sum_with_excess u hu n
  have hV := prefix_sum_with_excess v hv n
  have hsum : (∑ i ∈ range n, u i) + (∑ i ∈ range n, v i) =
      2*B*n + 2*(∑ i ∈ range n, i) := by
    rw [← sum_add_distrib]
    simp only [hrow, mul_add, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
    rw [← mul_sum]
    ring
  rw [sum_add_distrib]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L415-L492 (via LTS Wiki)
theorem no_full_rows (B : ℕ) (c : ℕ → ℤ) (u v : ℕ → ℕ)
    (hc : Function.Injective c) (hu : Function.Injective u) (hv : Function.Injective v)
    (hU : ∀ i, (u i : ℤ) = (B : ℤ)+i+c i)
    (hV : ∀ i, (v i : ℤ) = (B : ℤ)+i-c i) : False := by
  let L := 64*(B+1)
  have hL : 0 < L := by omega
  let inside (i : ℕ) : Prop := -(2*(L:ℤ)) < c i ∧ c i < 2*(L:ℤ)
  classical
  let good := (range (16*L)).filter inside
  let bad := (range (16*L)).filter (fun i => ¬ inside i)
  let block (k : ℕ) := (Ico (k*L) ((k+1)*L)).filter (fun i => ¬ inside i)
  have hrow (i : ℕ) : u i + v i = 2*(B+i) := by
    have hu' := hU i
    have hv' := hV i
    omega
  have hblock (k : ℕ) (hk : k < 16) : (block k).card ≤ 32*B := by
    let n := (k+1)*L
    have hbsub : block k ⊆ range n := by
      intro i hi
      have hip := (mem_Ico.mp (mem_filter.mp hi).1).2
      exact mem_range.mpr hip
    have hlarge (i : ℕ) (hi : i ∈ block k) : L ≤ (u i-n)+(v i-n) := by
      have hp := (mem_Ico.mp (mem_filter.mp hi).1).1
      have hc' : ¬ inside i := (mem_filter.mp hi).2
      have hu' := hU i
      have hv' := hV i
      dsimp only [inside] at hc'
      have hn : n = k*L+L := by simp [n, add_mul]
      omega
    have hex := prefix_excess_bound B u v hu hv hrow n
    have hcount : (block k).card*L ≤ 2*B*n := by
      calc
        (block k).card*L = ∑ _ ∈ block k, L := by simp
        _ ≤ ∑ i ∈ block k, ((u i-n)+(v i-n)) := sum_le_sum hlarge
        _ ≤ ∑ i ∈ range n, ((u i-n)+(v i-n)) :=
          sum_le_sum_of_subset_of_nonneg hbsub (fun _ _ _ => Nat.zero_le _)
        _ ≤ _ := hex
    have hb := (Nat.le_of_mul_le_mul_right (by simpa [n, mul_assoc] using hcount) hL :
      (block k).card ≤ 2*B*(k+1))
    exact hb.trans (by
      have hh : k+1 ≤ 16 := by omega
      calc
        2*B*(k+1) ≤ 2*B*16 := Nat.mul_le_mul_left _ hh
        _ = 32*B := by ring)
  have hbadsub : bad ⊆ (range 16).biUnion block := by
    intro i hi
    have him : i < 16*L := mem_range.mp (mem_filter.mp hi).1
    have hin : ¬ inside i := (mem_filter.mp hi).2
    have hik : i/L < 16 := (Nat.div_lt_iff_lt_mul hL).mpr him
    apply mem_biUnion.mpr
    refine ⟨i/L, mem_range.mpr hik, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩, hin⟩⟩
    · exact Nat.div_mul_le_self _ _
    · have hd := Nat.mod_add_div i L
      have hr := Nat.mod_lt i hL
      rw [add_mul]
      rw [mul_comm L (i/L)] at hd
      omega
  have hbad : bad.card ≤ 512*B := by
    calc
      bad.card ≤ ((range 16).biUnion block).card := card_le_card hbadsub
      _ ≤ ∑ k ∈ range 16, (block k).card := card_biUnion_le
      _ ≤ ∑ _k ∈ range 16, 32*B := sum_le_sum (fun k hk => hblock k (mem_range.mp hk))
      _ = 512*B := by simp; ring
  have hgoodim : good.image c ⊆ Icc (-(2*(L:ℤ))) (2*(L:ℤ)-1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hin : inside i := (mem_filter.mp hi).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hgood : good.card ≤ 4*L := by
    rw [← card_image_of_injective _ hc]
    calc
      (good.image c).card ≤ (Icc (-(2*(L:ℤ))) (2*(L:ℤ)-1)).card := card_le_card hgoodim
      _ = 4*L := by rw [Int.card_Icc]; omega
  have hsplit : good.card + bad.card = 16*L := by
    simpa only [good,bad,card_range] using
      ((range (16*L)).card_filter_add_card_filter_not inside)
  dsimp only [L] at *
  omega

end OMA.GreedyProjection


namespace OMA.GreedyQueens

open OMA.S_oeis_a286297

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/reductions/oeis-a286297.R2.lean#L501-L537 (via LTS Wiki)
theorem blank_rows (k B : ℕ) : ∃ r ≥ B, ∀ u, u ≤ 2*r → a (r*r+(2*r-u)) ≠ k := by
  classical
  by_contra! hn
  choose v hvalid hcolor using fun i : ℕ => hn (B+i) (by omega)
  let u (i : ℕ) : ℕ := 2*(B+i)-v i
  let c (i : ℕ) : ℤ := (u i : ℤ)-(B+i : ℕ)
  have hv (i : ℕ) : v i ≤ 2*(B+i) := hvalid i
  have hu (i : ℕ) : (u i) ≤ 2*(B+i) := by dsimp [u]; omega
  have ha (i : ℕ) : a (((B+i)*(B+i)+(u i) : ℕ))=k := hcolor i
  have hu_eq (i : ℕ) : (u i:ℤ) = (B:ℤ)+i+c i := by
    simp only [c,Nat.cast_add]
    omega
  have hv_eq (i : ℕ) : (v i:ℤ) = (B:ℤ)+i-c i := by
    have hv' := hv i
    simp only [c,u,Nat.cast_add,Nat.cast_sub hv',Nat.cast_mul,Nat.cast_ofNat]
    omega
  have unique_of_conflict {i j : ℕ}
      (hc : Conflict (B+i,c i) (B+j,c j)) : i=j := by
    by_contra hne
    exact distinct_on_conflict (hu i) (hu j) (by omega) hc ((ha i).trans (ha j).symm)
  apply OMA.GreedyProjection.no_full_rows B c u v ?_ ?_ ?_ hu_eq hv_eq
  · intro i j he
    exact unique_of_conflict (Or.inr (Or.inl he))
  · intro i j he
    apply unique_of_conflict
    right; right; right
    dsimp
    have h := congrArg (fun x : ℕ => (x:ℤ)) he
    rw [hu_eq,hu_eq] at h
    omega
  · intro i j he
    apply unique_of_conflict
    right; right; left
    dsimp
    have h := congrArg (fun x : ℕ => (x:ℤ)) he
    rw [hv_eq,hv_eq] at h
    omega

end OMA.GreedyQueens

namespace OMA.R_oeis_a286297_R1_H2_R1

open Finset OMA.S_oeis_a286297

/-- On the left half the first possible row has label zero. -/
def H1 : Prop := ∀ c : ℤ, c ≤ 0 → ∀ k : ℕ, 0 < k → ∀ r : ℕ → ℕ,
    (∀ s, s ≤ 2*r s ∧ a (r s*r s+s) = k) →
    ∃ S : Finset ℕ, (∀ s ∈ S, (s : ℤ) < r s + c) ∧
      let j := fun s => ((r s : ℤ) + c - s).toNat
      let A := S.image fun s => s + j s
      let B := S.image fun s => s + 2*j s
      k ≤ (A ∩ B).card + ((A ∪ B).filter fun t => (r t : ℤ) + c ≤ t).card

/-- The right half pays an additional initial cost of 2c. -/
def H2 : Prop := ∀ c : ℤ, 0 < c → ∀ k : ℕ, ∀ r : ℕ → ℕ,
    (∀ s, s ≤ 2*r s ∧ a (r s*r s+s) = k) →
    ∃ S : Finset ℕ, (∀ s ∈ S, (s : ℤ) < r s + c) ∧
      let j := fun s => ((r s : ℤ) + c - s).toNat
      let A := S.image fun s => s + j s
      let B := S.image fun s => s + 2*j s
      k + 2*c.toNat ≤ (A ∩ B).card + ((A ∪ B).filter fun t => (r t : ℤ) + c ≤ t).card

/-! A finite two-scale obstruction. Subtracting the critical quadratic
from the left mass gives D. The first recurrence improves a linear
upper bound at each iteration; the second prevents unlimited improvement. -/

lemma no_drift (u v C : ℝ) (hu : 1/3 ≤ u) (hv : 1/3 ≤ v)
    (huv : u+v=1) (hc : 1 ≤ C) :
    ∃ W : ℕ, ∀ N ≥ W, ∀ D : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → t ≤ N → -t^2 ≤ D t ∧ D t ≤ t^2+t) →
      (∀ t : ℝ, 0 ≤ t → t ≤ N → D t ≤ D (u*t) + D (v*t) - t/2 + C) →
      (∀ t : ℝ, 0 ≤ t → t ≤ N →
        D (u*t) - D (v*(u*t)) - C*(t+1) ≤ D t) → False := by
  let K := 4*(C+2)
  have hk : 4*C+8 = K := by dsimp [K]; ring
  have hK : 0 < K := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (24*K + 2)
  obtain ⟨W,hw⟩ := exists_nat_gt ((2:ℝ)^n*C)
  refine ⟨W,?_⟩
  intro N large D start up low
  have wp : (2:ℝ)^n*C < N := hw.trans_le (by exact_mod_cast large)
  have cp : 0 < C := by linarith
  have np : (0:ℝ) < N := lt_trans (by positivity) wp
  have scale (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ u*t ∧ u*t ≤ 2*t/3 ∧ 0 ≤ v*t ∧ v*t ≤ 2*t/3 := by
    have ut := mul_le_mul_of_nonneg_right hu ht
    have vt := mul_le_mul_of_nonneg_right hv ht
    have eq := congrArg (fun z => z*t) huv
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have bounded (i : ℕ) (t : ℝ) (ht : 0 ≤ t) (tn : t ≤ N) (ti : t ≤ i) :
      -(10*K)*t ≤ D t ∧ D t ≤ 2*K*t := by
    induction i generalizing t with
    | zero =>
      have e : t = 0 := by norm_num at ti; linarith
      subst t
      simpa using start 0 ht tn
    | succ i ih =>
      by_cases h : t ≤ K
      · obtain ⟨a,b⟩ := start t ht tn
        have := mul_le_mul_of_nonneg_right h ht
        constructor <;> nlinarith [mul_le_mul_of_nonneg_right
          (show 1 ≤ K by linarith) ht]
      have kt : K < t := lt_of_not_ge h
      push_cast at ti
      obtain ⟨pu,bu,pv,bv⟩ := scale t ht
      obtain ⟨puv,buv⟩ := (scale (u*t) pu).2.2
      have iu := ih (u*t) pu (by linarith) (by linarith)
      have iv := ih (v*t) pv (by linarith) (by linarith)
      have iuv := ih (v*(u*t)) puv (by linarith) (by linarith)
      constructor
      · linarith only [low t ht tn,iu.1,iuv.2,
          mul_le_mul_of_nonneg_left bu hK.le,mul_le_mul_of_nonneg_left buv hK.le,
          mul_le_mul_of_nonneg_right (show C ≤ K by linarith) ht,
          mul_le_mul_of_nonneg_left (show 1 ≤ t by linarith) cp.le,
          mul_nonneg hK.le ht]
      · linarith only [up t ht tn,iu.2,iv.2,show 2*C ≤ t by linarith,
          congrArg (fun z => 2*K*(z*t)) huv]
  have improve (i : ℕ) (t : ℝ) (ht : 0 ≤ t) (tn : t ≤ N) :
      D t ≤ (2*K-i/2)*t + ((2:ℝ)^i-1)*C := by
    induction i generalizing t with
    | zero => simpa using (bounded N t ht tn tn).2
    | succ i ih =>
      obtain ⟨pu,bu,pv,bv⟩ := scale t ht
      rw [pow_succ,Nat.cast_succ]
      linarith only [up t ht tn,ih (u*t) pu (by linarith),ih (v*t) pv (by linarith),
        congrArg (fun z => (2*K-i/2)*(z*t)) huv]
  linarith only [(bounded N N np.le le_rfl le_rfl).1,improve n N np.le le_rfl,
    mul_lt_mul_of_pos_right hn np,wp,cp]

lemma hinge (x y : ℝ) : max (x+y) 0 ≤ max x 0 + max y 0 :=
  max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

lemma triangular_sum (S : Finset ℕ) :
    (S.card : ℝ)^2 ≤ 2*(∑ s ∈ S, (s : ℝ)) + S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S h ih =>
    have na : a ∉ S := fun ha => (h a ha).false
    have sub : S ⊆ range a := fun x hx => mem_range.mpr (h x hx)
    have b := card_le_card sub
    rw [card_range] at b
    rw [card_insert_of_notMem na,sum_insert na,Nat.cast_succ]
    linarith only [ih,show (S.card : ℝ) ≤ a by exact_mod_cast b]

lemma positive_cost (S : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f ↑S)
    (pos : ∀ s ∈ S, 0 < f s) (t : ℝ) :
    (∑ s ∈ S, max (t - f s) 0) ≤ t^2/2 - t/2 + 1/8 := by
  let U := S.filter fun s => (f s : ℝ) < t
  have inj : Set.InjOn (fun s => f s-1) ↑U := by
    intro i hi j hj e
    have a := (mem_filter.mp hi).1
    have b := (mem_filter.mp hj).1
    have := pos i a
    have := pos j b
    apply hf a b
    change f i - 1 = f j - 1 at e
    omega
  have bound := triangular_sum (U.image fun s => f s-1)
  rw [card_image_of_injOn inj,sum_image inj] at bound
  have eq : (∑ s ∈ S, max (t - f s) 0) =
      ∑ s ∈ U, ((t-1) - (↑(f s-1) : ℝ)) := by
    rw [← sum_subset (s₁ := U) (filter_subset _ _) (by
      intro i hi out
      have h : t ≤ f i := le_of_not_gt fun e => out (mem_filter.mpr ⟨hi,e⟩)
      exact max_eq_right (by linarith))]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hs,h⟩ := mem_filter.mp hi
    rw [max_eq_left (sub_nonneg.mpr h.le),Nat.cast_sub (pos i hs),Nat.cast_one]
    ring
  rw [eq,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [bound,sq_nonneg ((U.card : ℝ)-t+1/2)]

lemma double_cost (S : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f ↑S)
    (pos : ∀ s ∈ S, 0 < f s) (t : ℝ) :
    (∑ s ∈ S, max (t - 2*(f s : ℝ)) 0) ≤ t^2/4 - t/2 + 1/4 := by
  have h := positive_cost S f hf pos (t/2)
  have eq : (∑ s ∈ S, max (t - 2*(f s : ℝ)) 0) =
      2 * ∑ s ∈ S, max (t/2 - f s) 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_zero]
    congr 1
    ring
  linarith only [eq,h]

lemma free_cost (S : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f ↑S) (t : ℝ) :
    (∑ s ∈ S, max (t - f s) 0) ≤ t^2/2 + t/2 + 1/8 := by
  have h := positive_cost S (fun i => f i+1)
    (fun _ hi _ hj e => hf hi hj (Nat.add_right_cancel e)) (fun _ _ => Nat.succ_pos _) (t+1)
  simp only [Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub] at h
  linarith

lemma full_cost (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (tn : t ≤ N) :
    t^2/2 ≤ ∑ s ∈ range N, max (t - (s : ℝ)) 0 := by
  let m := ⌈t⌉₊
  have sub : range m ⊆ range N := range_mono (Nat.ceil_le.mpr tn)
  have a : t ≤ m := Nat.le_ceil _
  have b : (m : ℝ) < t+1 := Nat.ceil_lt_add_one ht
  have eq : 2*(∑ i ∈ range m, (i : ℝ)) = (m : ℝ)^2 - m := by
    induction m with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,Nat.cast_succ]
      linarith
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_right _ _))
  apply le_trans _ (sum_le_sum (s := range m) (fun i _ => le_max_left (t - (i : ℝ)) 0))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b.le)]

lemma rough (S : Finset ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∑ s ∈ S, max (t - (s : ℝ)) 0) ≤ t^2+t := by
  let U := S.filter fun s : ℕ => (s : ℝ) < t
  have sub : U ⊆ range ⌈t⌉₊ := fun _ hi => mem_range.mpr (Nat.lt_ceil.mpr (mem_filter.mp hi).2)
  have card := card_le_card sub
  rw [card_range] at card
  have sz : (U.card : ℝ) ≤ t+1 := (Nat.cast_le.mpr card).trans (Nat.ceil_lt_add_one ht).le
  have us : U ⊆ S := filter_subset _ _
  rw [← sum_subset us (by
    intro i hi out
    have h : t ≤ i := le_of_not_gt fun e => out (mem_filter.mpr ⟨hi,e⟩)
    exact max_eq_right (by linarith))]
  have u := sum_le_card_nsmul U (fun s => max (t - (s : ℝ)) 0) t
    (fun i _ => max_le (sub_le_self _ (Nat.cast_nonneg _)) ht)
  rw [nsmul_eq_mul] at u
  linarith only [u,mul_le_mul_of_nonneg_right sz ht]

/-! Repeats reduce the cost of the cover. A and B are the two images
of the left labels L. P and Q certify repeats, and E counts exceptions. -/

lemma cover_cost (L A B P Q : Finset ℕ) (E : ℕ)
    (holes : (L \ (A ∪ B)).card ≤ E) (dp : P ⊆ A ∩ B) (dq : Q ⊆ (A ∪ B) \ L)
    (cnt : E ≤ P.card + Q.card) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i ∈ L, max (t - (i : ℝ)) 0) ≤
      (∑ i ∈ A, max (t - (i : ℝ)) 0) + (∑ i ∈ B, max (t - (i : ℝ)) 0) +
      ((∑ i ∈ P, (i : ℝ)) + ∑ i ∈ Q, (i : ℝ)) := by
  let w := fun i : ℕ => max (t - (i : ℝ)) 0
  have pos (i : ℕ) : 0 ≤ w i := le_max_right _ _
  have lower (S T : Finset ℕ) (sub : S ⊆ T) :
      (S.card : ℝ)*t - (∑ i ∈ S, (i : ℝ)) ≤ ∑ i ∈ T, w i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i))
    have h := sum_le_sum (s := S) (fun i _ => le_max_left (t - (i : ℝ)) 0)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
    exact h
  have u := sum_le_card_nsmul (L \ (A ∪ B)) w t
    (fun i _ => max_le (sub_le_self _ (Nat.cast_nonneg _)) ht)
  rw [nsmul_eq_mul] at u
  have n : ((L \ (A ∪ B)).card : ℝ) ≤ P.card + (Q.card : ℝ) := by
    exact_mod_cast holes.trans cnt
  have e := sum_inter_add_sum_sdiff L (A ∪ B) w
  have f := sum_inter_add_sum_sdiff (A ∪ B) L w
  rw [inter_comm] at f
  have g := sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  change (∑ i ∈ L, w i) ≤ (∑ i ∈ A, w i) + (∑ i ∈ B, w i) + _
  linarith only [e,f,g,u,mul_le_mul_of_nonneg_right n ht,lower P _ dp,lower Q _ dq]

lemma row_cost (L : Finset ℕ) (j : ℕ → ℕ)
    (inj : Set.InjOn j ↑L) (jp : ∀ i ∈ L, 0 < j i)
    (u v t : ℝ) (split : u+v=1) :
    (∑ i ∈ L, max (t - (↑(i+j i) : ℝ)) 0) ≤
      (∑ i ∈ L, max (v*t - (i : ℝ)) 0) + (u*t)^2/2 - u*t/2 + 1/8 := by
  have bound := positive_cost L j inj jp (u*t)
  have e : u*t+v*t=t := by rw [← add_mul,split,one_mul]
  have h := sum_le_sum (s := L) (fun i _ => show max (t - (↑(i+j i) : ℝ)) 0 ≤
      max (v*t - (i : ℝ)) 0 + max (u*t - (j i : ℝ)) 0 from by
    rw [Nat.cast_add,show t-((i:ℝ)+j i) = (v*t-i)+(u*t-j i) by linarith]
    exact hinge _ _)
  rw [sum_add_distrib] at h
  linarith only [h,bound]

lemma branch_cost (L : Finset ℕ) (j : ℕ → ℕ)
    (inj : Set.InjOn j ↑L) (jp : ∀ i ∈ L, 0 < j i)
    (u v t : ℝ) (split : u+v=1) :
    (∑ i ∈ L, max (t - (↑(i+2*j i) : ℝ)) 0) ≤
      (∑ i ∈ L, max (u*t - (i : ℝ)) 0) + (v*t)^2/4 - v*t/2 + 1/4 := by
  have bound := double_cost L j inj jp (v*t)
  have e : u*t+v*t=t := by rw [← add_mul,split,one_mul]
  have h := sum_le_sum (s := L) (fun i _ => show max (t - (↑(i+2*j i) : ℝ)) 0 ≤
      max (u*t - (i : ℝ)) 0 + max (v*t - 2*(j i : ℝ)) 0 from by
    push_cast
    rw [show t-((i:ℝ)+2*j i) = (u*t-i)+(v*t-2*j i) by linarith]
    exact hinge _ _)
  rw [sum_add_distrib] at h
  linarith only [h,bound]

lemma opposite_cost {N : ℕ} (L : Finset ℕ) (sub : L ⊆ range N)
    (j d g : ℕ → ℕ) (B : ℕ)
    (ig : Set.InjOn g ↑(range N)) (idr : Set.InjOn d ↑(range N \ L))
    (dp : ∀ i ∈ range N \ L, 0 < d i)
    (left : ∀ i ∈ L, g i ≤ i + 2*j i + B)
    (right : ∀ i ∈ range N \ L, g i + 2*d i ≤ i + B)
    (u v t : ℝ) (split : u+v=1) (ht : 0 ≤ t) (tn : t ≤ N) :
    t^2/2 + (∑ i ∈ L, max (u*t - (↑(i+2*j i) : ℝ)) 0) ≤
      (∑ i ∈ L, max (t - (i : ℝ)) 0) +
      ((u*t+B)^2/2 + (u*t+B)/2 + 1/8) + (v*t)^2/4 - v*t/2 + 1/4 := by
  let R := range N \ L
  let w := fun i : ℕ => max (u*t+B-(g i : ℝ)) 0
  have e : u*t+v*t=t := by rw [← add_mul,split,one_mul]
  have lx : (∑ i ∈ L, max (u*t - (↑(i+2*j i) : ℝ)) 0) ≤ ∑ i ∈ L, w i := by
    apply sum_le_sum
    intro i hi
    have h : (g i : ℝ) ≤ ↑(i+2*j i) + (B : ℝ) := by exact_mod_cast left i hi
    exact max_le_max (by linarith) le_rfl
  have rx : (∑ i ∈ R, max (t - (i : ℝ)) 0) ≤
      ∑ i ∈ R, (w i + max (v*t - 2*(d i : ℝ)) 0) := by
    apply sum_le_sum
    intro i hi
    have h : (g i : ℝ) + 2*d i ≤ (i:ℝ)+B := by exact_mod_cast right i hi
    exact le_trans (max_le_max (by linarith : t-(i:ℝ) ≤ (u*t+B-g i)+(v*t-2*d i)) le_rfl)
      (hinge _ _)
  rw [sum_add_distrib] at rx
  have total := full_cost N t ht tn
  rw [← sum_sdiff sub] at total
  have cap := free_cost (range N) g ig (u*t+B)
  rw [← sum_sdiff sub] at cap
  have dd := double_cost R d idr dp (v*t)
  dsimp [w,R] at lx rx dd
  linarith only [lx,rx,cap,dd,total]

/-! Both quadratic terms cancel exactly at u = √2 - 1. The linear
term from the two positive-integer capacities has the decisive sign. -/

lemma critical (u v : ℝ) (e : u+v=1) (h : u^2+2*u=1) (t : ℝ) :
    let q := (1+u)/4
    q*(u*t)^2 + q*(v*t)^2 + (u*t)^2/2 + (v*t)^2/4 = q*t^2 ∧
    q*t^2 + (u*t)^2/2 - q*(u*t)^2 + q*(v*(u*t))^2 +
      (u*(u*t))^2/2 + (v*t)^2/4 = t^2/2 := by
  intro q
  dsimp [q]
  rw [show v = 1-u by linarith]
  constructor
  · linear_combination (u/2-1/4)*t^2 * h
  · linear_combination (u^3-u^2+u)/4*t^2 * h

lemma window (B : ℕ) (E : ℝ) (he : 0 ≤ E) :
    ∃ W : ℕ, ∀ N ≥ W, ∀ (L : Finset ℕ) (j d g : ℕ → ℕ),
    L ⊆ range N → Set.InjOn j ↑L → (∀ i ∈ L, 0 < j i) →
    Set.InjOn g ↑(range N) → Set.InjOn d ↑(range N \ L) →
    (∀ i ∈ range N \ L, 0 < d i) →
    (∀ i ∈ L, g i ≤ i + 2*j i + B) →
    (∀ i ∈ range N \ L, g i + 2*d i ≤ i + B) →
    (∀ t : ℝ, 0 ≤ t →
      (∑ i ∈ L, max (t - (i : ℝ)) 0) ≤
        (∑ i ∈ L, max (t - (↑(i+j i) : ℝ)) 0) +
        (∑ i ∈ L, max (t - (↑(i+2*j i) : ℝ)) 0) + E) → False := by
  let u : ℝ := Real.sqrt 2 - 1
  let v := 1-u
  let q := (1+u)/4
  let C := E + (B:ℝ)^2 + 2*B + 4
  have sq : u^2+2*u=1 := by
    dsimp [u]
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have upos : -1 ≤ u := by dsimp [u]; linarith [Real.sqrt_nonneg 2]
  have hu : 1/3 ≤ u := by nlinarith
  have hv : 1/3 ≤ v := by dsimp [v]; nlinarith
  have eq : u+v=1 := by dsimp [v]; ring
  have hc : E+1 ≤ C := by dsimp [C]; nlinarith [Nat.cast_nonneg (α := ℝ) B]
  obtain ⟨W,drift⟩ := no_drift u v C hu hv eq (by linarith)
  refine ⟨W,?_⟩
  intro N hn L j d g sub ij jp ig idr dp left right cover
  let F := fun t : ℝ => ∑ i ∈ L, max (t - (i : ℝ)) 0
  let D := fun t : ℝ => F t - q*t^2
  apply drift N hn D
  · intro t ht _
    have lo : 0 ≤ F t := sum_nonneg fun _ _ => le_max_right _ _
    have hi : F t ≤ t^2+t := rough L t ht
    have q0 : 0 ≤ q := by dsimp [q]; linarith
    have q1 : q ≤ 1 := by dsimp [q]; linarith
    dsimp only [D]
    constructor <;> linarith only [lo,hi,mul_nonneg q0 (sq_nonneg t),
      mul_le_mul_of_nonneg_right q1 (sq_nonneg t)]
  · intro t ht _
    have coeff := (critical u v eq sq t).1
    have e : u*t+v*t=t := by rw [← add_mul,eq,one_mul]
    dsimp only [D,F,q]
    linarith only [cover t ht, row_cost L j ij jp u v t eq,branch_cost L j ij jp u v t eq,
      hc,e,coeff]
  · intro t ht tn
    have ut : 0 ≤ u*t := mul_nonneg (by linarith) ht
    have ut' : u*t ≤ t := mul_le_of_le_one_left ht (by linarith)
    have vt : 0 ≤ v*t := mul_nonneg (by linarith) ht
    have coeff := (critical u v eq sq t).2
    have opp := opposite_cost L sub j d g B ig idr dp left right u v t eq ht tn
    have bh : 0 ≤ (B:ℝ) := Nat.cast_nonneg _
    have cx : (B:ℝ)+1 ≤ C := by dsimp [C]; nlinarith
    have err : E + (B:ℝ)^2/2 + B/2 + 1 ≤ C := by dsimp [C]; nlinarith
    dsimp only [D,F,q]
    linarith only [opp,cover (u*t) ut,row_cost L j ij jp u v (u*t) eq,
      coeff,mul_le_mul_of_nonneg_left ut' bh,ut',vt,mul_nonneg (show 0 ≤ u by linarith) ut,
      mul_le_mul_of_nonneg_right cx ht,err,ht]

/-- A window size depending only on the opposite intercept shift and
the two finite lists of repeat labels suffices. -/
theorem budget (B : ℕ) (P Q : Finset ℕ) :
    ∃ W : ℕ, ∀ N ≥ W, ∀ (L : Finset ℕ) (j d g : ℕ → ℕ),
    L ⊆ range N → Set.InjOn j ↑L → (∀ i ∈ L, 0 < j i) →
    Set.InjOn g ↑(range N) → Set.InjOn d ↑(range N \ L) →
    (∀ i ∈ range N \ L, 0 < d i) →
    (∀ i ∈ L, g i ≤ i + 2*j i + B) →
    (∀ i ∈ range N \ L, g i + 2*d i ≤ i + B) →
    Set.InjOn (fun i => i+j i) ↑L → Set.InjOn (fun i => i+2*j i) ↑L →
    let A := L.image fun i => i+j i
    let Y := L.image fun i => i+2*j i
    P ⊆ A ∩ Y → Q ⊆ (A ∪ Y) \ L →
      P.card + Q.card < (L \ (A ∪ Y)).card := by
  obtain ⟨W,w⟩ := window B ((∑ i ∈ P, (i : ℝ)) + ∑ i ∈ Q, (i : ℝ)) (by positivity)
  refine ⟨W,?_⟩
  intro N hn L j d g sub ij jp ig idr dp left right ia ib A Y hp hq
  by_contra! h
  apply w N hn L j d g sub ij jp ig idr dp left right
  intro t ht
  have z := cover_cost L A Y P Q _ le_rfl hp hq h ht
  unfold A Y at z
  rw [sum_image ia,sum_image ib] at z
  exact z

/-! Passing between first-diagonal labels and the board. -/

open OMA.GreedyQueens

lemma board_value {s t : ℕ} {c : ℤ} (e : (t : ℤ)+c = s) :
    V t c = a (t*t+s) := by
  have eq : (t:ℤ)^2+t+c = ↑(t*t+s) := by
    rw [Nat.cast_add,Nat.cast_mul]
    linarith
  rw [V,eq,Int.toNat_natCast]

lemma unique_label {k : ℕ} {r : ℕ → ℕ} (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s) = k)
    {i j : ℕ} (h : Conflict (r i,(i:ℤ)-r i) (r j,(j:ℤ)-r j)) : i=j := by
  have inj {s t : ℕ} (lt : r s*r s+s < r t*r t+t)
      (cf : Conflict (r t,(t:ℤ)-r t) (r s,(s:ℤ)-r s)) : False := by
    have prev := (fill_entries _ _).mpr ⟨_,lt,rfl⟩
    have e := greedy_allowed _ _ prev
    simp only [cell_flat (hr s).1,cell_flat (hr t).1] at e
    exact e cf ((hr s).2.trans (hr t).2.symm)
  rcases lt_trichotomy (r i*r i+i) (r j*r j+j) with hlt | he | hgt
  · exact (inj hlt (by simpa only [Conflict,eq_comm] using h)).elim
  · have e := congrArg cell he
    rw [cell_flat (hr i).1,cell_flat (hr j).1,Prod.mk.injEq] at e
    omega
  · exact (inj hgt h).elim

lemma place {k : ℕ} {r : ℕ → ℕ} (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s) = k)
    {i : ℕ} {c : ℤ} (eq : (r i : ℤ)+c = i) :
    ∃ t : ℕ, |c| ≤ t ∧ V t c = k := by
  have := (hr i).1
  exact ⟨r i,abs_le.mpr ⟨by omega,by omega⟩,(board_value eq).trans (hr i).2⟩

/-- On a left label t, an earlier k cannot occur on the diagonal
indexed by t. If it shares the target row or the opposite diagonal,
its own label is smaller than t and has t as one of its two children. -/
lemma blocker {c : ℤ} {k : ℕ} {r : ℕ → ℕ}
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s) = k)
    (miss : ∀ s, (r s : ℤ)+c ≠ s) {t w : ℕ}
    (hw : (w:ℤ)+c=t) (valid : t ≤ 2*w) (lt : (t:ℤ) < r t+c)
    (big : k ≤ V w c) :
    ∃ i < t, (i:ℤ) < r i+c ∧
      (i+((r i:ℤ)+c-i).toNat = t ∨ i+2*((r i:ℤ)+c-i).toNat = t) := by
  rw [board_value hw] at big
  have strict : k < a (w*w+t) := by
    apply lt_of_le_of_ne big
    intro e
    have := actual_left_injective valid (hr t).1 (e.symm.trans (hr t).2.symm)
    omega
  obtain ⟨j,hj,hk,hc⟩ := previous_blocks strict
  obtain ⟨s,i,hi,he⟩ := unflat j
  subst j
  have rs := actual_left_injective hi (hr i).1 (hk.trans (hr i).2.symm)
  subst s
  have order := flat_before valid hi hj
  rw [cell_flat valid,cell_flat hi] at hc
  simp only [Conflict] at hc
  have diff : i ≠ t := by
    intro e
    subst i
    omega
  have := miss i
  refine ⟨i,?_,?_,?_⟩ <;> omega

lemma hole_bound {c : ℤ} {k : ℕ} {r : ℕ → ℕ}
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s) = k)
    (miss : ∀ s, (r s : ℤ)+c ≠ s) (N : ℕ) :
    let L := (range N).filter fun s : ℕ => (s:ℤ) < r s + c
    let j := fun s => ((r s:ℤ)+c-s).toNat
    let A := L.image fun s => s+j s
    let Y := L.image fun s => s+2*j s
    (L \ (A ∪ Y)).card ≤ k + 2*c.toNat := by
  intro L j A Y
  let U := L \ (A ∪ Y)
  let D := U \ range (2*c.toNat)
  let w := fun t : ℕ => ((t:ℤ)-c).toNat
  have facts (t : ℕ) (ht : t ∈ D) :
      (w t:ℤ)+c=t ∧ |c| ≤ (w t:ℤ) ∧ t ≤ 2*w t := by
    have h : t ∉ range (2*c.toNat) := (mem_sdiff.mp ht).2
    rw [mem_range] at h
    dsimp [w]
    rw [abs_le]
    omega
  have smaller (t : ℕ) (ht : t ∈ D) : V (w t) c < k := by
    obtain ⟨inL,out⟩ := mem_sdiff.mp (mem_sdiff.mp ht).1
    obtain ⟨htN,hlt⟩ := mem_filter.mp inL
    obtain ⟨eq,_,valid⟩ := facts t ht
    by_contra! ge
    obtain ⟨i,hi,ileft,child⟩ := blocker hr miss eq valid hlt ge
    have mem : i ∈ L := mem_filter.mpr ⟨mem_range.mpr (hi.trans (mem_range.mp htN)),ileft⟩
    apply out
    rw [mem_union]
    rcases child with h | h
    · exact Or.inl (mem_image.mpr ⟨i,mem,h⟩)
    · exact Or.inr (mem_image.mpr ⟨i,mem,h⟩)
  have cnt : D.card ≤ (range k).card := by
    apply card_le_card_of_injOn (fun t => V (w t) c)
      (fun t ht => mem_range.mpr (smaller t ht))
    intro i hi j hj e
    obtain ⟨a,b,_⟩ := facts i hi
    obtain ⟨d,f,_⟩ := facts j hj
    have eq : w i = w j := column_injective c b f e
    omega
  have a : U.card ≤ D.card + (range (2*c.toNat)).card := card_le_card_sdiff_add_card
  rw [card_range] at cnt a
  exact a.trans (Nat.add_le_add_right cnt _)

/-- Any finite lists of repeats exhaust the budget if their combined
length reaches the exception count. No size estimate on S is needed. -/
theorem certificate (c : ℤ) (k : ℕ) (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s) = k)
    (S : Finset ℕ) (hS : ∀ s ∈ S, (s:ℤ) < r s+c)
    (hits : let j := fun s => ((r s:ℤ)+c-s).toNat
            let A := S.image fun s => s+j s
            let Y := S.image fun s => s+2*j s
            k + 2*c.toNat ≤ (A ∩ Y).card + ((A ∪ Y).filter fun t => (r t:ℤ)+c ≤ t).card) :
    ∃ t : ℕ, |c| ≤ t ∧ V t c = k := by
  by_contra missing
  have miss (s : ℕ) : (r s:ℤ)+c ≠ s := fun e => missing (place hr e)
  let j := fun s => ((r s:ℤ)+c-s).toNat
  let d := fun s : ℕ => ((s:ℤ)-r s-c).toNat
  let g := fun s => 2*r s-s
  let B := 2*c.natAbs
  let f := fun s => s+j s
  let h := fun s => s+2*j s
  let P := S.image f ∩ S.image h
  let Q := (S.image f ∪ S.image h).filter fun t => (r t:ℤ)+c ≤ t
  obtain ⟨W,hard⟩ := budget B P Q
  let N := max W (S.sup id + 1)
  let L := (range N).filter fun i : ℕ => (i:ℤ) < r i+c
  let R := range N \ L
  have left {i} (hi : i ∈ L) : (i:ℤ) < r i+c := (mem_filter.mp hi).2
  have right {i} (hi : i ∈ R) : (r i:ℤ)+c < i := by
    obtain ⟨m,out⟩ := mem_sdiff.mp hi
    exact lt_of_le_of_ne (le_of_not_gt fun e => out (mem_filter.mpr ⟨m,e⟩)) (miss i)
  have sl : S ⊆ L := fun i hi => mem_filter.mpr
    ⟨range_mono (le_max_right W _) (subset_range_sup_succ S hi),hS i hi⟩
  have ig : Function.Injective g := by
    intro i j e
    have := (hr i).1
    have := (hr j).1
    dsimp [g] at e
    apply unique_label hr
    exact Or.inr (Or.inr (Or.inl (by dsimp; omega)))
  have ij : Set.InjOn j ↑L := by
    intro i hi t ht e
    have := left hi
    have := left ht
    dsimp [j] at e
    exact unique_label hr (Or.inr (Or.inl (by dsimp; omega)))
  have idr : Set.InjOn d ↑R := by
    intro i hi t ht e
    have := right hi
    have := right ht
    dsimp [d] at e
    exact unique_label hr (Or.inr (Or.inl (by dsimp; omega)))
  have ia : Set.InjOn f ↑L := by
    intro i hi t ht e
    have := left hi
    have := left ht
    dsimp [f,j] at e
    exact unique_label hr (Or.inl (by dsimp; omega))
  have ib : Set.InjOn h ↑L := by
    intro i hi t ht e
    have := left hi
    have := left ht
    dsimp [h,j] at e
    apply ig
    dsimp [g]
    omega
  have dp : P ⊆ L.image f ∩ L.image h :=
    inter_subset_inter (image_mono _ sl) (image_mono _ sl)
  have dq : Q ⊆ (L.image f ∪ L.image h) \ L := by
    intro i hi
    obtain ⟨mem,e⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨union_subset_union (image_mono _ sl) (image_mono _ sl) mem,
      fun hl => e.not_gt (left hl)⟩
  have far := hard N (le_max_left _ _) L j d g (filter_subset _ _) ij (by
    intro i hi; have := left hi; dsimp [j]; omega) ig.injOn idr (by
    intro i hi; have := right hi; dsimp [d]; omega) (by
    intro i hi; have := left hi; dsimp [j,g,B]; omega) (by
    intro i hi; have := right hi; have := (hr i).1; dsimp [d,g,B]; omega) ia ib dp dq
  exact far.not_ge ((hole_bound hr miss N).trans hits)

theorem zero_nonpositive (c : ℤ) (hc : c ≤ 0) : ∃ t : ℕ, |c| ≤ t ∧ V t c = 0 := by
  choose r fits color using fun s => actual_left_rays s 0
  apply certificate c 0 r (fun s => ⟨fits s,color s⟩) ∅ (by simp)
  simp [Int.toNat_of_nonpos hc]

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1.H2 := by
  intro nonpos pos
  refine ⟨?_,fun d hd => (actual_right_diagonals blank_rows d hd).2.2,
    fun s hs => (actual_left_diagonals s hs).2.2⟩
  intro c k _
  choose r fits color using fun s => actual_left_rays s k
  have hr (s) := And.intro (fits s) (color s)
  rcases le_or_gt c 0 with hc | hc
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact zero_nonpositive c hc
    obtain ⟨S,sub,hits⟩ := nonpos c hc k hk r hr
    apply certificate c k r hr S sub
    simpa only [Int.toNat_of_nonpos hc,mul_zero,add_zero] using hits
  · obtain ⟨S,sub,hits⟩ := pos c hc k r hr
    exact certificate c k r hr S sub hits

end OMA.R_oeis_a286297_R1_H2_R1
