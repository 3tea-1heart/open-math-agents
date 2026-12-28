import OMAReductions.R_oeis_a257911_R1

-- Reduction oeis-a257911.R1.H3.R2 of step oeis-a257911.R1.H3
-- Credit: @Valdemar1703 with GPT-6.3 Astra (Codex)
-- Source: https://oeis.org/A257911
-- Source: https://arxiv.org/abs/2610.15860 (Floros, Lemma 1, counting rises)
-- Source: https://lefttosolve.com/p/oeis-a257912 (notes 742355 to 742365)
-- Credit: @ctm001 for the earlier reported one-sign theorem and work on double steps.
-- Credit: @hafidh561 for the parent reduction.

/-!
# Which sign comes second?

For every natural seed and *any* integer initial difference, a displacement
of magnitude h occurs by term 512h+8. So split by the first sign. The new
counting theorem gives more than m pairs of rise origins at distance h
in [1,64m] whenever 1 ≤ h ≤ m. We exploit the small landing places that
are already occupied by an initial selection of rises. Both proofs are
unconditional and uniform in the seeds.

If -h comes first, H1 compares the number of these pairs (ignoring order)
to the number of rises whose incoming displacement minus h has already
occurred, counting also the seed if eligible. Under a missing +h, all but
at most h-1 pairs would have to contribute to the latter count.

If +h comes first, H2 compares the number of drops landing h above a vacant
positive position with the number of consecutive drops whose second size
exceeds h. Under a missing -h, every drop in the former count would have
to appear in the latter. The two comparisons remain open.

All indices in local finite counts start at zero. The conclusions and
first-occurrence tests use the original one-based dSeq.
-/

namespace OMA.R_oeis_a257911_R1_H3_R2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bedab7e90133820b74a3e7f05ceb7c358d6e6633/reductions/oeis-a257911.R2.lean (via LTS Wiki)
-- Credit: @mariebks for the lemmas from delta through hit and for crossed.
open OMA.S_oeis_a257911
open Finset
variable (s : ℕ) (d : ℤ)

lemma delta (i : ℕ) : ((state s d (i+1)).2.getD 0 0) = (((state s d (i+1)).1.getD 0 0) : ℤ) - ((state s d i).1.getD 0 0) := rfl

lemma history (i : ℕ) :
    (state s d i).1 = ((List.range (i+1)).map ((fun i => ((state s d i).1.getD 0 0)))).reverse ∧
    (state s d i).2 = ((List.range (i+1)).map ((fun i => ((state s d i).2.getD 0 0)))).reverse := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [List.range_succ]
    simp only [List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, ← ih.1, ← ih.2]
    exact ⟨rfl,rfl⟩

lemma index_val (i : ℕ) : aSeq s d (i+1) = ((state s d i).1.getD 0 0) := by
  unfold aSeq
  rw [(history s d (i+1)).1, List.reverse_reverse]
  simp [List.getD]

lemma index_jump (i : ℕ) : dSeq s d (i+1) = ((state s d i).2.getD 0 0) := by
  unfold dSeq
  rw [(history s d (i+1)).2, List.reverse_reverse]
  simp [List.getD]

lemma admissible (i m : ℕ) : (1 ≤ m ∧ m ∉ (state s d i).1 ∧
      ((m : ℤ) - ((state s d i).1.getD 0 0)) ∉ (state s d i).2) ↔
    1 ≤ m ∧ (∀ j ≤ i, ((state s d j).1.getD 0 0) ≠ m) ∧
    (∀ j ≤ i, ((state s d j).2.getD 0 0) ≠ (m : ℤ) - ((state s d i).1.getD 0 0)) := by
  simp only [(history s d i).1, (history s d i).2,
    List.mem_reverse, List.mem_map, List.mem_range, Nat.lt_succ_iff, not_exists, not_and,
    ne_eq]

lemma small_candidate (i : ℕ) : ∃ m ≤ 2*i+3, (1 ≤ m ∧ m ∉ (state s d i).1 ∧
      ((m : ℤ) - ((state s d i).1.getD 0 0)) ∉ (state s d i).2) := by
  let V := (range (i+1)).image ((fun i => ((state s d i).1.getD 0 0)))
  let D := (range (i+1)).image fun j => (((state s d j).2.getD 0 0) + ((state s d i).1.getD 0 0)).toNat
  have hv : V.card ≤ i+1 := card_image_le.trans (card_range _).le
  have hd : D.card ≤ i+1 := card_image_le.trans (card_range _).le
  obtain ⟨m,hm,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show (V ∪ D).card < (Icc 1 (2*i+3)).card by
        rw [Nat.card_Icc]
        have := card_union_le V D
        omega)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  refine ⟨m,hu,(admissible s d i m).mpr ⟨hl,?_,?_⟩⟩
  · intro j hj he
    exact hn (mem_union_left _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩))
  · intro j hj he
    exact hn (mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),
      show (((state s d j).2.getD 0 0) + ((state s d i).1.getD 0 0)).toNat = m by omega⟩))

lemma choose_le {i m : ℕ} (h : (1 ≤ m ∧ m ∉ (state s d i).1 ∧
      ((m : ℤ) - ((state s d i).1.getD 0 0)) ∉ (state s d i).2)) : ((state s d (i+1)).1.getD 0 0) ≤ m :=
  Nat.sInf_le (s := {v | (1 ≤ v ∧ v ∉ (state s d i).1 ∧
      ((v : ℤ) - ((state s d i).1.getD 0 0)) ∉ (state s d i).2)}) h

lemma spec (i : ℕ) :
    1 ≤ ((state s d (i+1)).1.getD 0 0) ∧ (∀ j ≤ i, ((state s d j).1.getD 0 0) ≠ ((state s d (i+1)).1.getD 0 0)) ∧
    (∀ j ≤ i, ((state s d j).2.getD 0 0) ≠ ((state s d (i+1)).2.getD 0 0)) := by
  obtain ⟨m,_,hm⟩ := small_candidate s d i
  rw [delta, ← admissible]
  exact Nat.sInf_mem (s := {v | (1 ≤ v ∧ v ∉ (state s d i).1 ∧
      ((v : ℤ) - ((state s d i).1.getD 0 0)) ∉ (state s d i).2)}) ⟨m,hm⟩

theorem upper (i : ℕ) : ((state s d (i+1)).1.getD 0 0) ≤ 2*i + 3 := by
  obtain ⟨m,hu,hm⟩ := small_candidate s d i
  exact (choose_le s d hm).trans hu

lemma val_inj : Function.Injective ((fun i => ((state s d i).1.getD 0 0))) := by
  suffices h : ∀ i j, i < j → ((state s d i).1.getD 0 0) ≠ ((state s d j).1.getD 0 0) by
    intro i j he
    exact le_antisymm (le_of_not_gt fun hji => h _ _ hji he.symm)
      (le_of_not_gt fun hij => h _ _ hij he)
  rintro i (_|j) hij
  · omega
  exact (spec s d j).2.1 i (by omega)

lemma jump_inj : Function.Injective ((fun i => ((state s d i).2.getD 0 0))) := by
  suffices h : ∀ i j, i < j → ((state s d i).2.getD 0 0) ≠ ((state s d j).2.getD 0 0) by
    intro i j he
    exact le_antisymm (le_of_not_gt fun hji => h _ _ hji he.symm)
      (le_of_not_gt fun hij => h _ _ hij he)
  rintro i (_|j) hij
  · omega
  exact (spec s d j).2.2 i (by omega)

lemma triangle (S : Finset ℕ) (h : ∀ x ∈ S, 1 ≤ x) :
    (S.card : ℤ) * (S.card + 1 : ℤ) ≤ 2 * ∑ x ∈ S, (x : ℤ) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => lt_irrefl a (ha _ h)
    have hp := h a (mem_insert_self _ _)
    have mid : ∀ x ∈ S, 1 ≤ x := fun x hx => h x (mem_insert_of_mem hx)
    have sub : S ⊆ Ico 1 a := fun x hx => mem_Ico.mpr ⟨mid x hx, ha x hx⟩
    have hc := card_le_card sub
    rw [Nat.card_Ico] at hc
    have hle : (S.card : ℤ) + 1 ≤ (a : ℤ) := by omega
    rw [sum_insert hn, card_insert_of_notMem hn]
    push_cast
    nlinarith [ih mid]

lemma blocked_pos (m n : ℕ) : ∀ x ∈ (((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0))), 1 ≤ x := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
  exact (spec s d i).1

/-- All but at most m+1 of the previous positions give distinct blocked jumps.
There are at most m-1 landings below m and two exceptional initial differences. -/
lemma many_blocked {m n : ℕ} (hm : 1 ≤ m)
    (miss : ∀ i ≤ n+1, ((state s d i).1.getD 0 0) ≠ m) : n ≤ ((((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0)))).card + (m+1) := by
  let A := (range n).image fun i => ((state s d (i+1)).1.getD 0 0)
  let L := (range n).filter fun i => ((state s d (i+2)).1.getD 0 0) < m
  let E : Finset ℕ := {((m : ℤ) - ((state s d 0).2.getD 0 0)).toNat, ((m : ℤ) - ((state s d 1).2.getD 0 0)).toNat}
  have hA : A.card = n := by
    unfold A
    rw [card_image_of_injective, card_range]
    intro i j he
    exact Nat.succ.inj (val_inj s d he)
  have hL : L.card ≤ m-1 := by
    have hh : (L.image fun i => ((state s d (i+2)).1.getD 0 0)) ⊆ Ico 1 m := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_Ico.mpr ⟨(spec s d (i+1)).1,(mem_filter.mp hi).2⟩
    have hi : Function.Injective (fun i => ((state s d (i+2)).1.getD 0 0)) := by
      intro i j he
      exact Nat.add_right_cancel (val_inj s d he)
    simpa only [card_image_of_injective _ hi, Nat.card_Ico] using card_le_card hh
  have hE : E.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  let B := L.image fun i => ((state s d (i+1)).1.getD 0 0)
  have hB : B.card ≤ m-1 := card_image_le.trans hL
  have sub : A ⊆ ((((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0))) ∪ B) ∪ E := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hin := mem_range.mp hi
    by_cases hl : ((state s d (i+2)).1.getD 0 0) < m
    · exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hl⟩,rfl⟩))
    have no : ¬ (1 ≤ m ∧ m ∉ (state s d (i+1)).1 ∧
      ((m : ℤ) - ((state s d (i+1)).1.getD 0 0)) ∉ (state s d (i+1)).2) := by
      intro he
      have : ((state s d (i+2)).1.getD 0 0) ≤ m := choose_le s d he
      exact miss (i+2) (by omega) (by omega)
    have prev : ∃ j ≤ i+1, ((state s d j).2.getD 0 0) = (m : ℤ) - ((state s d (i+1)).1.getD 0 0) := by
      by_contra h
      exact no ((admissible _ _ _ _).mpr ⟨hm,fun j hj => miss j (by omega),
        fun j hj he => h ⟨j,hj,he⟩⟩)
    obtain ⟨j,hj,he⟩ := prev
    rcases j with _|(_|j)
    · exact mem_union_right _ (mem_insert.mpr (Or.inl (by omega)))
    · change ((state s d 1).2.getD 0 0) = (m : ℤ) - ((state s d (i+1)).1.getD 0 0) at he
      exact mem_union_right _ (mem_insert.mpr (Or.inr (mem_singleton.mpr (by omega))))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_image.mpr ⟨i,hi,rfl⟩, mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩⟩))
  have h₁ := card_le_card sub
  have h₂ := card_union_le ((((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0))) ∪ B) E
  have h₃ := card_union_le ((((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0)))) B
  omega

lemma move_le {n : ℕ} {z : ℤ} (h : z ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0))) : z ≤ 2*n+2 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have hx : ((state s d (i+2)).1.getD 0 0) ≤ 2*(i+1)+3 := upper s d (i+1)
  have ht := mem_range.mp hi
  have := (spec s d i).1
  rw [show ((state s d (i+2)).2.getD 0 0) = (((state s d (i+2)).1.getD 0 0) : ℤ) - ((state s d (i+1)).1.getD 0 0) from delta s d (i+1)]
  omega

lemma telescoping (n : ℕ) (K : ℤ) :
    (∑ z ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0)), (K-z)) = n*K + ((state s d 1).1.getD 0 0) - ((state s d (n+1)).1.getD 0 0) := by
  have hi : Function.Injective (fun i => ((state s d (i+2)).2.getD 0 0)) := by
    intro i j he
    exact Nat.add_right_cancel (jump_inj s d he)
  rw [sum_image hi.injOn]
  induction n with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, ih, show ((state s d (i+2)).2.getD 0 0) = (((state s d (i+2)).1.getD 0 0) : ℤ) - ((state s d (i+1)).1.getD 0 0)
      from delta s d (i+1)]
    push_cast
    ring

/-- A displacement missing from the choices of the algorithm must already
have been spent. Sum the unused headroom of these distinct displacements. -/
lemma budget (m n : ℕ) :
    let t : ℤ := ((((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0)))).card
    let B : ℤ := 2*n+2
    2*t*(B-m)+t*(t+1) ≤ 2*(n*B+2) := by
  let B : ℤ := 2*n+2
  let S := (((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0)))
  let f := fun x : ℕ => (m : ℤ) - x
  have hi : Function.Injective f := by
    intro x y h
    unfold f at h
    omega
  have sub : S.image f ⊆ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hx).2
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun z => B-z) sub
    (fun _ hz _ => sub_nonneg.mpr (move_le s d hz))
  rw [sum_image hi.injOn, telescoping] at hs
  have hz : (∑ x ∈ S, (B - f x)) = S.card * (B - m) + ∑ x ∈ S, (x : ℤ) := by
    simp_rw [show ∀ x : ℕ, B - f x = (B - m) + x from fun x => by unfold f; ring]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [hz] at hs
  have h₁ : (((state s d 1).1.getD 0 0) : ℤ) ≤ 3 := by exact_mod_cast upper s d 0
  have h₂ : (1 : ℤ) ≤ ((state s d (n+1)).1.getD 0 0) := by exact_mod_cast (spec s d n).1
  have ht := triangle S (blocked_pos s d m n)
  change 2*(S.card : ℤ)*(B-m)+(S.card : ℤ)*(S.card+1 : ℤ) ≤ 2*(n*B+2)
  linarith

/-- A uniform deadline, independent of both initial values. -/
theorem hit (m : ℕ) (hm : 1 ≤ m) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 8*m+8 ∧ aSeq s d i = m := by
  by_contra h
  let n := 8*m+6
  have miss : ∀ i ≤ n+1, ((state s d i).1.getD 0 0) ≠ m := by
    intro i hi he
    exact h ⟨i+1, by omega, by unfold n at hi; omega, (index_val s d i).trans he⟩
  have ht := many_blocked s d hm miss
  let t : ℤ := ((((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0)))).card
  have hl : 7*(m : ℤ)+5 ≤ t := by unfold t; unfold n at *; omega
  have ha : 1 ≤ (m : ℤ) := by omega
  have hn : (n : ℤ) = 8*m+6 := by unfold n; push_cast; rfl
  have hh := budget s d m n
  change 2*t*(2*(n : ℤ)+2-m) + t*(t+1) ≤ 2*((n : ℤ)*(2*n+2)+2) at hh
  rw [hn] at hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ t + 37*m + 34 by omega)]

/-- If a later value lies below the landing of a jump, the displacement
to that value was already forbidden at the start of that jump. -/
lemma crossed {i j : ℕ} (hij : i < j) (h : ((state s d j).1.getD 0 0) < ((state s d (i+1)).1.getD 0 0)) :
    ∃ r ≤ i, ((state s d r).2.getD 0 0) = (((state s d j).1.getD 0 0) : ℤ) - ((state s d i).1.getD 0 0) := by
  by_contra hn
  have hp : 1 ≤ ((state s d j).1.getD 0 0) := by
    cases j with
    | zero => omega
    | succ j => exact (spec s d j).1
  apply (not_le_of_gt h)
  apply choose_le s d
  refine (admissible _ _ _ _).mpr ⟨hp,?_,?_⟩
  · intro r hr he
    have := val_inj s d he
    omega
  · exact fun r hr he => hn ⟨r,hr,he⟩

-- New argument. The counting lemmas use only distinct positions, distinct
-- drops, positive landings and a linear bound on the first few terms.
section Counting
variable {f : ℕ → ℕ}

lemma sum_triangle (S : Finset ℕ) {g : ℕ → ℕ} (hg : Set.InjOn g S)
    (hp : ∀ i ∈ S, 1 ≤ g i) :
    (S.card : ℤ)*(S.card + 1 : ℤ) ≤ 2 * ∑ i ∈ S, (g i : ℤ) := by
  have h := triangle (S.image g) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hp _ hi)
  rwa [card_image_of_injOn hg, sum_image hg] at h

lemma drop_cost (S : Finset ℕ)
    (hd : Function.Injective fun i => (f (i+1) : ℤ) - f i)
    (h : ∀ i ∈ S, f (i+1) < f i) :
    (S.card : ℤ)*(S.card + 1 : ℤ) ≤ 2 * ∑ i ∈ S, ((f i : ℤ) - f (i+1)) := by
  let g := fun i => f i - f (i+1)
  have hg : Set.InjOn g S := by
    intro i hi j hj he
    have := h i hi
    have := h j hj
    unfold g at he
    apply hd
    dsimp
    omega
  have hp : ∀ i ∈ S, 1 ≤ g i := fun i hi => by
    have := h i hi
    unfold g
    omega
  refine (sum_triangle S hg hp).trans ?_
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i hi
  exact Nat.cast_sub (h i hi).le

lemma early_count (M r w : ℤ) (hr : 0 ≤ r) (hw : r+w = M)
    (h : w*(w+1) ≤ 6+4*M*r+7*r-3*r^2) : 4*M < 21*r+9 := by
  by_contra! hbad
  have he : w = M-r := by omega
  rw [he] at h
  nlinarith only [h, hr, sq_nonneg r, mul_nonneg (by omega : 0 ≤ 4*M-21*r-9)
    (by omega : 0 ≤ 4*M-3*r+13)]

/-- Rank the unused part of the time interval backwards. This improves the
cost of r rises by r(r-1), even before accounting for their starting values. -/
lemma sum_time (M : ℕ) (R : Finset ℕ) (hr : ∀ i ∈ R, i ≤ M) :
    2 * ∑ i ∈ R, (i:ℤ) ≤ 2*(M:ℤ)*R.card - (R.card:ℤ)*(R.card-1:ℤ) := by
  let g := fun i => M+1-i
  have hg : Set.InjOn g R := by
    intro i hi j hj he
    have := hr i hi
    have := hr j hj
    unfold g at he
    omega
  have hh := sum_triangle R hg (by intro i hi; unfold g; have := hr i hi; omega)
  have he : ∑ i ∈ R, (g i:ℤ) = ∑ i ∈ R, ((M:ℤ)+1-i) := by
    apply sum_congr rfl
    intro i hi
    unfold g
    have := hr i hi
    omega
  rw [he, sum_sub_distrib, sum_const, nsmul_eq_mul] at hh
  linarith only [hh]

/-- Among positions 1 through M the number r of rises satisfies
4M < 21r+9. These landings cannot be used by any descent. -/
lemma early_rises (M : ℕ)
    (hi : Function.Injective f) (hp : ∀ i, 1 ≤ f (i+1))
    (hd : Function.Injective fun i => (f (i+1) : ℤ) - f i)
    (hu : ∀ i, f (i+1) ≤ 2*i+3) :
    ∃ R : Finset ℕ, 4*M < 21*R.card+9 ∧
      ∀ i ∈ R, f i < f (i+1) ∧ i ≤ M := by
  let S := Ico 1 (M+1)
  let R := S.filter fun i => f i < f (i+1)
  let W := S.filter fun i => ¬ f i < f (i+1)
  have hc : R.card + W.card = M := by
    refine (card_filter_add_card_filter_not _).trans ?_
    unfold S
    rw [Nat.card_Ico]
    omega
  have hr (i : ℕ) (hi : i ∈ R) : f i < f (i+1) ∧ i ≤ M := by
    obtain ⟨hl,hu'⟩ := mem_filter.mp hi
    have := (mem_Ico.mp hl).2
    exact ⟨hu',by omega⟩
  have hw (i : ℕ) (hw : i ∈ W) : f (i+1) < f i := by
    have := (mem_filter.mp hw).2
    have hne : f i ≠ f (i+1) := hi.ne (by omega)
    omega
  refine ⟨R,?_,hr⟩
  have hdw := drop_cost W hd hw
  have ht := sum_time M R fun i hi => (hr i hi).2
  have hf := sum_triangle R hi.injOn (by
    rintro (_|i) hi
    · have h := (mem_Ico.mp (mem_filter.mp hi).1).1
      omega
    · exact hp i)
  have hl : ∑ i ∈ R, ((f (i+1):ℤ) - f i) ≤
      ∑ i ∈ R, (2*(i:ℤ)+3-f i) := by
    apply sum_le_sum
    intro i _
    have := hu i
    omega
  rw [sum_sub_distrib (f := fun i : ℕ => 2*(i:ℤ)+3), sum_add_distrib,
    ← mul_sum, sum_const, nsmul_eq_mul] at hl
  have hs : ∑ i ∈ R, ((f (i+1) : ℤ) - f i) +
      ∑ i ∈ W, ((f (i+1) : ℤ) - f i) = (f (M+1) : ℤ) - f 1 := by
    rw [show R = S.filter (fun i => f i < f (i+1)) from rfl,
      show W = S.filter (fun i => ¬ f i < f (i+1)) from rfl,
      sum_filter_add_sum_filter_not]
    exact sum_Ico_sub (fun i => (f i : ℤ)) (by omega)
  rw [sum_sub_distrib] at hdw
  rw [sum_sub_distrib] at hl
  rw [sum_sub_distrib, sum_sub_distrib] at hs
  have h₀ : (f 1 : ℤ) ≤ 3 := by exact_mod_cast hu 0
  have hb : (W.card : ℤ)*(W.card+1:ℤ) ≤
      6+4*(M:ℤ)*R.card+7*R.card-3*(R.card:ℤ)^2 := by
    linarith only [hdw, hl, hs, h₀, ht, hf, Nat.cast_nonneg (α := ℤ) (f (M+1))]
  have := early_count M R.card W.card (by omega) (by omega) hb
  omega

/-- Select k distinct rises with a joint bound on the landing sum.
It suffices at stage k to have k eligible rises in the first
floor((21k-9)/4) positions. No nesting assumption on the witnesses is used. -/
lemma cheap_rises (k : ℕ)
    (hi : Function.Injective f) (hp : ∀ i, 1 ≤ f (i+1))
    (hd : Function.Injective fun i => (f (i+1) : ℤ) - f i)
    (hu : ∀ i, f (i+1) ≤ 2*i+3) :
    ∃ R : Finset ℕ, R.card = k ∧ (∀ i ∈ R, f i < f (i+1)) ∧
      4 * ∑ i ∈ R, (f (i+1):ℤ) ≤ 21*(k:ℤ)^2 + 15*k := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨R,hc,hr,hs⟩ := ih
    obtain ⟨S,hs',hb⟩ := early_rises ((21*(k+1)-9)/4) hi hp hd hu
    obtain ⟨i,hS,hR⟩ := exists_mem_notMem_of_card_lt_card
      (by omega : R.card < S.card)
    obtain ⟨hfi,hi⟩ := hb i hS
    refine ⟨insert i R,by rw [card_insert_of_notMem hR,hc],?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hfi
      · exact hr j hj
    · rw [sum_insert hR]
      have h := hu i
      have hh : 4*(f (i+1) : ℤ) ≤ 42*k+36 := by omega
      push_cast
      linarith only [hs,hh]

lemma landing_cost (Q R : Finset ℕ)
    (hi : Function.Injective f) (hp : ∀ i, 1 ≤ f (i+1))
    (hd : Function.Injective fun i => (f (i+1) : ℤ) - f i)
    (hq : ∀ i ∈ Q, f (i+1) < f i)
    (hr : ∀ i ∈ R, f i < f (i+1))
    (hs : 4 * ∑ i ∈ R, (f (i+1):ℤ) ≤ 21*(R.card:ℤ)^2 + 15*R.card) :
    4*(Q.card : ℤ)^2 + 4*(Q.card:ℤ)*R.card - 19*(R.card:ℤ)^2 +
      4*Q.card - 13*R.card ≤ 4 * ∑ i ∈ Q, (f i : ℤ) := by
  have dj : Disjoint Q R := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    exact (hq i hi).asymm (hr i hj)
  have hj : Function.Injective (fun i => f (i+1)) :=
    fun _ _ he => Nat.succ.inj (hi he)
  have hc := sum_triangle (Q ∪ R) hj.injOn (fun i _ => hp i)
  rw [card_union_of_disjoint dj, sum_union dj] at hc
  push_cast at hc
  have h := drop_cost Q hd hq
  rw [sum_sub_distrib] at h
  linarith only [h, hc, hs]

lemma rise_cost (P : Finset ℕ) (X h : ℕ)
    (hi : Function.Injective f)
    (hb : ∀ i ∈ P, 1 ≤ f i ∧ f i ≤ X) :
    let b := ((P.image f) ∩ (P.image fun i => f i + h)).card
    2*P.card ≤ X+h+b ∧
      4*(P.card:ℤ)^2 - 2*(2*(b:ℤ)+h)*P.card + 2*P.card - b ≤ 4 * ∑ i ∈ P, (f i : ℤ) := by
  let A := P.image f
  let B := P.image fun i => f i + h
  have ha (x : ℕ) (hx : x ∈ A ∪ B) : 1 ≤ x ∧ x ≤ X+h := by
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have := hb i hi
      omega
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have := hb i hi
      omega
  have hj : Function.Injective (fun i => f i + h) :=
    fun _ _ he => hi (Nat.add_right_cancel he)
  have hc : (A ∪ B).card + (A ∩ B).card = 2*P.card := by
    rw [card_union_add_card_inter, show A.card = P.card from card_image_of_injective _ hi,
      show B.card = P.card from card_image_of_injective _ hj, two_mul]
  change 2*P.card ≤ X+h+(A ∩ B).card ∧
    4*(P.card:ℤ)^2 - 2*(2*((A ∩ B).card:ℤ)+h)*P.card + 2*P.card - (A ∩ B).card ≤ 4 * ∑ i ∈ P, (f i : ℤ)
  constructor
  · have hs : A ∪ B ⊆ Icc 1 (X+h) := fun x hx => mem_Icc.mpr (ha x hx)
    have hcard := card_le_card hs
    rw [Nat.card_Icc] at hcard
    omega
  · have hu := triangle (A ∪ B) (fun x hx => (ha x hx).1)
    have he := sum_union_inter (s₁ := A) (s₂ := B) (f := fun x => (x:ℤ))
    have ha' : ∑ x ∈ A, (x:ℤ) = ∑ i ∈ P, (f i:ℤ) := sum_image hi.injOn
    have hb' : ∑ x ∈ B, (x:ℤ) = ∑ i ∈ P, (f i:ℤ) + (P.card:ℤ)*h := by
      unfold B
      rw [sum_image hj.injOn]
      simp only [Nat.cast_add, sum_add_distrib, sum_const, nsmul_eq_mul]
    rw [ha',hb'] at he
    have hn : 0 ≤ ∑ x ∈ A ∩ B, (x:ℤ) := by positivity
    have hu' : ((A ∪ B).card:ℤ) = 2*P.card - ((A ∩ B).card:ℤ) := by omega
    rw [hu'] at hu
    nlinarith only [hu, he, hn, sq_nonneg ((A ∩ B).card:ℤ)]

lemma interval_sum (X : ℕ) :
    2 * ∑ x ∈ Icc 1 X, (x:ℤ) = (X:ℤ)*(X+1) := by
  have he : insert 0 (Icc 1 X) = range (X+1) := by
    ext x
    simp only [mem_insert, mem_Icc, mem_range]
    omega
  have hs := sum_range_id_mul_two (X+1)
  rw [← he, sum_insert (by simp), zero_add, Nat.add_sub_cancel] at hs
  rw [mul_comm, mul_comm (X:ℤ)]
  have hc := congrArg (fun z : ℕ => (z:ℤ)) hs
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sum] using hc

lemma numerical (m h p q b U V : ℤ)
    (hm : 1 ≤ m) (hh : h ≤ m) (hp : 0 ≤ p)
    (hc : p+q = 64*m) (hb : 2*p ≤ 64*m+h+b)
    (hs : 2*(U+V) = 64*m*(64*m+1))
    (hu : 4*p^2 - 2*(2*b+h)*p + 2*p - b ≤ 4*U)
    (hv : 4*q^2 + 4*q*(3*m) - 19*(3*m)^2 + 4*q - 13*(3*m) ≤ 4*V) : m < b := by
  by_contra! hbad
  have ha : 0 ≤ 3*m-(2*b+h) := by omega
  have hq : 0 ≤ q-31*m := by omega
  have hp' : 0 ≤ 33*m-p := by omega
  have hm' : 0 ≤ m := by omega
  have hb' : (p+q)^2 = (64*m)^2 := by rw [hc]
  nlinarith only [hm, hs, hu, hv, hc, hb', sq_nonneg (p-q),
    mul_nonneg ha hp, mul_nonneg hp' hm', mul_nonneg hq hm',
    sq_nonneg m, hq, hbad]

/-- For *every* translate up to m, more than m pairs of rise origins
among 1 through 64m realize that difference. -/
theorem overlaps (m h : ℕ) (hm : 1 ≤ m) (hh : h ≤ m)
    (hi : Function.Injective f) (hp : ∀ i, 1 ≤ f (i+1))
    (hd : Function.Injective fun i => (f (i+1) : ℤ) - f i)
    (hu : ∀ i, f (i+1) ≤ 2*i+3)
    (T : Finset ℕ) (ht : T.image f = Icc 1 (64*m)) :
    let P := T.filter fun i => f i < f (i+1)
    m < ((P.image f) ∩ (P.image fun i => f i + h)).card := by
  let P := T.filter fun i => f i < f (i+1)
  let Q := T.filter fun i => ¬ f i < f (i+1)
  obtain ⟨R,hr,hR,hS⟩ := cheap_rises (3*m) hi hp hd hu
  have hc : P.card + Q.card = 64*m := by
    refine (card_filter_add_card_filter_not _).trans ?_
    rw [← card_image_of_injective T hi, ht, Nat.card_Icc]
    omega
  have ht' : ∀ i ∈ P, 1 ≤ f i ∧ f i ≤ 64*m := by
    intro i hi
    apply mem_Icc.mp
    rw [← ht]
    exact mem_image_of_mem f (mem_filter.mp hi).1
  have hq : ∀ i ∈ Q, f (i+1) < f i := by
    intro i hq
    have := (mem_filter.mp hq).2
    have hne : f i ≠ f (i+1) := hi.ne (by omega)
    omega
  have hs : 2 * (∑ i ∈ P, (f i:ℤ) + ∑ i ∈ Q, (f i:ℤ)) =
      64*(m:ℤ)*(64*m+1) := by
    have hz := interval_sum (64*m)
    rw [← ht, sum_image hi.injOn] at hz
    push_cast at hz
    unfold P Q
    rw [sum_filter_add_sum_filter_not]
    exact hz
  obtain ⟨hb,hp'⟩ := rise_cost P (64*m) h hi ht'
  have hv := landing_cost Q R hi hp hd hq hR (by rw [hr]; exact hS)
  rw [hr] at hv
  push_cast at hv
  have han := numerical m h P.card Q.card
    ((P.image f) ∩ (P.image fun i => f i + h)).card _ _
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hs hp' hv
  change m < ((P.image f) ∩ (P.image fun i => f i + h)).card
  omega

end Counting

/-- The order-independent supply of pairs in the actual walk. Index 0
denotes the initial value and the initial difference. -/
theorem supply (m h : ℕ) (hm : 1 ≤ m) (hh : h ≤ m) :
    ∃ B : Finset ℕ, m < B.card ∧ ∀ y ∈ B,
      ∃ i j : ℕ, i < 512*m+8 ∧ j < 512*m+8 ∧
        1 ≤ (state s d i).1.getD 0 0 ∧
        (state s d i).1.getD 0 0 + h = y ∧
        (state s d j).1.getD 0 0 = y ∧ y ≤ 64*m ∧
        (state s d i).1.getD 0 0 < (state s d (i+1)).1.getD 0 0 ∧
        (state s d j).1.getD 0 0 < (state s d (j+1)).1.getD 0 0 := by
  let f := fun i => (state s d i).1.getD 0 0
  let T := (range (512*m+8)).filter fun i => 1 ≤ f i ∧ f i ≤ 64*m
  let P := T.filter fun i => f i < f (i+1)
  have ht : T.image f = Icc 1 (64*m) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr (mem_filter.mp hi).2
    · intro hx
      obtain ⟨hl,hu⟩ := mem_Icc.mp hx
      obtain ⟨k,hk,hb,he⟩ := hit s d x hl
      cases k with
      | zero => omega
      | succ i =>
        rw [index_val] at he
        change f i = x at he
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,he⟩
  have hd : Function.Injective fun i => (f (i+1):ℤ) - f i := by
    intro i j he
    apply Nat.succ.inj
    apply jump_inj s d
    exact he
  refine ⟨P.image f ∩ P.image (fun i => f i + h),overlaps m h hm hh
    (val_inj s d) (fun i => (spec s d i).1) hd (upper s d) T ht,?_⟩
  intro y hy
  obtain ⟨hj,hi⟩ := mem_inter.mp hy
  obtain ⟨i,hi,he⟩ := mem_image.mp hi
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hj
  obtain ⟨hi,hri⟩ := mem_filter.mp hi
  obtain ⟨hj,hrj⟩ := mem_filter.mp hj
  obtain ⟨hi,hl,_⟩ := mem_filter.mp hi
  obtain ⟨hj,_,hu⟩ := mem_filter.mp hj
  exact ⟨i,j,mem_range.mp hi,mem_range.mp hj,hl,he,hj',hj' ▸ hu,hri,hrj⟩

/-- Exceptional origins of jumps strictly between zero and h. -/
lemma few_short (N h : ℕ) (hh : 1 ≤ h) :
    ∃ E : Finset ℕ, E.card < h ∧ ∀ i < N,
      0 < (state s d (i+1)).2.getD 0 0 →
      (state s d (i+1)).2.getD 0 0 < (h:ℤ) →
      (state s d i).1.getD 0 0 + h ∈ E := by
  let g := fun i => (state s d (i+1)).2.getD 0 0
  let S := (range N).filter fun i => 0 < g i ∧ g i < (h:ℤ)
  have hg : Function.Injective g := fun _ _ he => Nat.succ.inj (jump_inj s d he)
  have hs : S.image g ⊆ Ioo (0:ℤ) h := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_Ioo.mpr (mem_filter.mp hi).2
  have hc := card_le_card hs
  rw [card_image_of_injective _ hg, Int.card_Ioo] at hc
  refine ⟨S.image (fun i => (state s d i).1.getD 0 0 + h),?_,?_⟩
  · exact lt_of_le_of_lt card_image_le (by omega)
  · intro i hi hp hu
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hi,hp,hu⟩)

/-- If +h is missing, more than m+1-h pairs at distance h
must be visited in decreasing order. Both of their origins are rises. -/
theorem reversed_pairs (m h : ℕ) (hh : 1 ≤ h) (hm : h ≤ m)
    (miss : ∀ i < 512*m+8, (state s d i).2.getD 0 0 ≠ (h:ℤ)) :
    ∃ C : Finset ℕ, m+1 < C.card + h ∧ ∀ y ∈ C,
      ∃ i j : ℕ, j < i ∧ i < 512*m+8 ∧
        1 ≤ (state s d i).1.getD 0 0 ∧
        (state s d i).1.getD 0 0 + h = y ∧
        (state s d j).1.getD 0 0 = y ∧ y ≤ 64*m ∧
        (state s d i).1.getD 0 0 < (state s d (i+1)).1.getD 0 0 ∧
        (state s d j).1.getD 0 0 < (state s d (j+1)).1.getD 0 0 := by
  obtain ⟨B,hb,hB⟩ := supply s d m h (hh.trans hm) hm
  obtain ⟨E,he,hE⟩ := few_short s d (512*m+8) h hh
  refine ⟨B \ E,?_,?_⟩
  · have : B.card ≤ (B \ E).card + E.card := card_le_card_sdiff_add_card
    omega
  intro y hy
  obtain ⟨hy,hne⟩ := mem_sdiff.mp hy
  obtain ⟨i,j,hi,hj,hp,hx,heq,hu,hri,hrj⟩ := hB y hy
  refine ⟨i,j,?_,hi,hp,hx,heq,hu,hri,hrj⟩
  by_contra! hji
  have hij : i < j := lt_of_le_of_ne hji (by rintro rfl; omega)
  have hΔ := delta s d i
  have hn := miss (i+1) (by omega)
  by_cases hlt : (state s d (i+1)).2.getD 0 0 < (h:ℤ)
  · apply hne
    rw [← hx]
    exact hE i hi (by omega) hlt
  obtain ⟨r,hr,her⟩ := crossed s d hij (by omega)
  exact miss r (by omega) (by omega)

/-- Absolute coverage with a deadline uniform in both initial entries.
No sign condition on the initial difference is required. -/
theorem either_sign (h : ℕ) (hh : 1 ≤ h) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 512*h+8 ∧
      (dSeq s d n = (h:ℤ) ∨ dSeq s d n = -(h:ℤ)) := by
  by_cases hm : ∃ i < 512*h+8, (state s d i).2.getD 0 0 = (h:ℤ)
  · obtain ⟨i,hi,he⟩ := hm
    exact ⟨i+1,by omega,by omega,Or.inl ((index_jump s d i).trans he)⟩
  obtain ⟨C,hc,hC⟩ := reversed_pairs s d h h hh le_rfl (fun i hi he => hm ⟨i,hi,he⟩)
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < C.card)
  obtain ⟨i,j,hji,hi,_,hx,heq,_,_,hrj⟩ := hC y hy
  obtain ⟨r,hr,her⟩ := crossed s d hji (by omega)
  exact ⟨r+1,by omega,by omega,Or.inr ((index_jump s d r).trans (by omega))⟩

/-- If y was visited before y-h, then the incoming displacement at y,
translated by -h, had already occurred. The initial entry is exceptional. -/
lemma earlier_displacement (h i j : ℕ) (hji : j < i)
    (hx : aSeq s d (i+1) + h = aSeq s d (j+1)) (hh : 1 ≤ h) :
    j = 0 ∨ dSeq s d (j+1) - (h:ℤ) ∈ (range j).image (fun r => dSeq s d (r+1)) := by
  cases j with
  | zero => exact Or.inl rfl
  | succ j =>
    right
    rw [index_val,index_val] at hx
    obtain ⟨r,hr,her⟩ := crossed s d (show j < i by omega) (by omega)
    refine mem_image.mpr ⟨r,mem_range.mpr (by omega),?_⟩
    rw [index_jump,index_jump,delta]
    omega

/-- B counts pairs of rise origins at distance h, ignoring their visit order.
J counts rises whose incoming displacement has an earlier predecessor at gap h,
including the seed if it is itself a rise origin. -/
theorem correlations (m h : ℕ) (hh : 1 ≤ h) (hm : h ≤ m)
    (miss : ∀ i < 512*m+8, (state s d i).2.getD 0 0 ≠ (h:ℤ)) :
    let a := fun i => aSeq s d (i+1)
    let u := fun i => dSeq s d (i+1)
    let T := (range (512*m+8)).filter fun i => 1 ≤ a i ∧ a i ≤ 64*m
    let P := T.filter fun i => a i < a (i+1)
    let B := P.image a ∩ P.image (fun i => a i + h)
    let J := P.filter fun i => i = 0 ∨ u i - (h:ℤ) ∈ (range i).image u
    m < B.card ∧ B.card < J.card + h := by
  let a := fun i => aSeq s d (i+1)
  let u := fun i => dSeq s d (i+1)
  let T := (range (512*m+8)).filter fun i => 1 ≤ a i ∧ a i ≤ 64*m
  let P := T.filter fun i => a i < a (i+1)
  let B := P.image a ∩ P.image (fun i => a i + h)
  let J := P.filter fun i => i = 0 ∨ u i - (h:ℤ) ∈ (range i).image u
  change m < B.card ∧ B.card < J.card + h
  have ha (i : ℕ) : a i = (state s d i).1.getD 0 0 := index_val s d i
  constructor
  · obtain ⟨A,hc,hA⟩ := supply s d m h (hh.trans hm) hm
    apply lt_of_lt_of_le hc
    apply card_le_card
    intro y hy
    obtain ⟨i,j,hi,hj,hp,hx,heq,hu,hri,hrj⟩ := hA y hy
    refine mem_inter.mpr ⟨mem_image.mpr ⟨j,?_,(ha j).trans heq⟩,
      mem_image.mpr ⟨i,?_,by rw [ha,hx]⟩⟩
    · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hj,?_⟩,?_⟩
      · rw [ha]; omega
      · rwa [ha,ha]
    · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hi,?_⟩,?_⟩
      · rw [ha]; omega
      · rwa [ha,ha]
  obtain ⟨E,he,hE⟩ := few_short s d (512*m+8) h hh
  have hs : B ⊆ J.image a ∪ E := by
    intro y hy
    obtain ⟨hy,hz⟩ := mem_inter.mp hy
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hy
    obtain ⟨i,hi,hi'⟩ := mem_image.mp hz
    have hij : a i + h = a j := hi'.trans hj'.symm
    by_cases hji : j < i
    · exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨hj,earlier_displacement s d h i j hji hij hh⟩,hj'⟩)
    have hne : i ≠ j := by rintro rfl; omega
    have hij' : i < j := by omega
    obtain ⟨hi,hri⟩ := mem_filter.mp hi
    have hbi := mem_range.mp (mem_filter.mp hi).1
    have hbj := mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1
    rw [ha,ha] at hij hri
    have hΔ := delta s d i
    have hn := miss (i+1) (by omega)
    by_cases hlt : (state s d (i+1)).2.getD 0 0 < (h:ℤ)
    · apply mem_union_right
      rw [← hi',ha]
      exact hE i hbi (by omega) hlt
    obtain ⟨r,hr,her⟩ := crossed s d hij' (by omega)
    exact False.elim (miss r (by omega) (by omega))
  have hb := (card_le_card hs).trans (card_union_le _ _)
  have hc : (J.image a).card ≤ J.card := card_image_le
  omega

/-- If -h never occurs, each drop landing above a still vacant value at
distance h must be followed by a drop of magnitude strictly greater than h. -/
theorem double_drops (N h : ℕ) (hh : 1 ≤ h)
    (miss : ∀ i, (state s d i).2.getD 0 0 ≠ -(h:ℤ)) :
    let a := fun i => aSeq s d (i+1)
    let u := fun i => dSeq s d (i+1)
    let Q := (range N).filter fun i => u (i+1) < 0
    let L := Q.filter fun i => h < a (i+1) ∧ a (i+1) - h ∉ (range (i+1)).image a
    let D := Q.filter fun i => u (i+2) < -(h:ℤ)
    L.card ≤ D.card := by
  let a := fun i => aSeq s d (i+1)
  let u := fun i => dSeq s d (i+1)
  let Q := (range N).filter fun i => u (i+1) < 0
  let L := Q.filter fun i => h < a (i+1) ∧ a (i+1) - h ∉ (range (i+1)).image a
  let D := Q.filter fun i => u (i+2) < -(h:ℤ)
  change L.card ≤ D.card
  apply card_le_card
  intro i hi
  obtain ⟨hi,hp,hx⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  let z := a (i+1) - h
  have ha : a (i+1) = (state s d (i+1)).1.getD 0 0 := index_val s d (i+1)
  have he : (z:ℤ) - (state s d (i+1)).1.getD 0 0 = -(h:ℤ) := by
    unfold z
    omega
  have hle : (state s d (i+2)).1.getD 0 0 ≤ z := by
    apply choose_le s d
    refine (admissible _ _ _ _).mpr ⟨by unfold z; omega,?_,?_⟩
    · intro r hr hr'
      rcases lt_or_eq_of_le hr with hr | hr
      · exact hx (mem_image.mpr ⟨r,mem_range.mpr hr,(index_val s d r).trans hr'⟩)
      · rw [hr] at hr'
        unfold z at hr'
        omega
    · rw [he]
      exact fun r _ => miss r
  have hn := miss (i+2)
  have hΔ := delta s d (i+1)
  change (state s d (i+2)).2.getD 0 0 = ((state s d (i+2)).1.getD 0 0 : ℤ) - (state s d (i+1)).1.getD 0 0 at hΔ
  unfold u
  rw [index_jump]
  omega

/-- When the first sign is negative, compare the two counts from
correlations at a single scale. No order between the paired values
is prescribed. -/
def H1 : Prop :=
  ∀ (s : ℕ) (d : ℤ), 0 ≤ d → ∀ h : ℕ, 1 ≤ h →
    (∃ n : ℕ, 1 ≤ n ∧ n ≤ 512*h+8 ∧ dSeq s d n = -(h:ℤ) ∧
      ∀ k, 1 ≤ k → k < n → dSeq s d k ≠ (h:ℤ)) →
    ∃ m : ℕ, h ≤ m ∧
    let a := fun i => aSeq s d (i+1)
    let u := fun i => dSeq s d (i+1)
    let T := (range (512*m+8)).filter fun i => 1 ≤ a i ∧ a i ≤ 64*m
    let P := T.filter fun i => a i < a (i+1)
    let B := P.image a ∩ P.image (fun i => a i + h)
    let J := P.filter fun i => i = 0 ∨ u i - (h:ℤ) ∈ (range i).image u
    m*J.card + h*B.card ≤ m*B.card

/-- When the first sign is positive, seek a prefix where drops leaving
a vacancy h lower outnumber consecutive drops with second size above h. -/
def H2 : Prop :=
  ∀ (s : ℕ) (d : ℤ), 0 ≤ d → ∀ h : ℕ, 1 ≤ h →
    (∃ n : ℕ, 1 ≤ n ∧ n ≤ 512*h+8 ∧ dSeq s d n = (h:ℤ) ∧
      ∀ k, 1 ≤ k → k < n → dSeq s d k ≠ -(h:ℤ)) →
    ∃ N : ℕ,
    let a := fun i => aSeq s d (i+1)
    let u := fun i => dSeq s d (i+1)
    let Q := (range N).filter fun i => u (i+1) < 0
    let L := Q.filter fun i => h < a (i+1) ∧ a (i+1) - h ∉ (range (i+1)).image a
    let D := Q.filter fun i => u (i+2) < -(h:ℤ)
    D.card < L.card

lemma ratio_impossible (m h b j : ℕ) (hh : 1 ≤ h) (hb : m < b) (hj : b < j+h)
    (hr : m*j+h*b ≤ m*b) : False := by
  have ha := Nat.mul_le_mul_left m hj.le
  have ht := Nat.mul_lt_mul_of_pos_left hb hh
  nlinarith only [ha,ht,hr]

theorem both_signs (h₁ : H1) (h₂ : H2) (hd : 0 ≤ d) (h : ℕ) (hh : 1 ≤ h) :
    (∃ n : ℕ, 1 ≤ n ∧ dSeq s d n = (h:ℤ)) ∧
    (∃ n : ℕ, 1 ≤ n ∧ dSeq s d n = -(h:ℤ)) := by
  obtain ⟨n,hn,hu,he⟩ := either_sign s d h hh
  constructor
  · by_contra hn'
    have hm : ∀ i, (state s d i).2.getD 0 0 ≠ (h:ℤ) :=
      fun i hi => hn' ⟨i+1,by omega,(index_jump s d i).trans hi⟩
    have hc : dSeq s d n = -(h:ℤ) := he.resolve_left (fun h => hn' ⟨n,hn,h⟩)
    obtain ⟨m,hl,hr⟩ := h₁ s d hd h hh ⟨n,hn,hu,hc,fun k hk _ he => hn' ⟨k,hk,he⟩⟩
    obtain ⟨hb,hj⟩ := correlations s d m h hh hl (fun i _ => hm i)
    exact ratio_impossible m h _ _ hh hb hj hr
  · by_contra hn'
    have hm : ∀ i, (state s d i).2.getD 0 0 ≠ -(h:ℤ) :=
      fun i hi => hn' ⟨i+1,by omega,(index_jump s d i).trans hi⟩
    have hc : dSeq s d n = (h:ℤ) := he.resolve_right (fun h => hn' ⟨n,hn,h⟩)
    obtain ⟨N,hr⟩ := h₂ s d hd h hh ⟨n,hn,hu,hc,fun k hk _ he => hn' ⟨k,hk,he⟩⟩
    exact (not_lt_of_ge (double_drops s d N h hh hm)) hr

lemma covers (h₁ : H1) (h₂ : H2) (hd : 0 ≤ d) (z : ℤ) (hz : z ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ dSeq s d n = z := by
  rcases lt_or_gt_of_ne hz with hz | hz
  · obtain ⟨n,hn,he⟩ := (both_signs s d h₁ h₂ hd (-z).toNat (by omega)).2
    exact ⟨n,hn,by omega⟩
  · obtain ⟨n,hn,he⟩ := (both_signs s d h₁ h₂ hd z.toNat (by omega)).1
    exact ⟨n,hn,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a257911_R1.H3 := by
  intro h₁ h₂ s d
  have h0 : dSeq s d 1 = d := (index_jump s d 0).trans rfl
  constructor
  · intro hd
    refine ⟨fun _ _ => Set.mem_univ _,?_⟩
    intro z _
    by_cases hz : z = 0
    · exact ⟨1,show 1 ≤ (1:ℕ) from le_rfl,by rw [h0,hd,hz]⟩
    · exact covers s d h₁ h₂ hd.ge z hz
  · intro hd
    refine ⟨?_,fun z hz => covers s d h₁ h₂ hd.le z hz⟩
    rintro (_|(_|i)) hi
    · exact False.elim (Nat.not_succ_le_zero _ hi)
    · change dSeq s d 1 ≠ 0
      rw [h0]
      exact ne_of_gt hd
    · change dSeq s d (i+2) ≠ 0
      rw [index_jump,delta]
      have := (spec s d i).2.1 i le_rfl
      omega

end OMA.R_oeis_a257911_R1_H3_R2
