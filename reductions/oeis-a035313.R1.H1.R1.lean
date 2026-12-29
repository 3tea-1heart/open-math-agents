import OMAReductions.R_oeis_a035313_R1

-- Reduction oeis-a035313.R1.H1.R1
-- Credit: @czm111111
-- Source: https://oeis.org/A035313 and https://oeis.org/A035312
-- First column: https://oeis.org/A035311
-- Uses the row and collision theorems of @connoranderson in #34423.
-- The translation lemma is also used in my PR #388266.

/-!
# A quadratic upper bound for the first column of the Zorach triangle

For a trial below the greedy choice, charge the trial number to a
conflicting old entry. Past a logarithmic cutoff in the trial column,
different trials must be charged to different entries. Before the
cutoff, only logarithmically many columns of each old row matter.

The final reduction deals only with bounded trial columns. It is
expressed using binomial sums of the first column, distinguishing
fixed old columns from collisions escaping to larger old columns.
-/

namespace OMA.R_oeis_a035313_R1_H1_R1
open OMA.S_oeis_a035313 Zorach Filter Topology Finset

private lemma translate (l : List ℕ) (m b k : ℕ) (hk : k ≤ l.length) :
    (nextRow l m).getD k 0 + b = (nextRow l b).getD k 0 + m := by
  induction l generalizing k m b with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    exact Nat.add_comm _ _
  | cons a l ih =>
    cases k with
    | zero => simp [nextRow, List.scanl_cons, Nat.add_comm]
    | succ k =>
      have h := ih (m+a) (b+a) k (by simpa using hk)
      simp only [nextRow, List.scanl_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at h ⊢
      omega

/-- A trial at a given position differs from the true entry only by the
change in the starting value. -/
private lemma actual (n m k : ℕ) (hk : k ≤ n+1) :
    (nextRow (state n).2 m).getD k 0 + (state (n+1)).2.headD 0 =
    (state (n+1)).2.getD k 0 + m := by
  have e := translate (state n).2 m ((state (n+1)).2.headD 0) k (by rwa [row_length])
  rw [← row_from_start n] at e
  exact e

private lemma between (n k : ℕ) (hk : k ≤ n) :
    2^k ≤ (state n).2.getD k 0 ∧ (state n).2.getD k 0 ≤ 2^k * (n+2)^3 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [binomial_entry, ← Nat.sum_range_choose, Finset.sum_mul]
  constructor
  · apply sum_le_sum
    intro i _
    exact (Nat.le_mul_of_pos_right _ (start_pos (t+i)))
  · apply sum_le_sum
    intro i hi
    apply Nat.mul_le_mul_left
    refine (start_bound _).trans ?_
    apply Nat.pow_le_pow_left
    rw [mem_range] at hi
    omega

/-- Distinct positions of the new row have exponentially large gaps. -/
private lemma spacing (n k i : ℕ) (h : k < i) (hi : i ≤ n+1) :
    (state (n+1)).2.getD k 0 + 2^k ≤ (state (n+1)).2.getD i 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [row_add (by omega : i ≤ n)]
    rcases (show k ≤ i by omega).eq_or_lt with rfl | lt
    · exact Nat.add_le_add_left (between n k (by omega)).1 _
    · exact le_trans (ih lt (by omega)) (Nat.le_add_right _ _)

/-- If two distinct admissible indices are far enough to the right,
they cannot both charge the same old value. -/
private lemma unique_charge (n L : ℕ) (hL : (n+3)^3 < 2^L)
    {m p k i : ℕ} (hm : m < (state (n+1)).2.headD 0)
    (hp : p < (state (n+1)).2.headD 0)
    (hk : L ≤ k) (hb : k ≤ n+1) (hi : L ≤ i) (hc : i ≤ n+1)
    (e : (nextRow (state n).2 m).getD k 0 = (nextRow (state n).2 p).getD i 0) :
    m = p := by
  have step := actual n m k hb
  rw [e] at step
  have step' := actual n p i hc
  have hstart : (state (n+1)).2.headD 0 < 2^L := (start_bound _).trans_lt hL
  rcases lt_trichotomy k i with lt | eq | gt
  · have gap := spacing n k i lt hc
    have pow : (2:ℕ)^L ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    omega
  · subst i
    omega
  · have gap := spacing n i k gt hb
    have pow : (2:ℕ)^L ≤ 2^i := Nat.pow_le_pow_right (by decide) hi
    omega

/-- Otherwise even the old column is bounded. -/
private lemma short_charge (n L : ℕ) (hL : (n+3)^3 < 2^L)
    {m k s j : ℕ} (hm : m < (state (n+1)).2.headD 0)
    (hk : k < L) (hb : k ≤ n+1) (hj : j ≤ s)
    (e : (nextRow (state n).2 m).getD k 0 = (state s).2.getD j 0) :
    j < 2*L := by
  have hit := actual n m k hb
  rw [e] at hit
  have bound : 2^j < (2:ℕ)^(2*L) := by
    have h₀ := (between s j hj).1
    have h₁ := (between (n+1) k hb).2
    have h₂ : (2:ℕ)^k * (n+3)^3 < 2^(2*L) := by
      rw [two_mul, pow_add]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hL (by positivity))
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk.le))
    exact h₀.trans_lt (lt_trans (by omega) (h₁.trans_lt h₂))
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp bound

/-- An upper bound for row starters with any logarithmic cutoff L. -/
theorem starters (n L : ℕ) (hL : (n+3)^3 < 2^L) :
    (state (n+1)).2.headD 0 ≤ 1 + (state n).1.length + 2*L^2*(n+1) := by
  let b := (state (n+1)).2.headD 0
  let A := Ico 1 b
  -- A small position can be charged to a triple (trial column, old
  -- column, old row). The triple uniquely recovers the trial number.
  let triples := range L ×ˢ range (2*L) ×ˢ range (n+1)
  let S := triples.image fun z =>
    (state z.2.2).2.getD z.2.1 0 + b - (state (n+1)).2.getD z.1 0
  have small : S.card ≤ 2*L^2*(n+1) := by
    refine card_image_le.trans ?_
    simp only [triples, card_product, card_range]
    exact le_of_eq (by ring)
  let D := A \ S
  have late (m) (hm : m ∈ D) : ∃ k, L ≤ k ∧ k ≤ n+1 ∧
      (nextRow (state n).2 m).getD k 0 ∈ (state n).1 := by
    obtain ⟨hA,hS⟩ := mem_sdiff.mp hm
    obtain ⟨pos,early⟩ := mem_Ico.mp hA
    obtain ⟨x,hx,used⟩ := exists_conflict n m pos early
    obtain ⟨k,hk,ex⟩ := List.mem_iff_getElem.mp hx
    have hk' : k ≤ n+1 := by simpa [nextRow,row_length] using hk
    have dx : (nextRow (state n).2 m).getD k 0 = x := by
      rw [List.getD_eq_getElem _ _ hk,ex]
    refine ⟨k,?_,hk',by rwa [dx]⟩
    by_contra! short
    obtain ⟨s,hs,hold⟩ := used_to_row_le used
    obtain ⟨j,hj,ey⟩ := List.mem_iff_getElem.mp hold
    have js : j ≤ s := by rw [row_length] at hj; omega
    have eq : (nextRow (state n).2 m).getD k 0 = (state s).2.getD j 0 := by
      rw [dx,List.getD_eq_getElem _ _ hj,ey]
    have short' := short_charge n L hL early short hk' js eq
    apply hS
    refine mem_image.mpr ⟨(k,j,s), mem_product.mpr ⟨mem_range.mpr short,
      mem_product.mpr ⟨mem_range.mpr short',mem_range.mpr (Nat.lt_succ_of_le hs)⟩⟩,?_⟩
    change (state s).2.getD j 0 + b - (state (n+1)).2.getD k 0 = m
    rw [← eq,show b = (state (n+1)).2.headD 0 from rfl,actual n m k hk', Nat.add_sub_cancel_left]
  choose! k hk hb hit using late
  let charge := fun m => (nextRow (state n).2 m).getD (k m) 0
  have inj : Set.InjOn charge D := by
    intro m hm p hp he
    exact unique_charge n L hL (mem_Ico.mp (mem_sdiff.mp hm).1).2
      (mem_Ico.mp (mem_sdiff.mp hp).1).2 (hk m hm) (hb m hm) (hk p hp) (hb p hp) he
  have sub : D.image charge ⊆ (state n).1.toFinset := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    exact List.mem_toFinset.mpr (hit m hm)
  have large := (card_le_card sub).trans (List.toFinset_card_le _)
  rw [card_image_of_injOn inj] at large
  have cover : A ⊆ D ∪ S := by
    intro m hm
    by_cases h : m ∈ S
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hm,h⟩)
  have count := (card_le_card cover).trans (card_union_le D S)
  rw [show A = Ico 1 b from rfl,Nat.card_Ico] at count
  change b ≤ _
  omega

private lemma small_log (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 4 * (((Nat.log 2 (n+3) : ℝ)+1)*3)^2 ≤ ε * ((n:ℝ)+3) := by
  have ht : Tendsto (fun n : ℕ => Nat.log 2 (n+3)) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop ((2:ℕ)^a)] with n hn
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  have ratio := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)).comp
    ((tendsto_add_atTop_nat 1).comp ht)
  filter_upwards [ratio.eventually_lt_const (by positivity : (0:ℝ) < ε/72)] with n h
  let s := Nat.log 2 (n+3)
  change (↑(s+1:ℕ):ℝ)^2 / 2^(s+1) < ε/72 at h
  rw [Nat.cast_succ, pow_succ (2:ℝ) s, div_lt_div_iff₀ (by positivity) (by norm_num)] at h
  have low : (2:ℝ)^s ≤ (n:ℝ)+3 := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n+3 ≠ 0 by omega)
  change 4 * (((s:ℝ)+1)*3)^2 ≤ ε * ((n:ℝ)+3)
  exact le_trans (b := ε * 2^s) (by linarith) (mul_le_mul_of_nonneg_left low he.le)

/-- In particular the first column is bounded above by
(1/2 + o(1)) (n+2)². -/
theorem quadratic (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 * ((state n).2.headD 0 : ℝ) ≤
      (1+ε) * ((n:ℝ)+2)^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (small_log ε he)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let L := (Nat.log 2 (n+3) + 1) * 3
  have enough : (n+3)^3 < 2^L := by
    unfold L
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) (n+3)) (by decide)
  have h := starters n L enough
  have base : 2 * (state (n+1)).2.headD 0 ≤
      (n+3)^2 + 4*L^2*(n+1) := by
    nlinarith only [h,used_length_twice n,Nat.zero_le n]
  have up : 2 * ((state (n+1)).2.headD 0 : ℝ) ≤
      ((n:ℝ)+3)^2 + 4*(L:ℝ)^2*((n:ℝ)+1) := by exact_mod_cast base
  have small : 4*(L:ℝ)^2 ≤ ε*((n:ℝ)+3) := by
    unfold L
    push_cast
    exact hN n (by omega)
  rw [Nat.cast_succ]
  calc
    _ ≤ ((n:ℝ)+3)^2 + 4*(L:ℝ)^2*((n:ℝ)+1) := up
    _ ≤ ((n:ℝ)+3)^2 + ε*((n:ℝ)+3)*((n:ℝ)+3) := by
      gcongr
      norm_num
    _ = _ := by ring

/-- Uniformly over the entire history, not just the current start. -/
private lemma envelope :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ n+1, (state i).2.headD 0 ≤ (n+3)^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (quadratic 1 (by norm_num))
  filter_upwards [eventually_ge_atTop ((N+2)^3)] with n hn
  intro i hi
  by_cases big : N ≤ i
  · have h := hN i big
    have low : ((state i).2.headD 0 : ℝ) ≤ ((i:ℝ)+2)^2 := by linarith
    have h' : (state i).2.headD 0 ≤ (i+2)^2 := by exact_mod_cast low
    exact h'.trans (Nat.pow_le_pow_left (by omega) _)
  · refine (start_bound i).trans ((Nat.pow_le_pow_left (by omega : i+2 ≤ N+2) 3).trans
      (hn.trans ?_))
    nlinarith

/-- Extend the diagonal atom estimate of @connoranderson to all lags.
Source: https://github.com/lefttosolve2/open-math-agents/pull/34423 -/
theorem uniform_atom (b n d : ℕ) (hn : 32*b^2 ≤ n) :
    b*2^n ≤ (state (n+d)).2.getD n 0 := by
  have inj : Function.Injective (fun k : ℕ => (state (d+k)).2.headD 0) :=
    fun _ _ h => Nat.add_left_cancel (start_injective h)
  let s := (range (n+1)).filter fun k => ((state (d+k)).2.headD 0) < 2*b
  let t := (range (n+1)).filter fun k => ¬ ((state (d+k)).2.headD 0) < 2*b
  have small_card : s.card ≤ 2*b := by
    have subset : s.image (fun n : ℕ => (state (d+n)).2.headD 0) ⊆ range (2*b) := by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (mem_filter.mp hk).2
    simpa only [card_image_of_injective s inj, card_range] using card_le_card subset
  have atom (k : ℕ) : 4*b*n.choose k ≤ 2^n := by
    have num : (4*b)^2 ≤ n/2+1 := by
      calc
        (4*b)^2 = 16*b^2 := by ring
        _ ≤ n/2+1 := by omega
    have h := (Nat.mul_le_mul_right ((n.choose k)^2) num).trans (binomial_atom_bound n k)
    rw [←mul_pow] at h
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h
  have atom' := atom (n/2)
  have mass : ∑ k ∈ s, n.choose k ≤ s.card*(n.choose (n/2)) := by
    simpa using s.sum_le_card_nsmul (fun k => n.choose k) (n.choose (n/2))
      (fun k _ => Nat.choose_le_middle k n)
  have mass' := mass.trans (Nat.mul_le_mul_right _ small_card)
  have splitmass : (∑ k ∈ s, n.choose k)+(∑ k ∈ t,n.choose k)=2^n := by
    rw [←Nat.sum_range_choose]
    exact sum_filter_add_sum_filter_not _ _ _
  rw [show 4*b*n.choose (n/2)= 2*(2*b*n.choose (n/2)) by ring] at atom'
  have large : 2^n ≤ 2*(∑ k ∈ t,n.choose k) := by omega
  calc
    b*2^n ≤ b*(2*(∑ k ∈ t,n.choose k)) := Nat.mul_le_mul_left _ large
    _ = ∑ k ∈ t, n.choose k*(2*b) := by rw [←sum_mul]; ring
    _ ≤ ∑ k ∈ t, n.choose k*((state (d+k)).2.headD 0) := by
      apply sum_le_sum; intro k hk
      exact Nat.mul_le_mul_left _ (Nat.le_of_not_gt (mem_filter.mp hk).2)
    _ ≤ ∑ k ∈ range (n+1), n.choose k*((state (d+k)).2.headD 0) := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := (binomial_entry d n).symm

/-- An old witness for a late positive trial satisfies a common
quantitative constraint. In particular 2^j < 2^k (n+3)^2, and the
additional square-root factor is available even off the diagonal. -/
theorem cutoff (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k j d : ℕ, k ≤ n →
      (nextRow (state n).2 m).getD k 0 = (state (j+d)).2.getD j 0 →
      2^j < 2^k * (n+3)^2 ∧
        ∀ a : ℕ, 32*a^2 ≤ j → a*2^j < 2^k * (n+3)^2 := by
  filter_upwards [envelope, big_starts m] with n env big
  intro k j d hk hit
  have bound : (state (n+1)).2.getD k 0 ≤ 2^k * (n+3)^2 := by
    let u := n+1-k
    have ku : k+u = n+1 := by dsimp [u]; omega
    rw [← ku,binomial_entry, ← Nat.sum_range_choose, sum_mul]
    apply sum_le_sum
    intro v hv
    rw [mem_range] at hv
    exact Nat.mul_le_mul_left _ (env (u+v) (by omega))
  have inc := actual n m k (by omega)
  rw [hit] at inc
  have strict : (state (j+d)).2.getD j 0 < 2^k * (n+3)^2 := by omega
  exact ⟨lt_of_le_of_lt (between (j+d) j (by omega)).1 strict,
    fun a ha => (uniform_atom a j d ha).trans_lt strict⟩

-- As in #34423, the list of used values is built by appending each row.
private lemma row_mem {x n : ℕ} (h : x ∈ (state n).2) : x ∈ (state n).1 := by
  cases n with
  | zero => exact h
  | succ n => exact List.mem_append.mpr (Or.inr h)

private lemma later {x n k : ℕ} (h : n ≤ k) (hx : x ∈ (state n).1) :
    x ∈ (state k).1 := by
  induction k,h using Nat.le_induction with
  | base => exact hx
  | succ _ _ ih => exact List.mem_append.mpr (Or.inl ih)

private lemma entry_mem (j d : ℕ) :
    (state (j+d)).2.getD j 0 ∈ (state (j+d)).1 := by
  apply row_mem
  have hj : j < (state (j+d)).2.length := by rw [row_length]; omega
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem _

/-- A fixed old block can never be hit late in a positive trial
column: the first increment alone eventually exceeds that block. -/
private lemma finite_old (m x : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → k ≤ n →
      (nextRow (state n).2 m).getD k 0 ≠ x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (big_starts x)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  intro k hk hb eq
  have big : x < (state n).2.headD 0 := by
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact hN p (by omega)
  have first (l : List ℕ) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl
  have one : (state (n+1)).2.getD 1 0 =
      (state (n+1)).2.headD 0 + (state n).2.headD 0 := by
    rw [row_add (Nat.zero_le n), first, first]
  have mono : (state (n+1)).2.getD 1 0 ≤ (state (n+1)).2.getD k 0 := by
    rcases (show 1 ≤ k from hk).eq_or_lt with e | lt
    · rw [e]
    · have := spacing n 1 k lt (by omega)
      omega
  have h := actual n m k (by omega)
  omega

/-- For fixed block lengths, bound the starting index of any old
block agreeing with a trial at a number missing from all block sums. -/
def H1 : Prop :=
  let b := fun n : ℕ => (state n).2.headD 0
  let T := fun k u : ℕ => ∑ i ∈ range (k+1), k.choose i * b (u+i)
  ∀ m : ℕ, 0 < m → (∀ j d, T j d ≠ m) →
    ∀ k : ℕ, 0 < k → ∀ j : ℕ, ∃ D : ℕ, ∀ u d : ℕ,
      d < u → j+d < k+u → T k u + m = T j d + b (k+u) → d ≤ D

/-- Rule out escape of the old block lengths in the quantitative
window. This allows any number of matches at fixed lengths. -/
def H2 : Prop :=
  let b := fun n : ℕ => (state n).2.headD 0
  let T := fun k u : ℕ => ∑ i ∈ range (k+1), k.choose i * b (u+i)
  ∀ m : ℕ, 0 < m → (∀ j d, T j d ≠ m) →
    ∀ k : ℕ, 0 < k → ∃ J : ℕ, ∀ u j d : ℕ,
      d < u → j+d < k+u → 2^j < 2^k * (k+u+2)^2 →
      (∀ a : ℕ, 32*a^2 ≤ j → a*2^j < 2^k * (k+u+2)^2) →
      T k u + m = T j d + b (k+u) → j ≤ J

theorem main : H1 → H2 → OMA.R_oeis_a035313_R1.H1 := by
  intro fixed escape m hm B
  by_cases present : ∃ n, m ∈ (state n).1
  · obtain ⟨N,hN⟩ := present
    exact ⟨N,fun _ hn => Or.inl (later hn hN)⟩
  let b := fun n : ℕ => (state n).2.headD 0
  let T := fun k u : ℕ => ∑ i ∈ range (k+1), k.choose i * b (u+i)
  have block (k u : ℕ) : (state (k+u)).2.getD k 0 = T k u := binomial_entry u k
  have miss (j d : ℕ) : T j d ≠ m := by
    intro eq
    have h := entry_mem j d
    rw [block,eq] at h
    exact present ⟨_,h⟩
  have clean (k : ℕ) (hk : 0 < k) :
      ∀ᶠ n : ℕ in atTop, k ≤ n → (nextRow (state n).2 m).getD k 0 ∉ (state n).1 := by
    obtain ⟨J,hJ⟩ := escape m hm miss k hk
    choose D hD using fixed m hm miss k hk
    have safe : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Set.Iic J, ∀ d ∈ Set.Iic (D j),
        ∀ r : ℕ, 0 < r → r ≤ n →
          (nextRow (state n).2 m).getD r 0 ≠ (state (j+d)).2.getD j 0 := by
      refine (eventually_all_finite (Set.finite_Iic J)).mpr fun j _ => ?_
      exact (eventually_all_finite (Set.finite_Iic (D j))).mpr fun d _ => finite_old m _
    filter_upwards [cutoff m, safe] with n cut small
    intro hb h
    obtain ⟨s,hs,old⟩ := used_to_row_le h
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp old
    have js : j ≤ s := by rw [row_length] at hj; omega
    have hit : (nextRow (state n).2 m).getD k 0 = (state s).2.getD j 0 := by
      rw [List.getD_eq_getElem _ _ hj]
      exact e.symm
    have cone := collision_cone hm hs js hk (by omega) hit
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le js
    let u := n+1-k
    have ku : k+u = n+1 := by dsimp [u]; omega
    have du : d < u := by omega
    have nd : j+d < k+u := by omega
    have eq : T k u + m = T j d + b (k+u) := by
      rw [← block, ← block, ku, ← hit]
      exact (actual n m k (by omega)).symm
    obtain ⟨h₀,h₁⟩ := cut k j d hb hit
    have bj := hJ u j d du nd (by rw [ku]; exact h₀) (by rw [ku]; exact h₁) eq
    have bd := hD j u d du nd eq
    exact small j bj d bd k hk hb hit
  have all : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Set.Ioc 0 B, k ≤ n →
      (nextRow (state n).2 m).getD k 0 ∉ (state n).1 :=
    (eventually_all_finite (Set.finite_Ioc 0 B)).mpr fun k hk => clean k hk.1
  obtain ⟨N,hN⟩ := eventually_atTop.mp all
  exact ⟨N,fun n hn => Or.inr fun k hk hb => hN n hn k ⟨hk,hb⟩⟩

end OMA.R_oeis_a035313_R1_H1_R1
