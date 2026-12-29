import OMAReductions.R_oeis_a357961_R1

-- Reduction oeis-a357961.R1.H2.R2 of step oeis-a357961.R1.H2
-- Credit: @flash631

/-!
The cuts below are close to powers whose exponents themselves grow as
towers. Each descent adds at most one binary one to the centre and
changes the allowed displacement from 2^p to 6p. At depth d a last
exit must use one of only 6(d+8) positions. The set defining the least
cut in H2 is nonempty by tower_cut.

H2 would force an orbit without repetitions to meet arbitrarily high
powers of two. After its first such meeting this contradicts H1.
Conversely, if all positive orbits are finite cycles, H1 holds and each
crossing in H2 returns to its source, so the finite tests have a common
time bound. Neither statement assumes a uniform bound on cycle lengths.
-/

namespace OMA.R_oeis_a357961_R1_H2_R2

open OMA.S_oeis_a357961 Function

/-- Each orbit starting at a power of two sees only bounded powers of two.
There is no bound on the intervening values, nor a prescribed return. -/
def H1 : Prop :=
  ∀ e : ℕ, ∃ L : ℕ, ∀ t m : ℕ, a^[t] (2^e) = 2^m → 2^m ≤ L

/-- At arbitrarily large tower levels, test the first sparse cut.
A crossing must come back below the cut or encounter a power of two.
The same finite time allowance works for the at most 6q tests at this level. -/
def H2 : Prop :=
  ∀ D : ℕ, ∃ d : ℕ, D ≤ d ∧
    let q := d+8
    let p := (fun x : ℕ => 2^(x-3))^[d] q
    let P := 2^(2^p)
    let N := sInf {n : ℕ | P < n ∧ n < P+2^(8*p) ∧ weight n ≤ d+3 ∧
      ∀ i : ℕ, 0 < i → i ≤ n → n < a i →
        n < i+6*q ∧ a i ≤ n+6*q ∧ weight (a i) ≤ d+3+Nat.log 2 (6*q+1)}
    ∃ T : ℕ, ∀ i : ℕ, 0 < i → i ≤ N → N < i+6*q →
      N < a i → a i ≤ N+6*q → weight (a i) ≤ d+3+Nat.log 2 (6*q+1) →
      ∃ t : ℕ, t ≤ T ∧ (a^[t] (a i) ≤ N ∨ ∃ m : ℕ, a^[t] (a i) = 2^m)

-- Credit: @treybeathard-jpg
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/oeis-a357961.R2.H1.lean#L8-L124 (via LTS Wiki)
theorem weight_step {m : ℕ} (hm : 0 < m) : weight m = m % 2 + weight (m / 2) := by
  simp only [weight, Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 2) hm, List.sum_cons]

theorem pow_weight_le (m : ℕ) : 2 ^ weight m ≤ m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm, weight]
    have h := ih (m / 2) (Nat.div_lt_self (by omega) (by decide))
    rw [weight_step (by omega)]
    have hmod := Nat.mod_lt m (by decide : 0 < 2)
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with he | ho
    · simp only [he, zero_add]
      omega
    · simp only [ho, pow_add, pow_one]
      omega

theorem weight_pos {m : ℕ} (hm : 0 < m) : 0 < weight m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [weight_step hm]
    by_cases he : m % 2 = 0
    · have h := ih (m / 2) (Nat.div_lt_self hm (by decide)) (by omega)
      omega
    · omega

theorem unused_infinite (l : List ℕ) : (Set.ofPred (fun m : ℕ => 0 < m ∧ m ∉ l)).Infinite := by
  classical
  have h : (({0} : Set ℕ) ∪ (↑l.toFinset : Set ℕ)).Finite := (Set.finite_singleton 0).union l.toFinset.finite_toSet
  apply h.infinite_compl.mono
  intro m hm
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe,
    List.mem_toFinset, not_or] at hm
  exact ⟨Nat.pos_of_ne_zero hm.1, hm.2⟩

theorem next_mem_unused (l : List ℕ) : 0 < next l ∧ next l ∉ l :=
  Nat.nth_mem_of_infinite (unused_infinite l) _

theorem repeat_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc]

theorem a_pos (n : ℕ) : 0 < a n := by
  unfold a
  cases n - 1 with
  | zero => decide
  | succ k => exact (next_mem_unused _).1

theorem next_le (l : List ℕ) (hw : 0 < weight (l.headD 0)) : next l ≤ l.length + weight (l.headD 0) := by
  classical
  let p : ℕ → Prop := fun m => 0 < m ∧ m ∉ l
  let B := l.length + weight (l.headD 0) + 1
  have hbad : ((Finset.range B).filter (fun x => ¬ p x)) ⊆ (0 :: l).toFinset := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    by_cases h0 : x = 0
    · simp [h0]
    · have : x ∈ l := by simpa [p, Nat.pos_of_ne_zero h0] using h
      simp [this]
  have hb := (Finset.card_le_card hbad).trans (0 :: l).toFinset_card_le
  have hc := (Finset.range B).card_filter_add_card_filter_not p
  rw [Finset.card_range] at hc
  simp only [List.length_cons] at hb
  have hn : weight (l.headD 0) - 1 < Nat.count p B := by
    rw [Nat.count_eq_card_filter_range]
    change weight (l.headD 0) - 1 < ((Finset.range B).filter p).card
    dsimp [B] at *
    omega
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hn)

theorem a_succ_le {n : ℕ} (hn : 0 < n) : a (n + 1) ≤ n + weight (a n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hw := weight_pos (a_pos (k + 1))
  change 0 < weight ((terms k).headD 0) at hw
  simpa [a, terms, repeat_length] using next_le (terms k) hw

theorem displacement {n : ℕ} (hn : 0 < n) : a n ≤ n + Nat.log 2 n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hlog := Nat.log_lt_self 2 (by omega : n ≠ 0)
    have hwt := Nat.le_log_of_pow_le Nat.one_lt_two (pow_weight_le (a n))
    have hmono : Nat.log 2 (a n + 1) ≤ Nat.log 2 (n * 2) := Nat.log_mono_right (by omega)
    rw [Nat.log_mul_base Nat.one_lt_two (by omega)] at hmono
    have hs := a_succ_le (by omega : 0 < n)
    have hmono' : Nat.log 2 n ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (Nat.le_succ n)
    omega

theorem earlier_mem {i j : ℕ} (h : i ≤ j) : a (i + 1) ∈ terms j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    decide
  | succ j ih =>
    by_cases he : i = j + 1
    · subst i; simp [a, terms]
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem injective_positive : Set.InjOn a (Set.Ioi 0) := by
  have hlt : ∀ i j : ℕ, i < j → a (i + 1) ≠ a (j + 1) := by
    intro i j hij
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hbefore := earlier_mem (by omega : i ≤ k)
    have hfresh := (next_mem_unused (terms k)).2
    intro heq
    rw [heq] at hbefore
    exact hfresh hbefore
  intro x hx y hy heq
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Set.mem_Ioi.mp hx).ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Set.mem_Ioi.mp hy).ne'
  rcases lt_trichotomy i j with hl | he | hg
  · exact (hlt _ _ hl heq).elim
  · rw [he]
  · exact (hlt _ _ hg heq.symm).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a357961.R2.lean#L54-L67 (via LTS Wiki)
theorem positive_map : Set.MapsTo a (Set.Ioi 0) (Set.Ioi 0) := fun x _ => a_pos x

theorem no_repeat {n : ℕ} (hn : 0 < n) (hc : ¬ ∃ k : ℕ, 0 < k ∧ a^[k] n = n) : Injective (fun i : ℕ => a^[i] n) := by
  have hne : ∀ i j : ℕ, i < j → a^[i] n ≠ a^[j] n := by
    intro i j hlt he
    have hji : j = i + (j-i) := by omega
    rw [hji,Function.iterate_add_apply] at he
    have hsmall := injective_positive.iterate positive_map i hn ((positive_map.iterate (j-i)) hn) he
    exact hc ⟨j-i,by omega,hsmall.symm⟩
  intro i j he
  rcases lt_trichotomy i j with hij | h | hji
  · exact (hne _ _ hij he).elim
  · exact h
  · exact (hne _ _ hji he.symm).elim

lemma weight_all (n : ℕ) : weight n = n % 2 + weight (n / 2) := by
  by_cases h : n = 0
  · subst n; decide
  · exact weight_step (Nat.pos_of_ne_zero h)

lemma weight_succ (x : ℕ) : weight (x + 1) ≤ weight x + 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hz : x = 0
    · subst x; decide
    rw [weight_all (x+1), weight_all x]
    by_cases hc : (x+1)/2 = x/2
    · rw [hc]
      omega
    · rw [show (x+1)/2 = x/2+1 by omega]
      have hl := ih (x/2) (Nat.div_lt_self (by omega) (by decide))
      omega

lemma weight_add (x y : ℕ) : weight (x+y) ≤ weight x + weight y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hz : x = 0
    · simp [hz]
    have hf := ih (x/2) (Nat.div_lt_self (by omega) (by decide)) (y/2)
    rw [weight_all (x+y), weight_all x, weight_all y]
    by_cases hq : (x+y)/2 = x/2+y/2
    · rw [hq]
      omega
    · rw [show (x+y)/2 = x/2+y/2+1 by omega]
      have h := weight_succ (x/2+y/2)
      omega

lemma weight_pow (n : ℕ) : weight (2^n) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ', weight_all (2 * 2^n)]
    simp [ih]

lemma weight_lt_pow {x p : ℕ} (h : x < 2^p) : weight x ≤ p := by
  have hle : 2 ^ weight x ≤ 2 ^ p := (pow_weight_le x).trans h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle

open Finset

/-- Rank among the unused labels forces an entry in the specified prefix. -/
lemma rank_forces_hit (n r : ℕ) (hn : 0 < n)
    (hr : weight (a n) ≤ ((Icc 1 r).filter (fun j => j ∉ terms (n-1))).card) :
    a (n+1) ≤ r := by
  classical
  let p := fun j : ℕ => 0 < j ∧ j ∉ terms (n-1)
  have hs : (Icc 1 r).filter (fun j => j ∉ terms (n-1)) ⊆
      (range (r+1)).filter p := by
    intro j hj
    obtain ⟨hi, hmem⟩ := mem_filter.mp hj
    obtain ⟨hj1,hjr⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hj1,hmem⟩
  have hc : weight (a n) ≤ Nat.count p (r+1) := by
    rw [Nat.count_eq_card_filter_range]
    exact hr.trans (card_le_card hs)
  have hpos := weight_pos (a_pos n)
  have hlt : Nat.nth p (weight (a n)-1) < r+1 :=
    Nat.nth_lt_of_lt_count (by omega)
  have ha : a (n+1) = Nat.nth p (weight (a n)-1) := by
    dsimp [p]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rfl
  omega

lemma later_unused {i t : ℕ} (ht : 0 < t) (hi : t < i) :
    a i ∉ terms (t-1) := by
  have mono (k j : ℕ) (h : k ≤ j) : terms k ⊆ terms j := by
    induction j, h using Nat.le_induction with
    | base => exact fun _ h => h
    | succ j _ ih =>
      intro x hx
      exact List.mem_cons_of_mem _ (ih hx)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  intro hx
  exact (next_mem_unused (terms s)).2 (mono (t-1) s (by omega) hx)

/-- The initial displacement bound limits the later outputs below B. -/
lemma first_holes {B w : ℕ} (hB : 0 < B)
    (h : ∀ i : ℕ, 0 < i → i ≤ B → a i ≤ B+w) :
    ((Icc 1 B).filter (fun j => j ∉ terms (B-1))).card ≤ w := by
  classical
  let S := (Icc 1 B).image a
  have hS : S ⊆ Icc 1 (B+w) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hip,hiB⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨a_pos i,h i hip hiB⟩
  have hcard : S.card = B := by
    have inj : Set.InjOn a ↑(Icc 1 B) :=
      injective_positive.mono (fun _ hi => (mem_Icc.mp hi).1)
    simp [S,card_image_of_injOn inj,Nat.card_Icc]
  have hs : (Icc 1 B).filter (fun j => j ∉ terms (B-1)) ⊆ Icc 1 (B+w) \ S := by
    intro j hj
    obtain ⟨hj,hn⟩ := mem_filter.mp hj
    obtain ⟨hjp,hjb⟩ := mem_Icc.mp hj
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hjp,by omega⟩,?_⟩
    intro hjS
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hjS
    obtain ⟨hip,hiB⟩ := mem_Icc.mp hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact hn (earlier_mem (by omega))
  have hc := card_le_card hs
  rw [card_sdiff_of_subset hS,hcard,Nat.card_Icc] at hc
  omega

lemma selected_holes (J : Finset ℕ) {t B : ℕ} (ht : 0 < t)
    (g : ℕ → ℕ) (hi : Set.InjOn g ↑J)
    (hg : ∀ j ∈ J, t < g j ∧ a (g j) ≤ B) :
    J.card ≤ ((Icc 1 B).filter fun x => x ∉ terms (t-1)).card := by
  refine card_le_card_of_injOn (fun j => a (g j)) ?_ ?_
  · intro j hj
    obtain ⟨h1,h2⟩ := hg j hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a_pos _,h2⟩,later_unused ht h1⟩
  · intro i hi' j hj' h
    exact hi hi' hj' (injective_positive (lt_trans ht (hg i hi').1)
      (lt_trans ht (hg j hj').1) h)

/-- Two consecutive fresh outputs appear within twice the initial allowance. -/
lemma find_pair {B w : ℕ} (hB : 0 < B)
    (h : ∀ i : ℕ, 0 < i → i ≤ B → a i ≤ B+w) :
    ∃ t, B < t ∧ t ≤ B + 2*w+1 ∧ B < a t ∧ B < a (t+1) := by
  classical
  by_contra! hn
  let g (j : ℕ) := if a (B+2*j+1) ≤ B then B+2*j+1 else B+2*j+2
  have gi : Set.InjOn g ↑(range (w+1)) := by
    intro i _ j _ he
    dsimp [g] at he
    split at he <;> split at he <;> omega
  have hg (j : ℕ) (hj : j ∈ range (w+1)) : B < g j ∧ a (g j) ≤ B := by
    have hjw := mem_range.mp hj
    dsimp [g]
    split
    · exact ⟨by omega,by assumption⟩
    · exact ⟨by omega,hn (B+2*j+1) (by omega) (by omega) (by omega)⟩
  have hc := (selected_holes _ hB g gi hg).trans (first_holes hB h)
  rw [card_range] at hc
  omega

lemma scaled_le {j k : ℕ} (h : j+1 ≤ k) : 2 * 2^j ≤ 2^k := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) h

lemma base_space (p : ℕ) : 2^p ≤ 2^(2*p) :=
  Nat.pow_le_pow_right (by decide) (by omega)

lemma wide {p r : ℕ} (h : 2*p+2 ≤ r) : 4 * 2^(2*p) ≤ 2^r := by
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [pow_add] at hl
  omega

/-- Disjoint intervals with centres given by single high bits. -/
lemma clear_window {B p t : ℕ} (hp : 8 ≤ p)
    (ht : 0 < t) (htb : t ≤ B+2*2^p+1)
    (hf : ((Icc 1 B).filter (fun j => j ∉ terms (t-1))).card < 2*p+2) :
    ∃ r, 2*p+2 ≤ r ∧ r ≤ 4*p+3 ∧
      ∀ i : ℕ, B+2^r ≤ i+2^p → i ≤ B+2^r+2^(2*p) → B < a i := by
  classical
  by_contra! hn
  let J := Ico (2*p+2) (4*p+4)
  have witness (r : ℕ) : ∃ i : ℕ, r ∈ J →
      B+2^r ≤ i+2^p ∧ i ≤ B+2^r+2^(2*p) ∧ a i ≤ B := by
    by_cases hr : r ∈ J
    · obtain ⟨h1,h2⟩ := mem_Ico.mp hr
      obtain ⟨j,hj⟩ := hn r h1 (by omega)
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun h => (hr h).elim⟩
  let g (r : ℕ) := Classical.choose (witness r)
  have hg (r : ℕ) (hr : r ∈ J) : B+2^r ≤ g r+2^p ∧
      g r ≤ B+2^r+2^(2*p) ∧ a (g r) ≤ B := Classical.choose_spec (witness r) hr
  have hspace := base_space p
  have increasing : StrictMonoOn g ↑J := by
    intro r hr s hs hrs
    have hw := wide (mem_Ico.mp hr).1
    have hu := (hg r hr).2.1
    have hl := (hg s hs).1
    have he := scaled_le (show r+1 ≤ s from hrs)
    have hpos : 0 < 2^(2*p) := by positivity
    omega
  have seen (r : ℕ) (hr : r ∈ J) : t < g r ∧ a (g r) ≤ B := by
    have hw := wide (mem_Ico.mp hr).1
    have hl := (hg r hr).1
    have hpos : 2 ≤ 2^p := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ p)
    exact ⟨by omega,(hg r hr).2.2⟩
  have hcard := (selected_holes J ht g increasing.injOn seen).trans_lt hf
  simp only [J,Nat.card_Ico] at hcard
  omega

lemma shifted_weight {B x k : ℕ} (hl : B ≤ x) (hu : x < B+2^k) :
    weight x ≤ weight B + k := by
  have h := weight_add B (x-B)
  rw [Nat.add_sub_of_le hl] at h
  exact h.trans (Nat.add_le_add_left (weight_lt_pow (by omega : x-B < 2^k)) _)

lemma window_fits {p r : ℕ} (hp : 8 ≤ p) (hl : 2*p+2 ≤ r) (hu : r ≤ 4*p+3) :
    2^r+2^(2*p) < 2^(8*p) := by
  have hs := scaled_le (show r+1 ≤ 8*p by omega)
  have hw := wide hl
  have hpos : 0 < 2^(2*p) := by positivity
  omega

/-- Trade a forward displacement of 2^p for one of 6p. Only one bit
is added to the centre, and the estimate still holds on a full interval. -/
lemma shrink {B p : ℕ} (hp : 8 ≤ p) (hB : 0 < B) (hb : weight B ≤ p)
    (h : ∀ i : ℕ, 0 < i → i ≤ B+2^(8*p) → a i ≤ max B i + 2^p) :
    ∃ r, 2*p+2 ≤ r ∧ r ≤ 4*p+3 ∧
      ∀ i : ℕ, 0 < i → i ≤ B+2^r+2^(2*p) → a i ≤ max (B+2^r) i + 6*p := by
  have first (i : ℕ) (hi : 0 < i) (hiB : i ≤ B) : a i ≤ B + 2^p := by
    simpa only [max_eq_left hiB] using h i hi (hiB.trans (Nat.le_add_right _ _))
  obtain ⟨t,ht,htb,ht1,ht2⟩ := find_pair hB first
  have hw : 2 ≤ 2^p := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ p)
  have hscale : 4*2^p ≤ 2^(8*p) := by
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show p+2 ≤ 8*p by omega)
    rw [pow_add] at hl
    omega
  have htpos : 0 < t := by omega
  have hat := h t htpos (by omega)
  have htw := shifted_weight ht1.le (show a t < B+2^(p+2) by rw [pow_add]; omega)
  have hf : ((Icc 1 B).filter fun j => j ∉ terms (t-1)).card < 2*p+2 := by
    by_contra! hmany
    exact ht2.not_ge (rank_forces_hit t B htpos (by omega))
  obtain ⟨r,hl,hu,good⟩ := clear_window hp htpos htb hf
  refine ⟨r,hl,hu,?_⟩
  intro i hi hiu
  have fit := window_fits hp hl hu
  have wh := wide hl
  have bs := base_space p
  by_cases early : i+2^p ≤ B+2^r
  · have := h i hi (by omega)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hj : 0 < j := by omega
  have hjb := good j (by omega) (by omega)
  have haj := h j hj (by omega)
  have hwj := shifted_weight hjb.le (show a j < B+2^(r+1) by rw [pow_succ']; omega)
  have step : a j.succ ≤ j + weight (a j) := a_succ_le hj
  omega

lemma grow_bounds {q : ℕ} (hq : 8 ≤ q) :
    4*q ≤ 2^(q-3) ∧ 8*2^(q-3) = 2^q := by
  constructor
  · induction q, hq using Nat.le_induction with
    | base => decide
    | succ q hq ih =>
      rw [show q.succ-3 = (q-3)+1 by omega, pow_succ]
      omega
  · have hh : 3+(q-3) = q := by omega
    have he := congrArg (fun j : ℕ => 2^j) hh
    change 2^(3+(q-3)) = 2^q at he
    rw [pow_add] at he
    exact he

lemma grown {q : ℕ} (hq : 8 ≤ q) (d : ℕ) :
    q ≤ (fun x : ℕ => 2^(x-3))^[d] q := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [iterate_succ_apply']
    have h := (grow_bounds (hq.trans ih)).1
    exact ih.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans h)

/-- Iterate without losing control of the centre's digit sum.
The input scale is a tower. The last allowance depends only on its base. -/
lemma descend {d p q B : ℕ}
    (hp : p = (fun x : ℕ => 2^(x-3))^[d] q)
    (hq : 8 ≤ q) (hB : 0 < B) (hw : weight B+d ≤ q)
    (h : ∀ i : ℕ, 0 < i → i ≤ B+2^(8*p) → a i ≤ max B i + 2^p) :
    ∃ C, B < C ∧ C+2^(2*q) ≤ B+2^(8*p) ∧ weight C ≤ weight B+d+1 ∧
      ∀ i : ℕ, 0 < i → i ≤ C+2^(2*q) → a i ≤ max C i + 6*q := by
  induction d generalizing p B with
  | zero =>
    change p = q at hp
    subst p
    obtain ⟨r,hl,hu,f⟩ := shrink hq hB (by omega) h
    have fit := window_fits hq hl hu
    have hwt := weight_add B (2^r)
    rw [weight_pow] at hwt
    have : 0 < 2^r := by positivity
    exact ⟨B+2^r,by omega,by omega,by omega,f⟩
  | succ d ih =>
    let u := (fun x : ℕ => 2^(x-3))^[d] q
    have hqu : q ≤ u := grown hq d
    have h8 := hq.trans hqu
    rw [iterate_succ_apply'] at hp
    change p = 2^(u-3) at hp
    have hu := grow_bounds h8
    have ph : 4*u ≤ p := by rw [hp]; exact hu.1
    have pw : 8*p = 2^u := by rw [hp]; exact hu.2
    obtain ⟨r,hl,hr,f⟩ := shrink (by omega : 8 ≤ p) hB (by omega) h
    have fit := window_fits (by omega : 8 ≤ p) hl hr
    have hwt := weight_add B (2^r)
    rw [weight_pow] at hwt
    have wt : weight (B+2^r)+d ≤ q := by omega
    have hs : 2^(8*u) ≤ 2^(2*p) := Nat.pow_le_pow_right (by decide) (by omega)
    have f' (i : ℕ) (hi : 0 < i) (hloc : i ≤ B+2^r+2^(8*u)) :
        a i ≤ max (B+2^r) i + 2^u := by
      exact (f i hi (hloc.trans (Nat.add_le_add_left hs _))).trans
        (Nat.add_le_add_left (by omega : 6*p ≤ 2^u) _)
    obtain ⟨C,hc,hh,hcw,res⟩ := ih (p := u) rfl (Nat.add_pos_left hB _) wt f'
    exact ⟨C,lt_of_le_of_lt (Nat.le_add_right _ _) hc,by omega,by omega,res⟩

lemma tower_room {p : ℕ} (hp : 8 ≤ p) :
    8*p < 2^p := by
  obtain ⟨h,hh⟩ := grow_bounds hp
  omega

/-- For each d this places a cut near an explicit power P. Every crossing
has source and target in strips of width 6(d+8), and the destination
has a sparse binary expansion. -/
lemma tower_cut (d : ℕ) :
    let q := d+8
    let p := (fun x : ℕ => 2^(x-3))^[d] q
    let P := 2^(2^p)
    ∃ N, P < N ∧ N < P+2^(8*p) ∧ weight N ≤ d+3 ∧
       ∀ i : ℕ, 0 < i → i ≤ N → N < a i →
         N < i+6*q ∧ a i ≤ N+6*q ∧ weight (a i) ≤ d+3+Nat.log 2 (6*q+1) := by
  intro q p P
  have hq : 8 ≤ q := by dsimp [q]; omega
  have hqp : q ≤ p := grown hq d
  have hp := hq.trans hqp
  have hpos : 0 < P := by dsimp [P]; positivity
  have hsize : 2^(8*p) < P :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (tower_room hp)
  have wt : weight P = 1 := weight_pow _
  have env (i : ℕ) (hi : 0 < i) (hiP : i ≤ P+2^(8*p)) : a i ≤ max P i + 2^p := by
    have hpow : i < 2^(2^p+1) := by
      rw [pow_succ]
      change i < P*2
      omega
    have hh := Nat.log_lt_of_lt_pow hi.ne' hpow
    have := displacement hi
    omega
  have pw : weight P+d ≤ q := by unfold q; omega
  obtain ⟨C,hC,hupper,wC,h⟩ := descend (p := p) (d := d) rfl hq hpos pw env
  let N := C+2^q
  have gap := tower_room hq
  have gap' : 2^q < 2^(2*q) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
  have hNC : N = C+2^q := rfl
  have wn : weight N ≤ d+3 := by
    have ht := weight_add C (2^q)
    rw [weight_pow] at ht
    unfold N
    omega
  refine ⟨N,by omega,by omega,wn,?_⟩
  intro i hi hiN ha
  have hj := h i hi (by omega)
  have hu : a i ≤ N+6*q := by omega
  refine ⟨by omega,hu,?_⟩
  have hw := weight_add N (a i - N)
  rw [Nat.add_sub_of_le ha.le] at hw
  have hl := Nat.le_log_of_pow_le Nat.one_lt_two (pow_weight_le (a i - N))
  have hm := Nat.log_mono_right (b := 2) (show a i - N+1 ≤ 6*q+1 by omega)
  omega

-- The last-visit argument is adapted from @treybeathard-jpg.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a357961.R2.lean#L89-L107 (via LTS Wiki)
lemma last_visit {n N : ℕ} (hn : 0 < n) (hc : ¬ ∃ k : ℕ, 0 < k ∧ a^[k] n = n)
    (hnN : n ≤ N) :
    ∃ M : ℕ, 0 < a^[M] n ∧ a^[M] n ≤ N ∧ N < a (a^[M] n) ∧
       ∀ t, M < t → N < a^[t] n := by
  classical
  let visit := fun t : ℕ => a^[t] n
  let visits : Set ℕ := visit ⁻¹' Set.Iic N
  have hfinite : visits.Finite := (Set.finite_Iic N).preimage (no_repeat hn hc).injOn
  have hzero : 0 ∈ visits := hnN
  let times := hfinite.toFinset
  have htimes : times.Nonempty := ⟨0,hfinite.mem_toFinset.mpr hzero⟩
  let M := times.max' htimes
  have hM : M ∈ times := times.max'_mem htimes
  have hlast : ∀ t, M < t → N < visit t := by
    intro t ht
    by_contra! h
    have htim : t ∈ times := hfinite.mem_toFinset.mpr h
    exact (not_le.mpr ht) (times.le_max' t htim)
  let x := visit M
  have hx : x ≤ N := hfinite.mem_toFinset.mp hM
  have hpx : 0 < x := (positive_map.iterate M) hn
  have hnext : N < a x := by
    have := hlast (M+1) (by omega)
    simpa [x,visit,Function.iterate_succ_apply'] using this
  exact ⟨M,hpx,hx,hnext,hlast⟩

lemma large_power (test : H2) {n : ℕ} (hn : 0 < n)
    (hc : ¬ ∃ k : ℕ, 0 < k ∧ a^[k] n = n) (L : ℕ) :
    ∃ m t : ℕ, L < 2^m ∧ a^[t] n = 2^m := by
  classical
  obtain ⟨d,hd,hpass⟩ := test (max n L)
  let q := d+8
  let p := (fun x : ℕ => 2^(x-3))^[d] q
  let P := 2^(2^p)
  let S := {b : ℕ | P < b ∧ b < P+2^(8*p) ∧ weight b ≤ d+3 ∧
    ∀ i : ℕ, 0 < i → i ≤ b → b < a i →
      b < i+6*q ∧ a i ≤ b+6*q ∧ weight (a i) ≤ d+3+Nat.log 2 (6*q+1)}
  have hne : S.Nonempty := tower_cut d
  let N := sInf S
  have hN : N ∈ S := Nat.sInf_mem hne
  obtain ⟨hlo,_,_,thin⟩ := hN
  have hp : q ≤ p := grown (by dsimp [q]; omega) d
  have hl : p < 2^p := Nat.lt_pow_self (by decide : 1 < 2)
  have hl' : 2^p < P := Nat.lt_pow_self (by decide : 1 < 2)
  have hdq : d < q := by unfold q; omega
  obtain ⟨M,hpos,hx,hup,after⟩ := last_visit hn hc (by omega : n ≤ N)
  obtain ⟨hnear,hend,hwt⟩ := thin _ hpos hx hup
  obtain ⟨T,works⟩ := hpass
  obtain ⟨t,_,h⟩ := works _ hpos hx hnear hup hend hwt
  have above := after (t+(M+1)) (by omega)
  have he : a^[t+(M+1)] n = a^[t] (a (a^[M] n)) := by
    rw [iterate_add_apply,iterate_succ_apply']
  rw [he] at above
  rcases h with back | ⟨m,hm⟩
  · exact (above.not_ge back).elim
  · exact ⟨m,t+(M+1),lt_trans (by omega : L < N) (hm ▸ above),he.trans hm⟩

theorem main : H1 → H2 → OMA.R_oeis_a357961_R1.H2 := by
  intro bounded test n _ hn
  by_contra hc
  obtain ⟨e,t,_,he⟩ := large_power test hn hc 0
  obtain ⟨L,hl⟩ := bounded e
  have hpow : 0 < 2^e := by positivity
  have hnr : ¬ ∃ k : ℕ, 0 < k ∧ a^[k] (2^e) = 2^e := by
    rintro ⟨k,hk,hr⟩
    have eq : a^[k+t] n = a^[t] n := by rw [iterate_add_apply,he,hr]
    have := no_repeat hn hc (show (fun i : ℕ => a^[i] n) (k+t) =
      (fun i : ℕ => a^[i] n) t from eq)
    omega
  obtain ⟨m,u,hm,hu⟩ := large_power test hpow hnr L
  exact hm.not_ge (hl u m hu)

end OMA.R_oeis_a357961_R1_H2_R2
