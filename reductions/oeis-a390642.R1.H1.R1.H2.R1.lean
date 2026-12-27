import OMAReductions.R_oeis_a390642_R1_H1_R1

-- Reduction oeis-a390642.R1.H1.R1.H2.R1 of step oeis-a390642.R1.H1.R1.H2
-- Credit: @flash631

/-!
The only sequence-specific estimate requested is that the lower limits of
a(n)/n² and of the ratio of prefix sums of a(i) and i² coincide and are positive.
No value for their common limit is specified.

For each resolution m, pack small squares of indices into the exact pair count
at one contact m*q. This bounds a sector of integer points for every m.
Apply that bound at a different scale, just above the radius set by a jump.
A proportional jump would leave an unused rectangle of quadratic size,
whereas the count allows an arbitrarily small quadratic error and a linear one.
-/

namespace OMA.R_oeis_a390642_R1_H1_R1_H2_R1

open OMA.S_oeis_a390642 Filter Finset

private lemma blocks_unique {q x y r s : ℕ} (hq : 0 < q) (hr : r < q) (hs : s < q)
    (h : q*x+r = q*y+s) : x = y ∧ r = s := by
  have eq := congrArg (fun z : ℕ => z / q) h
  change (q*x+r) / q = (q*y+s) / q at eq
  rw [Nat.mul_add_div hq, Nat.mul_add_div hq, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs] at eq
  have he : x = y := by omega
  subst y
  exact ⟨rfl, Nat.add_left_cancel h⟩

private lemma block_cost {m q i r : ℕ} {c : ℝ} (hc : 0 < c) (hr : r < q)
    (hi : i + 2 ≤ m)
    (hu : ∀ t : ℕ, t ≤ m*q → (a t : ℝ) ≤ c * (((t : ℝ) + q)^2 + (q : ℝ)^2)) :
    q*i+r < m*q-1 ∧
    (a (q*i+r+1) : ℝ) ≤ c * (((i:ℝ)+2)^2 + 1) * (q:ℝ)^2 := by
  have hie : q*i + 2*q ≤ m*q := by
    simpa only [Nat.add_mul, Nat.mul_comm i q] using Nat.mul_le_mul_right q hi
  have hir : q*i+r+1+q ≤ (i+2)*q := by
    rw [Nat.add_mul, Nat.mul_comm i q]
    omega
  have hcost : (↑(q*i+r+1) : ℝ) + q ≤ ((i:ℝ)+2) * q := by exact_mod_cast hir
  refine ⟨by omega, (hu _ (by omega : q*i+r+1 ≤ m*q)).trans ?_⟩
  calc
    _ ≤ c * ((((i:ℝ)+2) * q)^2 + (q : ℝ)^2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_pow_left₀ (by positivity) hcost 2) le_rfl) hc.le
    _ = _ := by ring

private lemma block_pair {m q i j r s : ℕ} {c : ℝ} (hc : 0 < c)
    (hr : r < q) (hs : s < q) (hij : i < j)
    (hd : (i+2)^2 + (j+2)^2 + 4 ≤ m^2)
    (hl : c * (((m*q : ℕ) : ℝ)^2 - (q : ℝ)^2) ≤ (a (m*q) : ℝ))
    (hu : ∀ t : ℕ, t ≤ m*q → (a t : ℝ) ≤ c * (((t : ℝ) + q)^2 + (q : ℝ)^2)) :
    q*i+r < m*q-1 ∧ q*j+s < m*q-1 ∧ q*i+r ≤ q*j+s ∧
      a (q*i+r+1) + a (q*j+s+1) ≤ a (m*q) := by
  have hj : j+2 ≤ m := by nlinarith
  obtain ⟨hi', hci⟩ := block_cost (i := i) hc hr (by omega : i+2 ≤ m) hu
  obtain ⟨hj', hcj⟩ := block_cost hc hs hj hu
  have ho : q*i+q ≤ q*j := by
    simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left q (show i + 1 ≤ j from hij)
  refine ⟨hi', hj', by omega, ?_⟩
  have hd' : ((i:ℝ)+2)^2 + ((j:ℝ)+2)^2 + 4 ≤ (m:ℝ)^2 := by exact_mod_cast hd
  have harea := mul_le_mul_of_nonneg_right hd' (show 0 ≤ c*(q:ℝ)^2 by positivity)
  have hh : (a (q*i+r+1) : ℝ) + (a (q*j+s+1) : ℝ) ≤ (a (m*q) : ℝ) := by
    rw [Nat.cast_mul] at hl
    linarith only [hci, hcj, harea, hl, show 0 ≤ c*(q:ℝ)^2 by positivity]
  exact_mod_cast hh

/-- Each interior pair gives a whole square of distinct index pairs. -/
private lemma packed_count {c : ℝ} (hc : 0 < c) {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hl : c * (((m*q : ℕ) : ℝ)^2 - (q : ℝ)^2) ≤ (a (m*q) : ℝ))
    (hu : ∀ t : ℕ, t ≤ m*q → (a t : ℝ) ≤ c * (((t : ℝ) + q)^2 + (q : ℝ)^2)) :
    ((range m ×ˢ range m).filter (fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ (p.1+2)^2 + (p.2+2)^2 + 4 ≤ m^2)).card * (q*q) ≤ a (m*q) := by
  let D := ((range m ×ˢ range m).filter (fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ (p.1+2)^2 + (p.2+2)^2 + 4 ≤ m^2))
  let n := m*q-1
  let P := ((range n ×ˢ range n).filter (fun p : ℕ × ℕ =>
      p.1 ≤ p.2 ∧ a (p.1+1) + a (p.2+1) ≤ a (n+1)))
  have hn : n + 1 = m*q := Nat.sub_add_cancel (Nat.mul_pos hm hq)
  let f : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ :=
    fun z => (q*z.1.1 + z.2.1, q*z.1.2 + z.2.2)
  have fill : (D ×ˢ (range q ×ˢ range q)).card ≤ P.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨⟨i,j⟩,⟨r,s⟩⟩ hz
      obtain ⟨hp,hb⟩ := mem_product.mp hz
      obtain ⟨_, hij, hd⟩ := mem_filter.mp hp
      obtain ⟨hr,hs⟩ := mem_product.mp hb
      obtain ⟨hi,hj,ho,ha⟩ := block_pair hc (mem_range.mp hr) (mem_range.mp hs) hij hd hl hu
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩,
        ho, by rw [hn]; exact ha⟩
    · rintro ⟨⟨i,j⟩,⟨r,s⟩⟩ hz ⟨⟨i',j'⟩,⟨r',s'⟩⟩ hz' he
      obtain ⟨hr,hs⟩ := mem_product.mp (mem_product.mp hz).2
      obtain ⟨hr',hs'⟩ := mem_product.mp (mem_product.mp hz').2
      change (q*i+r, q*j+s) = (q*i'+r', q*j'+s') at he
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
      obtain ⟨rfl,rfl⟩ := blocks_unique hq (mem_range.mp hr) (mem_range.mp hr') e₁
      obtain ⟨rfl,rfl⟩ := blocks_unique hq (mem_range.mp hs) (mem_range.mp hs') e₂
      rfl
  rw [card_product, card_product, card_range] at fill
  have hct : P.card + (n+1) = a (n+1) :=
    OMA.R_oeis_a390642_R1.greedy_invariants.2 n
  exact fill.trans ((Nat.le_add_right _ _).trans (hct.trans (congrArg a hn)).le)

private lemma disk_bound {c : ℝ} (hc : 0 < c) {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hl : c * (((m*q : ℕ) : ℝ)^2 - (q : ℝ)^2) ≤ (a (m*q) : ℝ))
    (hu : ∀ t : ℕ, t ≤ m*q → (a t : ℝ) ≤ c * (((t : ℝ) + q)^2 + (q : ℝ)^2)) :
    (((range m ×ˢ range m).filter (fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ (p.1+2)^2 + (p.2+2)^2 + 4 ≤ m^2)).card : ℝ) ≤ c * (((m:ℝ)+1)^2 + 1) := by
  apply le_of_mul_le_mul_right _ (show 0 < (q:ℝ)^2 by positivity)
  calc
    _ ≤ (a (m*q) : ℝ) := by
      rw [sq (q:ℝ)]
      exact_mod_cast packed_count hc hm hq hl hu
    _ ≤ _ := (hu _ le_rfl).trans (by rw [Nat.cast_mul]; exact le_of_eq (by ring))

private lemma inside_sector {i j s : ℕ} (h : i < j)
    (hd : (i+1)^2 + (j+1)^2 ≤ s^2) :
    (i,j) ∈ ((range (s+3) ×ˢ range (s+3)).filter (fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ (p.1+2)^2 + (p.2+2)^2 + 4 ≤ (s+3)^2)) := by
  have hj : j+1 ≤ s := by nlinarith
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, h, ?_⟩
  · change i < s+3
    omega
  · change j < s+3
    omega
  · change (i+2)^2 + (j+2)^2 + 4 ≤ (s+3)^2
    nlinarith

/-- Under a large jump, an entire rectangle fits outside the old index
square but inside the sector. The diagonal and small indices cost only
linearly many pairs. -/
private lemma spare_rectangle {n N s r : ℕ} (hr : n + 3*r ≤ s)
    (hshape : ∀ i j : ℕ, N ≤ i → i < j → j < n → a (i+1) + a (j+1) ≤ a (n+1) →
      (i+1)^2 + (j+1)^2 ≤ s^2) :
    a (n+1) + r^2 ≤ ((range (s+3) ×ˢ range (s+3)).filter (fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ (p.1+2)^2 + (p.2+2)^2 + 4 ≤ (s+3)^2)).card + (N+2)*n + 1 := by
  let D := ((range (s+3) ×ˢ range (s+3)).filter (fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ (p.1+2)^2 + (p.2+2)^2 + 4 ≤ (s+3)^2))
  let P := ((range n ×ˢ range n).filter (fun p : ℕ × ℕ =>
      p.1 ≤ p.2 ∧ a (p.1+1) + a (p.2+1) ≤ a (n+1)))
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1,n+r+p.2)
  let B := (range r ×ˢ range r).image f
  have hfi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    change (x,n+r+y) = (x',n+r+y') at h
    obtain ⟨hx,hy⟩ := Prod.mk.inj h
    exact Prod.ext hx (Nat.add_left_cancel hy)
  have hb : B.card = r^2 := by
    unfold B
    rw [card_image_of_injective _ hfi, card_product, card_range, sq]
  have sep : Disjoint P B := by
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨⟨x,y⟩, _, rfl⟩ := mem_image.mp hp'
    have hz : n+r+y < n := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2
    omega
  have hsub : P ∪ B ⊆ D ∪ (range N ×ˢ range n) ∪ (range n).diag := by
    rintro ⟨i,j⟩ h
    rcases mem_union.mp h with hp | hp
    · obtain ⟨hp',hle,hpair⟩ := mem_filter.mp hp
      obtain ⟨hi,hj⟩ := mem_product.mp hp'
      change i ≤ j at hle
      rcases hle.eq_or_lt with he | hl
      · exact mem_union.mpr (.inr (mem_diag.mpr ⟨hi, he⟩))
      apply mem_union.mpr
      left
      apply mem_union.mpr
      by_cases hNi : N ≤ i
      · exact .inl (inside_sector hl (hshape _ _ hNi hl (mem_range.mp hj) hpair))
      · exact .inr (mem_product.mpr ⟨mem_range.mpr (lt_of_not_ge hNi), hj⟩)
    · obtain ⟨⟨x,y⟩, hxy, he⟩ := mem_image.mp hp
      have hx : x < r := mem_range.mp (mem_product.mp hxy).1
      have hy : y < r := mem_range.mp (mem_product.mp hxy).2
      change (x,n+r+y) = (i,j) at he
      obtain ⟨ex,ey⟩ := Prod.mk.inj he
      have ht : i+1+(j+1) ≤ s := by omega
      have hd := Nat.pow_le_pow_left ht 2
      have hs : (i+1)^2 + (j+1)^2 ≤ s^2 := by nlinarith
      exact mem_union.mpr (.inl (mem_union.mpr (.inl (inside_sector (by omega) hs))))
  have hpc : P.card + (n+1) = a (n+1) :=
    OMA.R_oeis_a390642_R1.greedy_invariants.2 n
  have hcard : P.card + r^2 ≤ D.card + N*n + n := by
    rw [← hb, ← card_union_of_disjoint sep]
    calc
      _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
      _ = _ := by rw [card_product, diag_card, card_range, card_range]
  change a (n+1) + r^2 ≤ D.card + (N+2)*n + 1
  rw [Nat.add_mul]
  omega

private lemma least_radius {d : ℝ} (hd : 0 < d) (y : ℕ) :
    ∃ s : ℕ, 0 < s ∧ (y : ℝ) < d * (s:ℝ)^2 ∧
      d * ((s:ℝ)-1)^2 ≤ (y:ℝ) := by
  have hex : ∃ s : ℕ, (y:ℝ) < d * (s:ℝ)^2 := by
    obtain ⟨s, hs⟩ := exists_nat_gt ((y:ℝ) / d + 1)
    have h1 : (1 : ℝ) < s := by linarith [show (0:ℝ) ≤ y / d by positivity]
    have lt : (y:ℝ) / d < (s:ℝ)^2 := by nlinarith
    exact ⟨s, (div_lt_iff₀' hd).mp lt⟩
  let s := Nat.find hex
  have hs : (y:ℝ) < d * (s:ℝ)^2 := Nat.find_spec hex
  have hpos : 0 < s := by
    by_contra! hz
    have he : s = 0 := by omega
    simp [he] at hs
    exact (Nat.cast_nonneg y).not_gt hs
  refine ⟨s, hpos, hs, ?_⟩
  have hn : d * ((↑(s-1) : ℝ))^2 ≤ y :=
    not_lt.mp (Nat.find_min hex (show s-1 < s by omega))
  rw [Nat.cast_sub hpos, Nat.cast_one] at hn
  exact hn

private lemma radius_jump {k n s : ℕ} {d : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hx : d * (n:ℝ)^2 ≤ (a n : ℝ)) (hy : (a (n+1) : ℝ) < d * (s:ℝ)^2)
    (hg : a n < k * (a (n+1) - a n)) :
    (k+1) * n^2 < k * s^2 := by
  have ho : (k+1) * a n < k * a (n+1) := by
    rw [Nat.mul_sub] at hg
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have ho' : ((k:ℝ)+1) * (a n : ℝ) < (k:ℝ) * (a (n+1) : ℝ) := by exact_mod_cast ho
  have lt : ((k:ℝ)+1) * (n:ℝ)^2 < (k:ℝ) * (s:ℝ)^2 := by
    apply lt_of_mul_lt_mul_left _ hd.le
    calc
      d * (((k:ℝ)+1) * (n:ℝ)^2) = ((k:ℝ)+1) * (d * (n:ℝ)^2) := by ring
      _ ≤ ((k:ℝ)+1) * (a n : ℝ) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ < _ := ho'
      _ < (k:ℝ) * (d * (s:ℝ)^2) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = _ := by ring
  exact_mod_cast lt

private lemma room_of_jump {k n s : ℕ} (h : (k+1) * n^2 < k * s^2)
    (hb : 12 * (k+1) ≤ s) :
    n < s ∧ ∃ r : ℕ, n + 3*r ≤ s ∧ s ≤ 12*(k+1)*r := by
  have hns : n < s := by
    by_contra! hl
    exact (not_le.mpr h) (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hl 2))
  have hs : s < 2 * (k+1) * (s-n) := by
    by_contra! hle
    have hle' := Nat.mul_le_mul_right s hle
    obtain ⟨z,he⟩ := Nat.exists_eq_add_of_le hns.le
    rw [he, Nat.add_sub_cancel_left] at hle'
    rw [he] at h
    nlinarith only [h, hle', Nat.zero_le ((k+1)*z^2)]
  let r := (s-n) / 3
  have hr : s-n ≤ 3*(r+1) := by dsimp [r]; omega
  have hu := Nat.mul_le_mul_left (2*(k+1)) hr
  refine ⟨hns, r, ?_, ?_⟩
  · dsimp [r]
    omega
  · nlinarith only [hs, hu, hb]

private lemma rectangle_cost {c ε : ℝ} {n s r y b N : ℕ}
    (hc : 0 < c) (he : 0 < ε) (hns : n < s)
    (hl : (c-ε) * ((s:ℝ)-1)^2 ≤ (y:ℝ))
    (ha : y + r^2 ≤ b + (N+2)*n + 1)
    (hb : (b:ℝ) ≤ c * ((((s+3 : ℕ) : ℝ)+1)^2 + 1)) :
    (r:ℝ)^2 ≤ ε * (s:ℝ)^2 + (26*c + (N:ℝ) + 3)*s := by
  have hs : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hns' : (n:ℝ) ≤ s := by exact_mod_cast hns.le
  have ht := mul_le_mul_of_nonneg_left hns' (show (0:ℝ) ≤ (N:ℝ)+2 by positivity)
  have ha' : (y:ℝ) + (r:ℝ)^2 ≤ (b:ℝ) + ((N:ℝ)+2)*n + 1 := by exact_mod_cast ha
  push_cast at hb
  linarith only [hl, ha', hb, ht, hs, mul_le_mul_of_nonneg_left hs hc.le,
    mul_le_mul_of_nonneg_left hs he.le, he]

private lemma no_large_rectangle {s r L : ℕ} {ε W : ℝ}
    (hs : 0 < s) (hL : s ≤ L*r)
    (hε : 2 * (L:ℝ)^2 * ε ≤ 1)
    (hbig : 2 * (L:ℝ)^2 * W < s)
    (hb : (r:ℝ)^2 ≤ ε * (s:ℝ)^2 + W*s) : False := by
  have hL' : (s:ℝ) ≤ (L:ℝ) * r := by exact_mod_cast hL
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg s) hL' 2
  have hu := mul_le_mul_of_nonneg_left hb (sq_nonneg (L:ℝ))
  have hv := mul_le_mul_of_nonneg_right hε (sq_nonneg (s:ℝ))
  have hw := mul_lt_mul_of_pos_right hbig (show (0:ℝ) < s by exact_mod_cast hs)
  linarith only [hsq, hu, hv, hw]

private lemma shape_of_pair {i j n s : ℕ} {d : ℝ} (hd : 0 < d)
    (hi : d * ((↑(i+1) : ℝ))^2 ≤ (a (i+1) : ℝ))
    (hj : d * ((↑(j+1) : ℝ))^2 ≤ (a (j+1) : ℝ))
    (hp : a (i+1) + a (j+1) ≤ a (n+1)) (hs : (a (n+1) : ℝ) < d * (s:ℝ)^2) :
    (i+1)^2 + (j+1)^2 ≤ s^2 := by
  have hp' : (a (i+1) : ℝ) + (a (j+1) : ℝ) ≤ (a (n+1) : ℝ) := by exact_mod_cast hp
  have h := (add_le_add hi hj).trans (hp'.trans hs.le)
  rw [← mul_add] at h
  exact_mod_cast (le_of_mul_le_mul_left h hd)

/-- A positive quadratic lower envelope whose coefficient is also approached
by the normalized sums along arbitrarily long initial segments. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (c - ε) * (n : ℝ)^2 ≤ (a n : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      (∑ i ∈ range n, ((a i : ℝ) - c * (i : ℝ)^2)) ≤ ε * (n : ℝ)^3)

/-- Recover simultaneous bounds at a prescribed resolution from one-sided
control of partial sums. This step applies to any nondecreasing sequence. -/
def H2 : Prop :=
  ∀ (u : ℕ → ℕ) (c : ℝ), Monotone u → 0 < c →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (c - ε) * (n : ℝ)^2 ≤ (u n : ℝ)) →
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      (∑ i ∈ range n, ((u i : ℝ) - c * (i : ℝ)^2)) ≤ ε * (n : ℝ)^3) →
    ∀ m : ℕ, 0 < m →
    ∃ q : ℕ, 0 < q ∧ c * (((m*q : ℕ) : ℝ)^2 - (q : ℝ)^2) ≤ (u (m*q) : ℝ) ∧
      ∀ i : ℕ, i ≤ m*q → (u i : ℝ) ≤ c * (((i : ℝ) + q)^2 + (q : ℝ)^2)

theorem main : H1 → H2 → OMA.R_oeis_a390642_R1_H1_R1.H2 := by
  rintro ⟨c,hc,hlo,havg⟩ hgrid
  have hmono := OMA.R_oeis_a390642_R1.greedy_invariants.1.monotone
  intro k hk
  let L := 12*(k+1)
  have hL : 0 < L := by dsimp only [L]; omega
  let ε := min (c/2) (1/(2*(L:ℝ)^2))
  have he : 0 < ε := by dsimp only [ε]; positivity
  have hd : 0 < c - ε := by
    have : ε ≤ c/2 := min_le_left _ _
    linarith
  have he' : 2*(L:ℝ)^2*ε ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < 2*(L:ℝ)^2)]
    exact min_le_right _ _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlo ε he)
  let W := 26*c + (N:ℝ) + 3
  obtain ⟨M, hM⟩ := exists_nat_gt (2*(L:ℝ)^2*W)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop L, eventually_ge_atTop M]
    with t htN htL htM
  let n := t+1
  change k * (a (n+1) - a n) ≤ a n
  by_contra! hg
  obtain ⟨s,hs,hy,hl⟩ := least_radius hd (a (n+1))
  have hrad := radius_jump hd hk (hN n (by dsimp [n]; omega)) hy hg
  have hns : n < s := by
    by_contra! hle
    exact (not_le.mpr hrad) (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hle 2))
  obtain ⟨_,r,hr,hsize⟩ := room_of_jump hrad (by change L ≤ s; dsimp [n] at hns; omega)
  have hrect := spare_rectangle (N := N) hr (by
    intro i j hi hij _ hp
    exact shape_of_pair hd (hN _ (by omega)) (hN _ (by omega)) hp hy)
  obtain ⟨q,hq,hql,hqu⟩ := hgrid a c hmono hc hlo havg (s+3) (by omega)
  have hdisc := disk_bound hc (m := s+3) (by omega) hq hql hqu
  have hcost := rectangle_cost hc he hns hl hrect hdisc
  have hMs : M ≤ s := by dsimp [n] at hns; omega
  exact no_large_rectangle hs hsize he'
    (hM.trans_le (by exact_mod_cast hMs : (M:ℝ) ≤ s)) hcost

end OMA.R_oeis_a390642_R1_H1_R1_H2_R1
