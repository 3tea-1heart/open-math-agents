import OMAReductions.R_Erdos654_erdos_654_parts_ii_R1_H2_R1

/-!
# Counting perpendicular bisectors by pairs of pins

For an ordered chord let k count the pins on its bisector. Charge its
first pin for free. The remaining k - 1 pins cost at most k(k-1)/2
unordered pairs of pins, with a saving when k is at least three.

Two different unoriented chords charged to the same pair of pins have
all endpoints on one line perpendicular to the pin line. Otherwise
sliding the center along the pin line gives a circle through four points.
Set these repeated chords aside. For all other chords the charge is
injective up to reversal.

The inputs concern vacancies in this assignment and the cost of the
collinear exceptions. The transfer to pinned distances uses the full
second moment of the shell sizes.
-/

namespace OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1_H1_R1

open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

private abbrev Pair (n : ℕ) := Fin n × Fin n
private abbrev pairs (n : ℕ) := (univ : Finset (Fin n)).offDiag

private def sq (x y : Fin n → ℝ) (u v : ℝ) (a : Fin n) :=
  (x a - u)^2 + (y a - v)^2

private def Sparse (x y : Fin n → ℝ) : Prop :=
  (∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j)) ∧
  ∀ u v r : ℝ, #(univ.filter fun i => sq x y u v i = r) ≤ 3

private def pins (x y : Fin n → ℝ) (p : Pair n) :=
  univ.filter fun i => sq x y (x i) (y i) p.1 = sq x y (x i) (y i) p.2

private def proj (x y : Fin n → ℝ) (q : Pair n) (a : Fin n) :=
  (x q.2 - x q.1) * x a + (y q.2 - y q.1) * y a

/-- Another chord on the same perpendicular line reflected by the same axis. -/
private def Repeated (x y : Fin n → ℝ) (p : Pair n) : Prop :=
  ∃ r ∈ pairs n, r ≠ p ∧ r ≠ p.swap ∧ ∃ q ∈ (pins x y p).offDiag,
    q ∈ (pins x y r).offDiag ∧ proj x y q p.1 = proj x y q r.1

private def charge (x y : Fin n → ℝ) (p : Pair n) : Finset (Pair n) :=
  if Repeated x y p then ∅ else (pins x y p).offDiag

private def load (x y : Fin n → ℝ) (q : Pair n) :=
  #((pairs n).filter fun p => q ∈ charge x y p)

/-- Unused ordered slots on pin lines, plus two units for every empty bisector. -/
private def vacant (x y : Fin n → ℝ) :=
  (∑ q ∈ pairs n, (2 - load x y q)) +
  ∑ p ∈ pairs n, if #(pins x y p) = 0 then 2 else 0

private def rich (x y : Fin n → ℝ) :=
  ∑ p ∈ pairs n, if ¬ Repeated x y p ∧ 3 ≤ #(pins x y p) then 2 else 0

private def excess (x y : Fin n → ℝ) :=
  ∑ p ∈ pairs n, if Repeated x y p then 2 * (#(pins x y p) - 1) else 0

/-- A positive density of vacant slots, empty bisectors or nonrepeated
chords with at least three pins. -/
def H1 : Prop :=
  ∃ a N : ℕ, 1 ≤ a ∧ ∀ n ≥ N, ∀ x y : Fin n → ℝ, Sparse x y →
    n * n ≤ a * (vacant x y + rich x y)

/-- The repeated collinear chords consume at most a fixed fraction of
the vacancies, without using any of the savings on rich ordinary chords. -/
def H2 : Prop :=
  ∃ b N : ℕ, 1 ≤ b ∧ ∀ n ≥ N, ∀ x y : Fin n → ℝ, Sparse x y →
    b * excess x y + vacant x y ≤ b * vacant x y

variable {x y : Fin n → ℝ} {p r q : Pair n}

private lemma projected (h : q ∈ (pins x y p).offDiag) :
    proj x y q p.1 = proj x y q p.2 := by
  obtain ⟨ha, hb, _⟩ := mem_offDiag.mp h
  have e := (mem_filter.mp ha).2
  have f := (mem_filter.mp hb).2
  unfold sq at e f
  unfold proj
  linear_combination (e - f) / 2

private lemma slide (x y : Fin n → ℝ) (q : Pair n) (t : ℝ) (a b : Fin n) :
    sq x y (x q.1 + t * (x q.2 - x q.1)) (y q.1 + t * (y q.2 - y q.1)) a -
      sq x y (x q.1 + t * (x q.2 - x q.1)) (y q.1 + t * (y q.2 - y q.1)) b =
    sq x y (x q.1) (y q.1) a - sq x y (x q.1) (y q.1) b -
      2 * t * (proj x y q a - proj x y q b) := by
  unfold sq proj
  ring

private lemma common_line (hs : Sparse x y) (hp : q ∈ (pins x y p).offDiag)
    (hr : q ∈ (pins x y r).offDiag) (hpn : p.1 ≠ p.2) (hrn : r.1 ≠ r.2) :
    proj x y q p.1 = proj x y q r.1 := by
  by_contra h
  let f := sq x y (x q.1) (y q.1)
  let t := (f p.1 - f r.1) / (2 * (proj x y q p.1 - proj x y q r.1))
  let u := x q.1 + t * (x q.2 - x q.1)
  let v := y q.1 + t * (y q.2 - y q.1)
  have equal (s : Pair n) (he : q ∈ (pins x y s).offDiag) :
      sq x y u v s.1 = sq x y u v s.2 := by
    apply sub_eq_zero.mp
    rw [show sq x y u v s.1 - sq x y u v s.2 = _ from slide x y q t s.1 s.2,
      projected he, (mem_filter.mp (mem_offDiag.mp he).1).2]
    ring
  have cross : sq x y u v p.1 = sq x y u v r.1 := by
    apply sub_eq_zero.mp
    rw [show sq x y u v p.1 - sq x y u v r.1 = _ from slide x y q t p.1 r.1]
    have ht : t * (2 * (proj x y q p.1 - proj x y q r.1)) = f p.1 - f r.1 :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h))
    dsimp only [f] at ht
    linear_combination -ht
  have h11 : p.1 ≠ r.1 := fun e => h (congrArg _ e)
  have h12 : p.1 ≠ r.2 := fun e => h ((congrArg _ e).trans (projected hr).symm)
  have h21 : p.2 ≠ r.1 := fun e => h ((projected hp).trans (congrArg _ e))
  have h22 : p.2 ≠ r.2 := fun e =>
    h ((projected hp).trans ((congrArg _ e).trans (projected hr).symm))
  have sub : ({p.1, p.2, r.1, r.2} : Finset (Fin n)) ⊆
      univ.filter fun i => sq x y u v i = sq x y u v p.1 := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases hi with rfl | rfl | rfl | rfl
    · rfl
    · exact (equal p hp).symm
    · exact cross.symm
    · exact (equal r hr).symm.trans cross.symm
  have bound := (card_le_card sub).trans (hs.2 _ _ _)
  simp [hpn, hrn, h11, h12, h21, h22] at bound

private lemma capacity (hs : Sparse x y) (q : Pair n) : load x y q ≤ 2 := by
  unfold load
  let S := (pairs n).filter fun p => q ∈ charge x y p
  rcases S.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · change #S ≤ 2
    simp [h]
  apply le_trans _ (card_le_two (a := p) (b := p.swap))
  apply card_le_card
  intro r hr
  obtain ⟨hpp, hq⟩ := mem_filter.mp hp
  obtain ⟨hrr, hq'⟩ := mem_filter.mp hr
  simp only [charge] at hq hq'
  split at hq
  · contradiction
  next h =>
    split at hq'
    · contradiction
    by_contra hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact h ⟨r, hrr, hn.1, hn.2, q, hq, hq',
      common_line hs hq hq' (mem_offDiag.mp hpp).2.2 (mem_offDiag.mp hrr).2.2⟩

private lemma transpose {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β)
    (F : α → Finset β) (h : ∀ a ∈ s, F a ⊆ t) :
    ∑ b ∈ t, #(s.filter fun a => b ∈ F a) = ∑ a ∈ s, #(F a) := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr (h a ha)]

private def total (x y : Fin n → ℝ) :=
  ∑ p ∈ pairs n, #(pins x y p)

private lemma account (hs : Sparse x y) :
    2 * total x y + (vacant x y + rich x y) ≤ 4 * (n * n) + excess x y := by
  have tr : ∑ q ∈ pairs n, load x y q = ∑ p ∈ pairs n, #(charge x y p) := by
    exact transpose (pairs n) (pairs n) (charge x y) (by
      intro p _ q h
      unfold charge at h
      split at h
      · contradiction
      exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_offDiag.mp h).2.2⟩)
  have slots : (∑ q ∈ pairs n, (2 - load x y q)) +
      (∑ p ∈ pairs n, #(charge x y p)) = 2 * #(pairs n) := by
    rw [← tr, ← sum_add_distrib]
    simp [Nat.sub_add_cancel (capacity hs _), mul_comm]
  have each (p : Pair n) :
      2 * #(pins x y p) + (if #(pins x y p) = 0 then 2 else 0) +
        (if ¬ Repeated x y p ∧ 3 ≤ #(pins x y p) then 2 else 0) ≤
      2 + #(charge x y p) + (if Repeated x y p then 2 * (#(pins x y p) - 1) else 0) := by
    unfold charge
    by_cases hr : Repeated x y p
    · simp only [hr, not_true_eq_false, false_and, if_false, if_true, card_empty]
      split <;> omega
    simp only [hr, not_false_eq_true, true_and, if_false, offDiag_card]
    generalize #(pins x y p) = k
    by_cases h : 3 ≤ k
    · have := Nat.mul_le_mul_right k h
      split_ifs <;> omega
    have hk : k ≤ 2 := by omega
    interval_cases k <;> decide
  have sum := sum_le_sum (s := pairs n) fun p _ => each p
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at sum
  have size : #(pairs n) ≤ n * n := by simp [pairs, offDiag_card]
  unfold total vacant rich excess
  omega

private def radii (x y : Fin n → ℝ) (i : Fin n) :=
  #((univ.erase i).image (sq x y (x i) (y i)))

private lemma shell_bound (x y : Fin n → ℝ) (i : Fin n) :
    4 * n ≤ 6 * radii x y i + 6 + #((pairs n).filter fun p => i ∈ pins x y p) := by
  let f := sq x y (x i) (y i)
  let A := univ.image f
  let S := fun z => univ.filter fun j => f j = z
  have size : ∑ z ∈ A, #(S z) = n := by
    have h := sum_fiberwise_of_maps_to (s := univ) (t := A) (g := f)
      (fun j hj => mem_image_of_mem f hj) (fun _ => (1 : ℕ))
    simpa [S] using h
  have cover : A ⊆ insert (f i) ((univ.erase i).image f) := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    by_cases e : j = i
    · exact mem_insert.mpr (.inl (by rw [e]))
    exact mem_insert.mpr (.inr (mem_image_of_mem f (mem_erase.mpr ⟨e, hj⟩)))
  have ca := (card_le_card cover).trans (card_insert_le _ _)
  let T := (pairs n).filter fun p => i ∈ pins x y p
  have count : ∑ z ∈ A, #(S z).offDiag = #T := by
    have h := sum_fiberwise_of_maps_to (s := T) (t := A) (g := fun p => f p.1)
      (fun p _ => mem_image_of_mem f (mem_univ p.1)) (fun _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one] at h
    rw [← h]
    apply sum_congr rfl
    intro z _
    congr 1
    ext p
    simp only [T, S, pairs, mem_filter, mem_offDiag, mem_univ, pins, f]
    grind
  have localBound (z : ℝ) : 4 * #(S z) ≤ 6 + #(S z).offDiag := by
    rw [offDiag_card]
    generalize #(S z) = k
    by_cases h : k ≤ 5
    · interval_cases k <;> decide
    have := Nat.mul_le_mul_right k (show 6 ≤ k by omega)
    omega
  have H := sum_le_sum (s := A) fun z _ => localBound z
  rw [← mul_sum, size, sum_add_distrib, count, sum_const, smul_eq_mul] at H
  change 4 * n ≤ 6 * #((univ.erase i).image f) + 6 + #T
  omega

private lemma moment (x y : Fin n → ℝ) :
    4 * (n * n) ≤ 6 * (∑ i, radii x y i) + 6 * n + total x y := by
  have h := sum_le_sum (s := univ) fun i _ => shell_bound x y i
  rw [sum_add_distrib, sum_add_distrib,
    transpose (pairs n) univ (pins x y) (fun _ _ => subset_univ _)] at h
  simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  unfold total
  nlinarith only [h]

private lemma combine {a b V R E T D : ℕ}
    (hb : 1 ≤ b) (hn : 48 * a * b < n)
    (h₁ : n * n ≤ a * (V + R)) (h₂ : b * E + V ≤ b * V)
    (hc : 2 * T + (V + R) ≤ 4 * (n * n) + E)
    (hm : 4 * (n * n) ≤ 6 * D + 6 * n + T) :
    n * ((48 * a * b + 3) * n) < 3 * (48 * a * b) * D := by
  have gap : 2 * b * T + (V + R) ≤ 4 * b * (n * n) := by
    linarith only [Nat.mul_le_mul_left b hc, h₂, Nat.mul_le_mul_right R hb]
  have hn' : 0 < n := by omega
  linarith only [Nat.mul_le_mul_left a gap, h₁,
    Nat.mul_le_mul_left (a * b) hm, Nat.mul_lt_mul_of_pos_right hn hn',
    Nat.mul_pos hn' hn']

theorem main : H1 → H2 → OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1.H1 := by
  rintro ⟨a, A, ha, first⟩ ⟨b, B, hb, second⟩
  refine ⟨48 * a * b, max (max A B) (48 * a * b + 1), Nat.succ_le_of_lt (by positivity), ?_⟩
  intro n hn x y hxy hcir
  have hs : Sparse x y := ⟨hxy, hcir⟩
  change (∑ _i : Fin n, (48 * a * b + 3) * n) < ∑ i, 3 * (48 * a * b) * radii x y i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
  exact combine hb (by omega) (first n (by omega) x y hs)
    (second n (by omega) x y hs) (account hs) (moment x y)

end
end OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1_H1_R1
