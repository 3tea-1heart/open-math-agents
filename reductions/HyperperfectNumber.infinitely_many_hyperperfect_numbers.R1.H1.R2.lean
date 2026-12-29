import OMAReductions.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1

-- Credit: @kumagi
/-! Removing higher powers in two hyperperfect families. -/
namespace OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R2

open Finset
open scoped Classical

/-- A surplus of simultaneous prime powers along unbounded cubic scales. -/
def H1 : Prop := ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
    2 * ((range (m^2)).filter Nat.Prime).card + ((range (3*m^2)).filter Nat.Prime).card <
      ((Ico (2*m^3) (3*m^3)).filter fun n => IsPrimePow n ∧
        (IsPrimePow (n^2 - (n-1)) ∨ (n % 6 = 5 ∧ IsPrimePow (2*n+3)))).card

/-- The quadratic proper-power error is bounded by counting bases alone. -/
def H2 : Prop := ∀ m : ℕ, 8 ≤ m →
    ((Ico (2*m^3) (3*m^3)).filter fun n =>
      IsPrimePow (n^2 - (n-1)) ∧ ¬ (n^2 - (n-1)).Prime).card ≤
        ((range (3*m^2)).filter Nat.Prime).card

lemma base_count (s : Finset ℕ) (f : ℕ → ℕ) (N : ℕ)
    (encode : ∀ n ∈ s, ∃ q : ℕ, q.Prime ∧ q < N ∧ ∃ k : ℕ, q^k = f n)
    (gap : ∀ x ∈ s, ∀ y ∈ s, x < y → ∀ q a b : ℕ, q.Prime →
      q^a = f x → q^b = f y → False) :
    s.card ≤ ((range N).filter Nat.Prime).card := by
  choose! g hg using encode
  refine card_le_card_of_injOn g ?_ ?_
  · intro n hn
    exact mem_filter.mpr ⟨mem_range.mpr (hg n hn).2.1, (hg n hn).1⟩
  intro x hx y hy h
  obtain ⟨px, _, a, ha⟩ := hg x hx
  obtain ⟨_, _, b, hb⟩ := hg y hy
  rw [← h] at hb
  rcases lt_trichotomy x y with lt | eq | gt
  · exact (gap x hx y hy lt _ _ _ px ha hb).elim
  · exact eq
  · exact (gap y hy x hx gt _ _ _ px hb ha).elim

lemma proper_power {n : ℕ} (h : IsPrimePow n) (hn : ¬ n.Prime) :
    ∃ q k : ℕ, q.Prime ∧ 2 ≤ k ∧ q^k = n := by
  obtain ⟨q, k, hq, hk, e⟩ := (isPrimePow_nat_iff n).mp h
  refine ⟨q, k, hq, ?_, e⟩
  by_contra! hlt
  have : k = 1 := by omega
  rw [this, pow_one] at e
  exact hn (e ▸ hq)

lemma linear_bound (m : ℕ) (f : ℕ → ℕ) (hf : StrictMono f)
    (bounds : ∀ n ∈ Ico (2*m^3) (3*m^3), f n < (m^2)^2)
    (ratio : ∀ x ∈ Ico (2*m^3) (3*m^3), ∀ y ∈ Ico (2*m^3) (3*m^3), f y < 2*f x) :
    ((Ico (2*m^3) (3*m^3)).filter fun n => IsPrimePow (f n) ∧ ¬ (f n).Prime).card ≤
      ((range (m^2)).filter Nat.Prime).card := by
  refine base_count _ f _ ?_ ?_
  · intro n hn
    obtain ⟨hn, h, hnp⟩ := mem_filter.mp hn
    obtain ⟨q, k, hq, hk, e⟩ := proper_power h hnp
    refine ⟨q, hq, (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp ?_, k, e⟩
    exact lt_of_le_of_lt (Nat.pow_le_pow_right hq.pos hk) (e.symm ▸ bounds n hn)
  intro x hx y hy hxy q a b hq ha hb
  have ab : a < b := by
    by_contra! h
    exact (hf hxy).not_ge (ha ▸ hb ▸ Nat.pow_le_pow_right hq.pos h)
  have jump : 2 * f x ≤ f y := by
    rw [← ha, ← hb, mul_comm]
    exact (Nat.mul_le_mul_left _ hq.two_le).trans
      ((pow_succ q a).ge.trans (Nat.pow_le_pow_right hq.pos ab))
  exact jump.not_gt (ratio x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)

lemma between_squares (n : ℕ) (hn : 2 ≤ n) :
    (n-1)^2 < n^2 - (n-1) ∧ n^2 - (n-1) < n^2 := by
  have hs := Nat.sub_add_cancel (show 1 ≤ n by omega)
  have ht := Nat.sub_add_cancel (show n-1 ≤ n^2 by nlinarith)
  constructor
  · nlinarith [congrArg (fun x : ℕ => x^2) hs]
  · omega

lemma odd_exponent {n q k : ℕ} (hn : 2 ≤ n) (e : q^k = n^2 - (n-1)) :
    k % 2 = 1 := by
  by_contra h
  have hs := between_squares n hn
  rw [show k = k/2*2 by omega, pow_mul] at e
  rcases le_or_gt (q^(k/2)) (n-1) with l | r
  · exact hs.1.not_ge (e ▸ Nat.pow_le_pow_left l 2)
  · have ge : n ≤ q^(k/2) := by omega
    exact hs.2.not_ge (e ▸ Nat.pow_le_pow_left ge 2)

/-- Distinct odd exponents on a common base force a factor of at least four,
but the quadratic image of this entire interval has smaller multiplicative span. -/
theorem H2_holds : H2 := by
  intro m hm
  have hm3 : 8 ≤ m^3 := hm.trans (Nat.le_self_pow (by decide) _)
  refine base_count _ (fun n => n^2 - (n-1)) _ ?_ ?_
  · intro n hn
    obtain ⟨hn, h, hnp⟩ := mem_filter.mp hn
    obtain ⟨lo, hi⟩ := mem_Ico.mp hn
    obtain ⟨q, k, hq, hk, e⟩ := proper_power h hnp
    have ho := odd_exponent (by omega : 2 ≤ n) e
    have h3 : 3 ≤ k := by omega
    refine ⟨q, hq, (Nat.pow_lt_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp ?_, k, e⟩
    apply lt_of_le_of_lt (Nat.pow_le_pow_right hq.pos h3)
    rw [e]
    have lt := Nat.pow_lt_pow_left hi (by decide : (2:ℕ) ≠ 0)
    exact ((between_squares n (by omega)).2.trans lt).trans_le (by nlinarith)
  intro x hx y hy hxy q a b hq ha hb
  obtain ⟨lx, _⟩ := mem_Ico.mp (mem_filter.mp hx).1
  obtain ⟨ly, uy⟩ := mem_Ico.mp (mem_filter.mp hy).1
  change q^a = x^2 - (x-1) at ha
  change q^b = y^2 - (y-1) at hb
  have sx := between_squares x (by omega)
  have sy := between_squares y (by omega)
  have ab : a < b := by
    by_contra! ge
    have h := Nat.pow_le_pow_right hq.pos ge
    rw [ha, hb] at h
    have := Nat.pow_le_pow_left (show x ≤ y-1 by omega) 2
    omega
  have oa := odd_exponent (by omega : 2 ≤ x) ha
  have ob := odd_exponent (by omega : 2 ≤ y) hb
  have jump : (x^2 - (x-1)) * 4 ≤ y^2 - (y-1) := by
    rw [← ha, ← hb]
    calc
      _ ≤ q^a * q^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq.two_le 2)
      _ = q^(a+2) := (pow_add q a 2).symm
      _ ≤ _ := Nat.pow_le_pow_right hq.pos (by omega)
  have bound := Nat.pow_lt_pow_left (show y < 2*(x-1) by omega) (by decide : (2:ℕ) ≠ 0)
  nlinarith

theorem main : H1 → H2 →
    OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1.H1 := by
  intro hits quad B
  obtain ⟨m, hm, many⟩ := hits (6*B+8)
  have m8 : 8 ≤ m := by omega
  have m3 := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) m
  have large : 6*m^3 + 3 < (m^2)^2 := by
    nlinarith [Nat.mul_le_mul_right (m^3) m8]
  let s := Ico (2*m^3) (3*m^3)
  let A := s.filter fun n => IsPrimePow n ∧ ¬ n.Prime
  let L := s.filter fun n => IsPrimePow (2*n+3) ∧ ¬ (2*n+3).Prime
  let Q := s.filter fun n => IsPrimePow (n^2 - (n-1)) ∧ ¬ (n^2 - (n-1)).Prime
  let T := s.filter fun n => IsPrimePow n ∧
    (IsPrimePow (n^2 - (n-1)) ∨ (n % 6 = 5 ∧ IsPrimePow (2*n+3)))
  have hA : A.card ≤ ((range (m^2)).filter Nat.Prime).card := by
    apply linear_bound m (fun n => n) (fun _ _ h => h)
    · intro n hn
      obtain ⟨_, hi⟩ := mem_Ico.mp hn
      omega
    · intro x hx y hy
      obtain ⟨lo, _⟩ := mem_Ico.mp hx
      obtain ⟨_, hi⟩ := mem_Ico.mp hy
      omega
  have hL : L.card ≤ ((range (m^2)).filter Nat.Prime).card := by
    apply linear_bound m (fun n => 2*n+3) (by intro x y h; change 2*x+3 < 2*y+3; omega)
    · intro n hn
      obtain ⟨_, hi⟩ := mem_Ico.mp hn
      omega
    · intro x hx y hy
      obtain ⟨lo, _⟩ := mem_Ico.mp hx
      obtain ⟨_, hi⟩ := mem_Ico.mp hy
      omega
  have hQ : Q.card ≤ ((range (3*m^2)).filter Nat.Prime).card := quad m m8
  have small : (A ∪ L ∪ Q).card < T.card := by
    apply lt_of_le_of_lt (card_union_le _ _)
    apply lt_of_le_of_lt (Nat.add_le_add (card_union_le A L) hQ)
    apply lt_of_le_of_lt _ many
    rw [two_mul]
    exact Nat.add_le_add (Nat.add_le_add hA hL) le_rfl
  obtain ⟨n, hn, clean⟩ := not_subset.mp (fun h => small.not_ge (card_le_card h))
  obtain ⟨hs, hp, alt⟩ := mem_filter.mp hn
  have low := (mem_Ico.mp hs).1
  have pn : n.Prime := by
    by_contra h
    exact clean (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hs, hp, h⟩)))
  rcases alt with hq | ⟨mod6, hl⟩
  · right
    refine ⟨n, 1, by omega, le_rfl, by omega, pn, ?_⟩
    change (n^2 - (n-1)).Prime
    by_contra h
    exact clean (mem_union_right _ (mem_filter.mpr ⟨hs, hq, h⟩))
  · left
    refine ⟨n/6, by omega, ?_, ?_⟩
    · rwa [show 6*(n/6)+5 = n by omega]
    · rw [show 12*(n/6)+13 = 2*n+3 by omega]
      by_contra h
      exact clean (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hs, hl, h⟩)))

end OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R2
