import OMAReductions.R_oeis_a104169_R1

-- Step oeis-a104169.R1.H1
-- Credit: @PythonProgrammer77

/-!
# Small odd Smith numbers relative to their factor count

Source: Shyam Sunder Gupta, OEIS A104169.
For k prime factors counted with multiplicity, an odd Smith number m
satisfies m ≥ 3^k. We classify the candidates below (65/9)3^k
for every k ≥ 4. In particular (65/9)3^k is a sharp lower bound when
k is 2 modulo 3. The finite record question follows as a corollary.

The argument deletes every factor three from the factor list. Four
remaining factors already cost too much in the product. With two or
three remaining factors the sum must be a multiple of three, and
the product upper bound forces the sum to be 12 or 15 respectively.
-/

namespace OMA.P_oeis_a104169_R1_H1

open OMA.S_oeis_a104169

private theorem sums (L : List ℕ) :
    L.sum ≡ (L.map digitSum).sum [MOD 9] := by
  induction L with
  | nil => exact Nat.ModEq.refl 0
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.modEq_nine_digits_sum p).add ih

private theorem separate (L : List ℕ)
    (hp : ∀ p ∈ L, Nat.Prime p ∧ p ≠ 2) :
    ∃ (a : ℕ) (R : List ℕ), L.length = a+R.length ∧
    L.prod = 3^a*R.prod ∧ L.sum = 3*a+R.sum ∧
    ∀ p ∈ R, 5 ≤ p ∧ p%2 = 1 ∧ ¬3 ∣ p := by
  induction L with
  | nil => exact ⟨0,[],by decide,by decide,by decide,by simp⟩
  | cons p l ih =>
    obtain ⟨a,R,hlen,hprod,hsum,hR⟩ := ih (fun q h => hp q (List.mem_cons_of_mem _ h))
    by_cases e : p = 3
    · subst p
      refine ⟨a+1,R,?_,?_,?_,hR⟩
      · rw [List.length_cons, hlen]; omega
      · rw [List.prod_cons,hprod,pow_succ]; ring
      · rw [List.sum_cons,hsum]; omega
    · obtain ⟨pr,h2⟩ := hp p (by simp)
      have h5 : 5 ≤ p := by
        have := pr.two_le
        have h4 : p ≠ 4 := by intro h; subst p; exact (by decide : ¬ Nat.Prime 4) pr
        omega
      have h3 : ¬ 3 ∣ p := by
        intro h
        rcases (Nat.dvd_prime pr).mp h with h1|h1 <;> omega
      refine ⟨a,p::R,?_,?_,?_,?_⟩
      · simp only [List.length_cons,hlen]; omega
      · simp only [List.prod_cons,hprod]; ring
      · simp only [List.sum_cons,hsum]; omega
      · intro q h
        rcases List.mem_cons.mp h with rfl|h
        · exact ⟨h5,Nat.odd_iff.mp (pr.odd_of_ne_two h2),h3⟩
        exact hR q h

private theorem cost (t : ℕ) (ht : 4 ≤ t) : 65 * 3^t ≤ 9 * 5^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ,pow_succ]
    omega

private theorem three {a m m' : ℕ} (ha : 1 ≤ a) (h : m = 3^a * m' ) :
    3 ∣ m := by
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : a ≠ 0)) _

private theorem nine {a m m' : ℕ} (ha : 2 ≤ a) (h : m = 3^a * m') :
    9 ∣ m := by
  rw [h]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 3 ha) _

private theorem product_bound {p q : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q) :
    5*(p+q) ≤ p*q+25 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hq
  nlinarith

private theorem triple_bound {p q r : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q) (hr : 5 ≤ r) :
    25*(p+q+r) ≤ p*(q*r)+250 := by
  have h := product_bound hp hq
  have hh := Nat.mul_le_mul_right r h
  have h1 := product_bound hp hr
  have h2 := product_bound hq hr
  nlinarith

private theorem structure_bound {m k a : ℕ} {R : List ℕ}
    (hk : 4 ≤ k) (hl : k = a+R.length) (hm : m = 3^a*R.prod)
    (hs : m%9 = (3*a+R.sum)%9) (hp : ∀ p ∈ R, 5 ≤ p ∧ p%2 = 1 ∧ ¬3 ∣ p)
    (h : 9*m < 65*3^k) :
    (k%3 = 0 ∧ m = 3^k) ∨
    (k%3 = 1 ∧ (9*m = 35*3^k ∨ 27*m = 125*3^k)) := by
  have hR : 9*R.prod < 65*3^R.length := by
    rw [hm,hl,pow_add] at h
    apply Nat.lt_of_mul_lt_mul_left (a:=3^a)
    convert h using 1 <;> ring
  have hlen : R.length < 4 := by
    by_contra! hle
    have h5 := List.pow_card_le_prod R 5 (fun p h => (hp p h).1)
    exact (not_le.mpr hR) ((cost _ hle).trans (Nat.mul_le_mul_left 9 h5))
  have h3 := three (a:=a) (by omega) hm
  have h9 := fun (ha : 2 ≤ a) => nine ha hm
  match R with
  | [] =>
    simp only [List.length_nil, List.prod_nil, List.sum_nil, Nat.add_zero, Nat.mul_one] at hl hm hs
    have := h9 (by omega)
    left
    exact ⟨by omega,by rw [hl,hm]⟩
  | [p] =>
    have := (hp p (by simp)).2.2
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hs
    omega
  | [p,q] =>
    have hp5 := (hp p (by simp)).1
    have hq5 := (hp q (by simp)).1
    have h6 := (hp p (by simp)).2
    have h7 := (hp q (by simp)).2
    norm_num [List.prod_cons] at hR
    simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hl hs
    have := h9 (by omega)
    have hlb := product_bound hp5 hq5
    have e : (p = 5 ∧ q = 7) ∨ (p = 7 ∧ q = 5) := by omega
    right
    refine ⟨by omega,Or.inl ?_⟩
    rw [hl,hm,pow_add]
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num <;> ring
  | [p,q,r] =>
    have hp5 := (hp p (by simp)).1
    have hq5 := (hp q (by simp)).1
    have hr5 := (hp r (by simp)).1
    norm_num [List.prod_cons] at hR
    simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hl hs
    have hlb := triple_bound hp5 hq5 hr5
    have e : p = 5 ∧ q = 5 ∧ r = 5 := by omega
    right
    refine ⟨?_,Or.inr ?_⟩
    · by_cases ha : 2 ≤ a
      · have := h9 ha
        omega
      omega
    rw [hl,hm,pow_add]
    obtain ⟨rfl,rfl,rfl⟩ := e
    norm_num
    ring
  | _::_::_::_::_ =>
    simp only [List.length_cons] at hlen
    omega

/-- Only three shapes can occur below the threshold. -/
theorem classify {m k : ℕ} (ho : Odd m) (hS : IsSmith m)
    (he : m.primeFactorsList.length = k) (hk : 4 ≤ k)
    (h : 9*m < 65*3^k) :
    (k%3 = 0 ∧ m = 3^k) ∨
    (k%3 = 1 ∧ (9*m = 35*3^k ∨ 27*m = 125*3^k)) := by
  have hp : ∀ p ∈ m.primeFactorsList, p.Prime ∧ p ≠ 2 := by
    intro p hmem
    refine ⟨Nat.prime_of_mem_primeFactorsList hmem,?_⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr ho)
      (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactorsList hmem))
  obtain ⟨a,R,hl,hm,hs,hp'⟩ := separate _ hp
  have hm0 := hS.1
  rw [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at hm
  have hsum : m ≡ m.primeFactorsList.sum [MOD 9] := by
    have hd : m ≡ digitSum m [MOD 9] := Nat.modEq_nine_digits_sum m
    rw [hS.2.2] at hd
    exact hd.trans (sums _).symm
  rw [hs] at hsum
  exact structure_bound hk (he.symm.trans hl) hm hsum hp' h

/-- The constant 65 in this inequality cannot be increased. -/
theorem two_mod_three {m k : ℕ} (ho : Odd m) (hS : IsSmith m)
    (he : m.primeFactorsList.length = k) (hk : 4 ≤ k) (hr : k%3 = 2) :
    65*3^k ≤ 9*m := by
  by_contra! h
  rcases classify ho hS he hk h with ha|ha <;> omega

theorem equality_example : Odd 1755 ∧ IsSmith 1755 ∧
    Nat.primeFactorsList 1755 = [3,3,3,5,13] ∧ 65*3^5 = 9*1755 := by
  unfold IsSmith digitSum
  decide +kernel

private lemma exclude : ¬IsSmith 315 ∧ ¬IsSmith 375 := by
  unfold IsSmith
  decide +kernel

/-- The initial range extends to every odd Smith number below 585. -/
theorem initial {m : ℕ} (ho : Odd m) (hm : m < 585) (h : IsSmith m) :
    m.primeFactorsList.length ≤ 3 := by
  let k := m.primeFactorsList.length
  change k ≤ 3
  by_contra! ht
  have hk : 4 ≤ k := by omega
  have hmin : 81 ≤ 3^k := Nat.pow_le_pow_right (by decide : 0 < 3) hk
  have hmax : k ≤ 5 := by
    have hpow : 3^k ≤ m := OMA.R_oeis_a104169_R1.three_pow_le m ho
    by_contra! e
    have : 729 ≤ 3^k := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 6 ≤ k)
    omega
  have hh := classify ho h (show m.primeFactorsList.length = k from rfl) hk (by omega)
  obtain ⟨_,he⟩ | ⟨e,he⟩ := hh
  · omega
  · rw [show k = 4 by omega] at he
    have : m = 315 ∨ m = 375 := by omega
    rcases this with rfl|rfl
    · exact exclude.1 h
    · exact exclude.2 h


set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
private theorem four_window : ∀ m : Fin 825, 585 ≤ m.val → Odd m.val →
    IsSmith m.val → m.val.primeFactorsList.length ≠ 4 := by
  unfold IsSmith
  decide +kernel

/-- Least odd Smith numbers for four, five and six factors. -/
theorem first_three :
    (Odd 825 ∧ IsSmith 825 ∧ (825:ℕ).primeFactorsList.length = 4) ∧
    (Odd 1755 ∧ IsSmith 1755 ∧ (1755:ℕ).primeFactorsList.length = 5) ∧
    (Odd 729 ∧ IsSmith 729 ∧ (729:ℕ).primeFactorsList.length = 6) ∧
    ∀ m : ℕ, Odd m → IsSmith m →
      (m.primeFactorsList.length = 4 → 825 ≤ m) ∧
      (m.primeFactorsList.length = 5 → 1755 ≤ m) ∧
      (6 ≤ m.primeFactorsList.length → 729 ≤ m) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold IsSmith; decide +kernel
  · unfold IsSmith; decide +kernel
  · unfold IsSmith; decide +kernel
  intro m ho hS
  refine ⟨?_,?_,?_⟩
  · intro hk
    by_contra! hm
    by_cases hl : m < 585
    · have := initial ho hl hS
      omega
    exact four_window ⟨m,hm⟩ (by change 585 ≤ m; omega) ho hS hk
  · intro hk
    have := two_mod_three ho hS hk (by decide) (by decide)
    omega
  · intro hk
    have ht : 729 ≤ 3^m.primeFactorsList.length :=
      Nat.pow_le_pow_right (by decide : 0 < 3) hk
    exact ht.trans (OMA.R_oeis_a104169_R1.three_pow_le m ho)

/-- Sharp for this version without fixing a factor count. -/
theorem below_729 {m : ℕ} (ho : Odd m) (hm : m < 729) (h : IsSmith m) :
    m.primeFactorsList.length ≤ 3 := by
  obtain ⟨h4,h5,h6⟩ := first_three.2.2.2 m ho h
  by_cases h : m.primeFactorsList.length = 4
  · have := h4 h; omega
  by_cases h' : m.primeFactorsList.length = 5
  · have := h5 h'; omega
  by_contra! hl
  have := h6 (by omega)
  omega

end OMA.P_oeis_a104169_R1_H1

theorem OMA.solution : OMA.R_oeis_a104169_R1.H1 := by
  intro m ho hm h
  exact OMA.P_oeis_a104169_R1_H1.below_729 ho (by omega) h
