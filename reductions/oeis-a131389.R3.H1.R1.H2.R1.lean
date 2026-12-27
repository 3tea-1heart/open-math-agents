import OMAReductions.R_oeis_a131389_R3_H1_R1

-- Reduction oeis-a131389.R3.H1.R1.H2.R1 of step oeis-a131389.R3.H1.R1.H2
-- Credit: @czm111111
-- Source: https://oeis.org/A131389 and https://oeis.org/A131388 (Clark Kimberling)
-- Parent inverse sum: @Zihanbubu, https://github.com/lefttosolve2/open-math-agents/pull/386799
-- Visit history and injectivity from @bjquinn's R3, crediting @jh005479-sudo.

/-!
# From subsequence lengths to inverse moments for Rule 1

Fix a positive stride m. Connect a visit to the earlier visit m below it
if there is one. The resulting chains increase by m in chronological order.
A subsequence with all rises smaller than m meets each chain at most once.
The first vertex of a chain either has value at most m+1 or contributes
to the parent's count of fresh downward destinations.

The two hypotheses concern only the order of positions in one prefix
per scale. H1 allows rises of order r^(3/4) but asks for positive density.
H2 allows a loss of a factor of order r^(1/4) in length but forbids rises.
Use H2 only for the shortest strides, absorbing that loss by their number.
No assumption is made on the distribution of jump magnitudes.
-/

namespace OMA.R_oeis_a131389_R3_H1_R1_H2_R1

open OMA.S_oeis_a131389 KimberlingWalk Finset

/-- A dense subsequence with limited rises, not necessarily consecutive. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ r : ℕ, ∃ S : Finset ℕ, S ⊆ range (r^2-2) ∧
    r^2 ≤ C * (S.card+1) ∧
    ∀ i ∈ S, ∀ j ∈ S, i < j →
      (state j).1.headD 0 ≤ (state i).1.headD 0 + (↑(r / (r.sqrt.sqrt+1)) : ℤ)

/-- A strictly decreasing subsequence, with a weaker size requirement. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ r : ℕ, ∃ S : Finset ℕ, S ⊆ range (r^2-2) ∧
    r^2 ≤ C * (r.sqrt.sqrt+1) * (S.card+1) ∧
    ∀ i ∈ S, ∀ j ∈ S, i < j → (state j).1.headD 0 < (state i).1.headD 0

/-- Descend until the first missing predecessor. Every intermediate
site in that residue class has been visited by the starting time. -/
lemma chain_root (v : ℕ → ℤ) (m : ℤ) (hm : 0 < m) (i : ℕ) :
    ∃ j ≤ i, (∀ k ≤ j, v k ≠ v j - m) ∧ v j ≤ v i ∧ m ∣ v i - v j ∧
      ∀ z : ℤ, v j ≤ z → z ≤ v i → m ∣ z - v j → ∃ k ≤ i, v k = z := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : ∃ k ≤ i, v k = v i - m
    · obtain ⟨k,hki,hk⟩ := h
      have lt : k < i := lt_of_le_of_ne hki (by rintro rfl; omega)
      obtain ⟨j,hj,free,le,dvd,full⟩ := ih k lt
      have step : m ∣ v i - v j := by
        rw [show v i - v j = v k - v j + m by omega]
        exact dvd_add dvd (dvd_refl _)
      refine ⟨j, hj.trans hki, free, by omega, step, ?_⟩
      intro z hz hzi zd
      rcases hzi.eq_or_lt with he | hl
      · exact ⟨i, le_rfl, he.symm⟩
      have d : m ∣ v i - z := by
        rw [show v i - z = v i - v j - (z - v j) by omega]
        exact dvd_sub step zd
      have := Int.le_of_dvd (sub_pos.mpr hl) d
      obtain ⟨u,hu,eu⟩ := full z hz (by omega) zd
      exact ⟨u,hu.trans hki,eu⟩
    · push Not at h
      refine ⟨i,le_rfl,h,le_rfl,by simp,?_⟩
      intro z lo hi _
      exact ⟨i,le_rfl,le_antisymm lo hi⟩

/-- A chain contributes at most one time from the chosen subsequence. -/
lemma width (a : ℕ) (m : ℤ) (hm : 0 < m) (S : Finset ℕ) (hs : S ⊆ range a)
    (h : ∀ i ∈ S, ∀ j ∈ S, i < j →
        (state j).1.headD 0 < (state i).1.headD 0 + m) :
    S.card ≤ ((range a).filter fun i => 1 < (state i).1.headD 0 - m ∧
      (state i).1.headD 0 - m ∉ (state i).1).card + (m.toNat+1) := by
  let v : ℕ → ℤ := fun i => (state i).1.headD 0
  let E := (range a).filter fun i => 1 < v i - m ∧ v i - m ∉ (state i).1
  let L := (range a).filter fun i => v i ≤ m + 1
  have vinj : Function.Injective v := distinct_visits
  have small : L.card ≤ m.toNat+1 := by
    have b : L.card ≤ (Icc (1:ℤ) (m+1)).card := by
      refine card_le_card_of_injOn v ?_ vinj.injOn
      intro i hi
      exact mem_Icc.mpr ⟨show (1:ℤ) ≤ v i from positive_visits i,(mem_filter.mp hi).2⟩
    rw [Int.card_Icc] at b
    omega
  choose f fle free lo step full using chain_root v m hm
  have different : ∀ i ∈ S, ∀ j ∈ S, i < j → f i ≠ f j := by
    intro i hi j hj ij eq
    have dij : m ∣ v j - v i := by
      have t := step i
      rw [eq] at t
      rw [show v j - v i = v j - v (f j) - (v i - v (f j)) by omega]
      exact dvd_sub (step j) t
    have lt : v j < v i + m := h i hi j hj ij
    have le : v j ≤ v i := by
      by_contra! hh
      have := Int.le_of_dvd (sub_pos.mpr hh) dij
      omega
    have lb := lo j
    have dj := step j
    rw [← eq] at lb dj
    obtain ⟨k,hk,ek⟩ := full i (v j) lb le dj
    have := vinj ek
    omega
  have b : S.card ≤ (E ∪ L).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      have lt : f i ∈ range a := mem_range.mpr (lt_of_le_of_lt (fle i) (mem_range.mp (hs hi)))
      by_cases hlow : v (f i) ≤ m+1
      · exact mem_union_right _ (mem_filter.mpr ⟨lt,hlow⟩)
      apply mem_union_left
      refine mem_filter.mpr ⟨lt, by omega, ?_⟩
      intro seen
      obtain ⟨k,hk,ek⟩ := (history (f i) _).1.mp seen
      exact free i k hk ek
    · intro i hi j hj eq
      rcases lt_trichotomy i j with ij|ij|ij
      · exact (different i hi j hj ij eq).elim
      · exact ij
      · exact (different j hj i hi ij eq.symm).elim
  exact b.trans ((card_union_le E L).trans (Nat.add_le_add_left small _))

/-- If S is charged at cost at most t+1, the loss d in size is
harmless whenever d*t ≤ r. The extra square covers very small r. -/
lemma reciprocal {r t d e s C : ℕ} (hd : 1 ≤ d) (ht : d*t ≤ r)
    (hsize : r^2 ≤ C*d*(s+1)) (h : s ≤ e+(t+1)) :
    r^2 / (e+1) ≤ ((2*C)^2 + 4*C)*d := by
  apply Nat.div_le_of_le_mul
  by_cases small : r ≤ 2*C
  · calc
      r^2 ≤ (2*C)^2 := Nat.pow_le_pow_left small _
      _ ≤ ((2*C)^2 + 4*C)*d := le_trans (by omega : (2*C)^2 ≤ (2*C)^2 + 4*C)
        (Nat.le_mul_of_pos_right _ hd)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have b : r^2 ≤ 2*C*d*(e+1) + C*r := by
    calc
      _ ≤ C*d*(s+1) := hsize
      _ ≤ C*d*(2*(e+1)+t) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*C*d*(e+1) + C*(d*t) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
  have cmp : 2*C*r ≤ r^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have result : r^2 ≤ 4*C*d*(e+1) := by nlinarith only [b, cmp]
  calc
    _ ≤ 4*C*d*(e+1) := result
    _ = (e+1)*(4*C*d) := mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

lemma sum_weights (r d B : ℕ) :
    (∑ m ∈ Icc (1:ℤ) (↑r),
       if m.toNat ≤ r/d then B*d else B) ≤ (2*B)*r := by
  let I := Icc (1:ℤ) (↑r)
  let J := I.filter fun m => m.toNat ≤ r/d
  have sub : J ⊆ Icc (1:ℤ) ((r/d : ℕ) : ℤ) := by
    intro m hm
    obtain ⟨hi,hw⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by omega⟩
  have small : J.card*d ≤ r := by
    have bound := card_le_card sub
    simp only [Int.card_Icc,add_sub_cancel_right,Int.toNat_natCast] at bound
    exact le_trans (Nat.mul_le_mul_right d bound) (Nat.div_mul_le_self r d)
  have ic : I.card = r := by dsimp [I]; rw [Int.card_Icc]; omega
  calc
    _ ≤ ∑ m ∈ I, ((if m.toNat ≤ r/d then B*d else 0) + B) := by
      exact sum_le_sum fun m _ => by split <;> omega
    _ = J.card*(B*d) + I.card*B := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    _ = B*(J.card*d) + B*r := by rw [ic]; ring
    _ ≤ B*r + B*r := Nat.add_le_add_right (Nat.mul_le_mul_left B small) _
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_oeis_a131389_R3_H1_R1.H2 := by
  rintro ⟨C,hC⟩ ⟨D,hD⟩
  let K := max C D
  let B := (2*K)^2 + 4*K
  refine ⟨2*B, ?_⟩
  intro a r hr ha
  let n := r.toNat
  let d := n.sqrt.sqrt+1
  have sub : range (n^2-2) ⊆ range a := by
    apply range_mono
    have rcast : (↑n : ℤ) = r := by dsimp [n]; omega
    have h : n*n ≤ a+2 := by
      have : (↑n:ℤ)*↑n ≤ ↑a + 2 := by rw [rcast]; exact ha
      exact_mod_cast this
    rw [sq]
    omega
  have z : (↑n : ℤ) = r := by dsimp [n]; omega
  have weights := sum_weights n d B
  rw [z] at weights
  refine le_trans (sum_le_sum ?_) weights
  intro m hm
  obtain ⟨hm0,hmr⟩ := mem_Icc.mp hm
  have hm' : 0 < m := by omega
  split
  next small =>
    obtain ⟨S,hs,size,anti⟩ := hD n
    have hw := width a m hm' S (hs.trans sub) (fun i hi j hj ij => by
      have := anti i hi j hj ij
      omega)
    have cost : d*m.toNat ≤ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (by dsimp [d]; omega)).mp small
    have size' : n^2 ≤ K*d*(S.card+1) :=
      size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right C D)))
    exact reciprocal (by dsimp [d]; omega) cost size' hw
  next large =>
    obtain ⟨S,hs,size,near⟩ := hC n
    have mlarge : (↑(n/d) : ℤ) < m := by omega
    have hw := width a m hm' S (hs.trans sub) (fun i hi j hj ij => by
      have hh := near i hi j hj ij
      exact lt_of_le_of_lt hh (add_lt_add_right mlarge _))
    have cost : 1*m.toNat ≤ n := by omega
    have size' : n^2 ≤ K*1*(S.card+1) := by
      rw [mul_one]
      exact size.trans (Nat.mul_le_mul_right _ (le_max_left C D))
    simpa only [mul_one] using reciprocal (by decide : 1 ≤ (1:ℕ)) cost size' hw

end OMA.R_oeis_a131389_R3_H1_R1_H2_R1
