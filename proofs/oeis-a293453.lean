import OMAStatements.S_oeis_a293453

namespace OMA.A293453Certificate
open OMA.S_oeis_a293453

lemma sig (n : ℕ) [NeZero n] : ∑ d ∈ n.divisors, d =
    ∏ p ∈ n.primeFactorsList.toFinset, ∑ k ∈ Finset.range (n.primeFactorsList.count p + 1), p ^ k := by
  simp [Nat.sum_divisors (NeZero.ne n), Nat.primeFactorsList_count_eq]

lemma bad {n : ℕ} (hh : ∑ d ∈ n.divisors, d < 2 * n ∨ (∑ d ∈ n.divisors, d) % 2 = 1) :
    ¬ IsZumkeller n := by
  rintro ⟨hn, S, hS, heq⟩
  rw [← Finset.sum_sdiff hS, ← heq] at hh
  have key : ∀ T : Finset ℕ, n ∈ T → n ≤ ∑ d ∈ T, d :=
    fun _ => Finset.single_le_sum_of_canonicallyOrdered (f := id)
  by_cases h : n ∈ S
  · have := key _ h; omega
  · have := key _ (Finset.mem_sdiff.2 ⟨Nat.mem_divisors_self n (by omega), h⟩); omega

lemma key (n m : ℕ) [NeZero n] (S : Finset ℕ) {Q : Prop} (hm : Q → ¬ IsZumkeller m)
    (h : (∀ d ∈ S, d ∣ n) ∧ ∑ d ∈ S, d = m ∧ ∑ d ∈ n.divisors, d = 2 * m ∧ Q) :
    IsZumkeller n ∧ ¬ IsTerm n := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hS : S ⊆ n.divisors := fun d hd => Nat.mem_divisors.2 ⟨h0 d hd, NeZero.ne n⟩
  refine ⟨⟨NeZero.pos n, S, hS, ?_⟩, fun ht => hm h3 (by simpa [h2] using ht.2)⟩
  rw [← Finset.sum_sdiff hS, h1] at h2; omega

open Classical in
lemma nx {a j : ℕ} (hc : Nat.count IsZumkeller a = j) (k : IsZumkeller a ∧ ¬ IsTerm a) (b : ℕ)
    (h : ∀ m < b, a < m → ∑ d ∈ m.divisors, d < 2 * m) (hab : a < b := by decide) :
    ¬ IsTerm (Nat.nth IsZumkeller j) ∧ Nat.count IsZumkeller b = j + 1 := by
  subst hc
  rw [Nat.nth_count k.1]
  refine ⟨k.2, ?_⟩
  induction hab with
  | refl => simp [Nat.count_succ, k.1]
  | step hab ih =>
    simp [Nat.count_succ, bad (.inl (h _ (Nat.lt_succ_self _) hab)), ih fun m _ => h m (by omega)]

lemma obstruction : ¬ IsZumkeller 343784 := by
  rintro ⟨-, S, hS, heq⟩
  have e : ∑ d ∈ Nat.divisors 343784, d = 750690 ∧ ∑ d ∈ Nat.divisors 392, d = 855 := by
    simp only [sig, Nat.primeFactorsList_ofNat]; decide
  rw [← Finset.sum_sdiff hS, ← heq, ← Finset.sum_filter_add_sum_filter_not S (877 ∣ ·)] at e
  have h2 : 877 ∣ ∑ d ∈ S.filter (877 ∣ ·), d := Finset.dvd_sum fun d hd => (Finset.mem_filter.1 hd).2
  have h3 : ∑ d ∈ S.filter (¬877 ∣ ·), d ≤ ∑ d ∈ Nat.divisors 392, d :=
    Finset.sum_le_sum_of_subset fun d hd => by
      rw [Finset.mem_filter] at hd
      exact Nat.mem_divisors.2 ⟨((by norm_num : Nat.Prime 877).coprime_iff_not_dvd.2 hd.2).symm.dvd_of_dvd_mul_right
        (Nat.dvd_of_mem_divisors (hS hd.1)), by decide⟩
  omega

end OMA.A293453Certificate

open OMA.A293453Certificate OMA.S_oeis_a293453 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a293453.main) := by
  classical
  intro h
  obtain ⟨i, hi, ht⟩ := h (Nat.count IsZumkeller 273456)
  have h1 := nx rfl (key 273456 397606 {273456, 91152, 30384, 2532, 81, 1} bad ?_) 273460 ?_
  have h2 := nx h1.2 (key 273460 318402 {273460, 27346, 13673, 2486, 1243, 121, 55, 11, 5, 2} bad ?_) 273462 ?_
  have h3 := nx h2.2 (key 273462 331776 {273462, 45577, 8043, 2681, 1149, 766, 51, 42, 3, 2} bad ?_) 273468 ?_
  have h4 := nx h3.2 (key 273468 343784 {273468, 68367, 1753, 156, 39, 1} (fun _ : True => obstruction) ?_)
    273469 fun _ _ _ => by omega
  · interval_cases i
    exacts [h1.1 (by simpa using ht), h2.1 ht, h3.1 ht, h4.1 ht]
  all_goals (try intro m _ _; interval_cases m) <;> simp only [sig, Nat.primeFactorsList_ofNat] <;> decide
