import OMAReductions.R_oeis_a239546_R2_H3_R1
import Mathlib

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A239546
-- Source: https://oeis.org/A271816
-- Parity argument adapted from square_of_odd_sigma (via LTS Wiki).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58577f57f2b36f82cb120daa793cfbc9f2bb6d0c/reductions/oeis-a325639.R1.lean

/-!
Odd deficient squares with at least nine distinct prime divisors.

We establish an exact lower bound for these squares, and exclude
deficient-perfect numbers of this type through 10^24. Enumerate the
prime powers of the square root in increasing order of the primes.
For a partial root a we track b = σ(a²), the smallest allowed next
prime l, and the number k of further distinct primes still needed.
Discard a branch once b ≥ 2a² or a·l^k exceeds the root bound.
The two fuel limits may only cause a check to fail.
-/

namespace OMA.DeficientSquares
open Finset ArithmeticFunction
open scoped sigma

def limit : ℕ := 1000000000000
def first : ℕ := 148704918635

def Accept (r s : ℕ) : Prop :=
  first ≤ r ∧ r^2 % (2*r^2-s) ≠ 0 ∧
  (r = first ∨ 155958817105 ≤ r)

def passes (r s : ℕ) : Bool :=
  decide (first ≤ r ∧ r^2 % (2*r^2-s) ≠ 0 ∧ (r = first ∨ 155958817105 ≤ r))

def geom (p e : ℕ) := (p^(2*e+1)-1)/(p-1)

def powers (f : ℕ → Bool) (a p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | u+1, i => if limit < a*p^i then true else f i && powers f a p u (i+1)

def jump (l : ℕ) : ℕ :=
  if l < 400 then (0xc8e47238dc6e371b8dc6e371b85c2e170b85c2dfeff7fbfdeef77bbddeef775badd6eb75badbedf6fb7dbedf6fb7d9ecf67b3d9ecf61b0d86c35daed6eb75badd6eb75badd6eb751a8d46a351a8d2e974ba5d2e974ba5d2e974ba5d2e973d9ecf67b399ccde6f379bcce673399cce673399cce673399cce672592c964b2592c964b2592c6e37198cc6633158ac562b158ac3e1f0d86c361b0d86c1e0f0783c1e0f0180c06030180bedf6fb7dbedf6fb7dbedf6f178bbddeef77bbddee974ba5d2e572b8dc6e371b7dbedf6fb7dbedf6fb7dbedf6fb4da6d369b4da6d369b4da6d369b1d8ec562b158ac160afd7ebf5fafd7ebf5fafd7eb55aacd66b359acd66ad56ab55aad56a9d4ea753a8d46a351a8d469d4ea753a9d4ea5d2e954aa552a954aa552a954aa2d168944a25128944a0d0683419fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe71389c4e26d369acd66b3599cce6532994ca6130984c26130984c2592c964b2592c94ca6532993c9e4f2793c9e492491c8e472390c86432190c863d1e8ec763b1d8ec76351a8d46a351a8bc5e2f178ac5629148a45225128944a251287c3e1d0e8743a1d0e85c2e170b84c261108844220d0682c160b0581c0e050280c0402 >>> (9*l)) % 512 else l+1

def scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | u+1, a, b, l, k =>
    if 2*a^2 ≤ b ∨ limit < a*l^k then true else
      (if k = 0 then passes a b else true) &&
      (if limit < a*l then true else
        scan u a b (jump l) k &&
        powers (fun e => scan u (a*l^e) (b*geom l e) (jump l) (k-1))
            (a*(jump l)^(k-1)) l 28 1
        )

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checked : scan 89 1 1 3 9 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma jumps : ∀ i : Fin 400, i.val < jump i.val ∧
    ∀ t : Fin (jump i.val - i.val - 1), ¬(i.val+t.val+1).Prime := by decide +kernel

lemma jump_gt (l : ℕ) : l < jump l := by
  by_cases h : l < 400
  · exact (jumps ⟨l,h⟩).1
  simp [jump,h]

lemma jump_le {p l : ℕ} (hp : Nat.Prime p) (h : l < p) : jump l ≤ p := by
  by_cases hl : l < 400
  · by_contra! h₁
    have hb : p-l-1 < jump l-l-1 := by omega
    have h₂ : ¬(l+(p-l-1)+1).Prime := (jumps ⟨l,hl⟩).2 ⟨_,hb⟩
    apply h₂
    rwa [show l+(p-l-1)+1 = p by omega]
  simp [jump,hl]
  omega

lemma geom_eq {p : ℕ} (hp : 1 < p) (e : ℕ) :
    geom p e = ∑ i ∈ range (2*e+1), p^i := by
  have h := geom_sum_mul_add (p-1) (2*e+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
  rw [geom, ← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega : 0 < p-1)]

lemma geom_ge {p : ℕ} (hp : 1 < p) (e : ℕ) :
    (p^e)^2 ≤ geom p e := by
  rw [geom_eq hp, ← pow_mul, mul_comm e 2]
  exact single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega : 2*e < 2*e+1))

lemma powers_ok {f : ℕ → Bool} {a l u i e : ℕ}
    (test : powers f a l u i = true) (hl : 1 < l) (hle : i ≤ e)
    (hbound : a*l^e ≤ limit) : f e = true := by
  induction u generalizing i with
  | zero => simp [powers] at test
  | succ u ih =>
    have hn := Nat.le_trans (Nat.mul_le_mul_left a
      (Nat.pow_le_pow_right (by omega : 0 < l) hle)) hbound
    rw [powers, if_neg (not_lt.mpr hn), Bool.and_eq_true] at test
    by_cases he : i = e
    · exact he ▸ test.1
    · exact ih test.2 (by omega)

def root (S : Finset ℕ) (e : ℕ → ℕ) := ∏ p ∈ S, p^e p
def total (S : Finset ℕ) (e : ℕ → ℕ) := ∏ p ∈ S, geom p (e p)

lemma lower {l k : ℕ} {S : Finset ℕ} {e : ℕ → ℕ}
    (hl : 1 < l) (hk : k ≤ S.card)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ l ≤ p ∧ 1 ≤ e p) :
    l^k ≤ root S e := by
  refine (Nat.pow_le_pow_right (by omega : 0 < l) hk).trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod' fun p h =>
    (hS p h).2.1.trans (Nat.le_self_pow (by have := (hS p h).2.2; omega) p)

lemma scan_ok {u a b l k r s : ℕ} {S : Finset ℕ} {e : ℕ → ℕ}
    (test : scan u a b l k = true) (hl : 1 < l) (hk : k ≤ S.card)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ l ≤ p ∧ 1 ≤ e p)
    (hr : r = a * root S e) (hs : s = b * total S e)
    (hrb : r ≤ limit) (hsb : s < 2*r^2) : Accept r s := by
  induction u generalizing S a b l k with
  | zero => simp [scan] at test
  | succ u ih =>
    have hlb := (Nat.mul_le_mul_left a (lower hl hk hS)).trans (hr.symm.le.trans hrb)
    have hsmall : b < 2*a^2 := by
      by_contra! he
      have ge : root S e ^ 2 ≤ total S e := by
        rw [root, ← Finset.prod_pow]
        exact Finset.prod_le_prod' fun p h => geom_ge (hS p h).1.one_lt _
      apply (not_le_of_gt hsb)
      rw [hr, hs, mul_pow, ← mul_assoc]
      exact Nat.mul_le_mul he ge
    rw [scan, if_neg (by omega : ¬ (2*a^2 ≤ b ∨ limit < a*l^k)), Bool.and_eq_true] at test
    rcases S.eq_empty_or_nonempty with h0|hne
    · subst S
      simp only [card_empty, Nat.le_zero] at hk
      simp only [root, total, prod_empty, mul_one] at hr hs
      have h := test.1
      rw [if_pos hk, passes, decide_eq_true_eq] at h
      rw [hr,hs]
      exact h
    have hlow : a*l ≤ limit := by
      have hh := lower (k := 1) hl (Finset.card_pos.mpr hne) hS
      rw [pow_one] at hh
      exact (Nat.mul_le_mul_left a hh).trans (hr.symm.le.trans hrb)
    have go := test.2
    rw [if_neg (not_lt.mpr hlow), Bool.and_eq_true] at go
    have hn := jump_gt l
    by_cases hmem : l ∈ S
    · have he := (hS l hmem).2.2
      have hk' : k-1 ≤ (S.erase l).card := by have := card_erase_add_one hmem; omega
      have hS' : ∀ p ∈ S.erase l, Nat.Prime p ∧ jump l ≤ p ∧ 1 ≤ e p := by
        intro p h
        obtain ⟨hne',hm⟩ := mem_erase.mp h
        obtain ⟨hp,hpl,hpe⟩ := hS p hm
        exact ⟨hp, jump_le hp (by omega), hpe⟩
      have hr' : r = a * l^e l * root (S.erase l) e := by
        rw [hr, mul_assoc, root, root, ← mul_prod_erase S (fun p => p^e p) hmem]
      have hs' : s = b * geom l (e l) * total (S.erase l) e := by
        rw [hs, mul_assoc, total, total, ← mul_prod_erase S (fun p => geom p (e p)) hmem]
      have hb : a * (jump l)^(k-1) * l^e l ≤ limit := by
        rw [mul_right_comm]
        exact (Nat.mul_le_mul_left _ (lower (by omega) hk' hS')).trans (hr'.symm.le.trans hrb)
      have hpowers := powers_ok go.2 hl he hb
      exact ih hpowers (by omega) hk' hS' hr' hs'
    · refine ih go.1 (by omega) hk ?_ hr hs
      intro p h
      obtain ⟨hp,hpl,hpe⟩ := hS p h
      have hne' : p ≠ l := by rintro rfl; contradiction
      exact ⟨hp, jump_le hp (by omega), hpe⟩

/-- An odd number with odd divisor sum is a square. We retain the
factorization of the square root for the search. -/
lemma root_data {n : ℕ} (hn : Odd n) (hσ : Odd (σ 1 n)) :
    ∃ e : ℕ → ℕ, (∀ p ∈ n.primeFactors, Nat.Prime p ∧ 3 ≤ p ∧ 1 ≤ e p) ∧
      n = (root n.primeFactors e)^2 ∧ σ 1 n = total n.primeFactors e := by
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp hn; omega
  rw [sigma_one_apply] at hσ
  have hc := (Finset.odd_sum_iff_odd_card_odd (s := n.divisors) id).mp hσ
  simp only [id_eq] at hc
  rw [Finset.filter_true_of_mem (fun d hd => hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd)),
    Nat.card_divisors hn0] at hc
  let e := fun p => n.factorization p / 2
  have eq (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p = 2 * e p := by
    have ho := Nat.odd_iff.mp (hc.of_dvd_nat
      (Finset.dvd_prod_of_mem (fun p => n.factorization p + 1) hp))
    unfold e
    omega
  refine ⟨e, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    have := Nat.odd_iff.mp (hn.of_dvd_nat hdiv)
    have := hpr.two_le
    have := hpr.factorization_pos_of_dvd hn0 hdiv
    have := eq p hp
    exact ⟨hpr, by omega, by omega⟩
  · refine (Nat.prod_primeFactors_pow_factorization hn0).trans ?_
    rw [root, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    rw [eq p hp, ← pow_mul, mul_comm (e p) 2]
  · rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0, total]
    apply Finset.prod_congr rfl
    intro p hp
    rw [eq p hp, geom_eq (Nat.prime_of_mem_primeFactors hp).one_lt]
    simp only [mul_one]

def Family : Set ℕ :=
  {n | Odd n ∧ Odd (σ 1 n) ∧ σ 1 n < 2*n ∧ 9 ≤ n.primeFactors.card}

theorem bounded {n : ℕ} (hn : n ∈ Family) (hi : n ≤ 10^24) :
    first^2 ≤ n ∧ n % (2*n - σ 1 n) ≠ 0 ∧
      (n = first^2 ∨ 155958817105^2 ≤ n) := by
  obtain ⟨ho,hs,hd,hc⟩ := hn
  obtain ⟨e,he,hr,ht⟩ := root_data ho hs
  let r := root n.primeFactors e
  have hb : r ≤ limit := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (show r^2 ≤ limit^2 from hr.symm.le.trans hi)
  have ha : Accept r (σ 1 n) :=
    scan_ok checked (by decide) hc he (one_mul r).symm (by rw [one_mul, ← ht])
      hb (hd.trans_le (Nat.mul_le_mul_left _ hr.le))
  obtain ⟨h₁,h₂,h₃⟩ := ha
  have heq : n = r^2 := hr
  refine ⟨(Nat.pow_le_pow_left h₁ 2).trans heq.symm.le, ?_, ?_⟩
  · rwa [← heq] at h₂
  · rcases h₃ with h|h
    · exact Or.inl (heq.trans (congrArg (fun a : ℕ => a^2) h))
    · exact Or.inr ((Nat.pow_le_pow_left h 2).trans heq.symm.le)

lemma sigma_extend {p m : ℕ} (hp : Nat.Prime p) (hc : (p^2).gcd m = 1) :
    σ 1 (p^2*m) = (1+p+p^2) * σ 1 m := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]

lemma first_mem : first^2 ∈ Family := by
  have hs : σ 1 (first^2) = 44164533921269770203741 := by
    rw [show (first^2 : ℕ) = (5^2*(7^2*(13^2*(17^2*(19^2*(23^2*(29^2*(37^2*(41^2*1))))))))) by decide]
    rw [sigma_extend (p := 5) (m := (7^2*(13^2*(17^2*(19^2*(23^2*(29^2*(37^2*(41^2*1))))))))) (by decide) (by decide)]
    rw [sigma_extend (p := 7) (m := (13^2*(17^2*(19^2*(23^2*(29^2*(37^2*(41^2*1)))))))) (by decide) (by decide)]
    rw [sigma_extend (p := 13) (m := (17^2*(19^2*(23^2*(29^2*(37^2*(41^2*1))))))) (by decide) (by decide)]
    rw [sigma_extend (p := 17) (m := (19^2*(23^2*(29^2*(37^2*(41^2*1)))))) (by decide) (by decide)]
    rw [sigma_extend (p := 19) (m := (23^2*(29^2*(37^2*(41^2*1))))) (by decide) (by decide)]
    rw [sigma_extend (p := 23) (m := (29^2*(37^2*(41^2*1)))) (by decide) (by decide)]
    rw [sigma_extend (p := 29) (m := (37^2*(41^2*1))) (by decide) (by decide)]
    rw [sigma_extend (p := 37) (m := (41^2*1)) (by decide) (by decide)]
    rw [sigma_extend (p := 41) (m := 1) (by decide) (by decide)]
    norm_num
  change Odd (first^2) ∧ Odd (σ 1 (first^2)) ∧ σ 1 (first^2) < 2*(first^2) ∧ _
  rw [hs]
  refine ⟨by decide, by decide, by decide, ?_⟩
  let S : Finset ℕ := {5,7,13,17,19,23,29,37,41}
  have hsub : S ⊆ (first^2).primeFactors := by
    have hc : ∀ p ∈ S, Nat.Prime p ∧ p ∣ (first^2) := by decide +kernel
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hc p hp).1, (hc p hp).2, by decide⟩
  exact le_trans (by decide : 9 ≤ S.card) (Finset.card_le_card hsub)

lemma second_mem : 155958817105^2 ∈ Family := by
  have hs : σ 1 (155958817105^2) = 48522032915242991872131 := by
    rw [show (155958817105^2 : ℕ) = (5^2*(7^2*(13^2*(17^2*(19^2*(23^2*(29^2*(37^2*(43^2*1))))))))) by decide]
    rw [sigma_extend (p := 5) (m := (7^2*(13^2*(17^2*(19^2*(23^2*(29^2*(37^2*(43^2*1))))))))) (by decide) (by decide)]
    rw [sigma_extend (p := 7) (m := (13^2*(17^2*(19^2*(23^2*(29^2*(37^2*(43^2*1)))))))) (by decide) (by decide)]
    rw [sigma_extend (p := 13) (m := (17^2*(19^2*(23^2*(29^2*(37^2*(43^2*1))))))) (by decide) (by decide)]
    rw [sigma_extend (p := 17) (m := (19^2*(23^2*(29^2*(37^2*(43^2*1)))))) (by decide) (by decide)]
    rw [sigma_extend (p := 19) (m := (23^2*(29^2*(37^2*(43^2*1))))) (by decide) (by decide)]
    rw [sigma_extend (p := 23) (m := (29^2*(37^2*(43^2*1)))) (by decide) (by decide)]
    rw [sigma_extend (p := 29) (m := (37^2*(43^2*1))) (by decide) (by decide)]
    rw [sigma_extend (p := 37) (m := (43^2*1)) (by decide) (by decide)]
    rw [sigma_extend (p := 43) (m := 1) (by decide) (by decide)]
    norm_num
  change Odd (155958817105^2) ∧ Odd (σ 1 (155958817105^2)) ∧ σ 1 (155958817105^2) < 2*(155958817105^2) ∧ _
  rw [hs]
  refine ⟨by decide, by decide, by decide, ?_⟩
  let S : Finset ℕ := {5,7,13,17,19,23,29,37,43}
  have hsub : S ⊆ (155958817105^2).primeFactors := by
    have hc : ∀ p ∈ S, Nat.Prime p ∧ p ∣ (155958817105^2) := by decide +kernel
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hc p hp).1, (hc p hp).2, by decide⟩
  exact le_trans (by decide : 9 ≤ S.card) (Finset.card_le_card hsub)

theorem least : IsLeast Family (first^2) := by
  refine ⟨first_mem, ?_⟩
  intro n hn
  by_cases hi : n ≤ 10^24
  · exact (bounded hn hi).1
  · exact le_trans (by decide : first^2 ≤ 10^24) (by omega)

theorem second : IsLeast (Family \ {first^2}) (155958817105^2) := by
  refine ⟨⟨second_mem, by exact (by decide : (155958817105:ℕ)^2 ≠ first^2)⟩, ?_⟩
  intro n hn
  by_cases hi : n ≤ 10^24
  · exact (bounded hn.1 hi).2.2.resolve_left hn.2
  · exact le_trans (by decide : (155958817105:ℕ)^2 ≤ 10^24) (by omega)

theorem exclusion {t d : ℕ} (ht : Odd t) (hd : 0 < d) (hdiv : d ∣ t)
    (hσ : σ 1 t + d = 2*t) (hc : 9 ≤ t.primeFactors.card) : 10^24 < t := by
  by_contra! hle
  have hdodd := Nat.odd_iff.mp (ht.of_dvd_nat hdiv)
  have hs : Odd (σ 1 t) := Nat.odd_iff.mpr (by omega)
  have hn : t ∈ Family := ⟨ht,hs,by omega,hc⟩
  apply (bounded hn hle).2.1
  rw [show 2*t - σ 1 t = d by omega]
  exact Nat.mod_eq_zero_of_dvd hdiv

end OMA.DeficientSquares

theorem OMA.solution : OMA.R_oeis_a239546_R2_H3_R1.H1 := by
  intro t d k hle ht hd _ h hσ hc
  have := OMA.DeficientSquares.exclusion ht hd ⟨k,h⟩ hσ hc
  omega
