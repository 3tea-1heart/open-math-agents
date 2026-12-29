import OMAReductions.R_OeisA280864_conjecture_R1
import Mathlib

-- Reduction OeisA280864.conjecture.R1.H2.R2 of step OeisA280864.conjecture.R1.H2
-- Credit: @MonMothma1ABY

/-!
# Two missing even numbers in the cup-of-coffee sequence

A prime p first divides a term before index p². Until then, the products
of the required primes at two consecutive steps are each small, since
their product divides the intervening term and greediness bounds its
free multiplier by p. The first appearances are ordered.

The two cases of a first appearance follow the parent reduction by
@cybergenesis621. Either case makes every smaller positive even number
eligible two positions later. This gives unconditional coverage of all
positive even numbers, a property listed in OEIS A280864.

Suppose 2p is the first missing double and 2v the next one. If p is
prime and some prime q lies in (p,v], then either p first appears in
a composite or the three terms p, 2p, 2q are forced. The two hypotheses
below concern only which values are missing from finite prefixes.
-/

namespace OMA.R_OeisA280864_conjecture_R1_H2_R2

open OeisA280864 Finset

variable {a : ℕ → ℕ} {n p q : ℕ}

private lemma positive (ha : FollowsRule a) (i : ℕ) : 0 < a i := by
  match i with
  | 0 => rw [ha.1]; decide
  | 1 => rw [ha.2.1]; decide
  | k+2 => exact (ha.2.2 (k+2) (by omega)).1.1

private theorem need_dvd (ha : FollowsRule a) (hn : 2 ≤ n) : (∏ r ∈ requiredFactors (a (n-2)) (a (n-1)), r) ∣ a n := by
  have h := (ha.2.2 n hn).1
  have sub : requiredFactors (a (n-2)) (a (n-1)) ⊆ (a n).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1,h.2.1 p hp,h.1.ne'⟩
  exact (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)

private theorem consecutive_dvd (ha : FollowsRule a) (hn : 2 ≤ n) :
    (∏ r ∈ requiredFactors (a (n-2)) (a (n-1)), r) * (∏ r ∈ requiredFactors (a (n+1-2)) (a (n+1-1)), r) ∣ a n := by
  let R := requiredFactors (a (n-2)) (a (n-1))
  let S := requiredFactors (a (n-1)) (a n)
  have hd : Disjoint R S := by
    rw [disjoint_left]
    intro p hp hs
    exact (mem_sdiff.mp hs).2 (mem_sdiff.mp hp).1
  have sub : R ∪ S ⊆ (a n).primeFactors := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1,
         (ha.2.2 n hn).1.2.1 p h,(positive ha n).ne'⟩
    · exact (mem_sdiff.mp h).1
  have h := (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)
  rw [prod_union hd] at h
  simpa only [id_eq,R,S,show n+1-2 = n-1 by omega,Nat.add_sub_cancel] using h

private theorem fresh_bound (ha : FollowsRule a) (hn : 2 ≤ n) (hp : p.Prime)
    (h : ∀ i < n, ¬ p ∣ a i) :
    a n ≤ (∏ r ∈ requiredFactors (a (n-2)) (a (n-1)), r) * p := by
  have g := ha.2.2 n hn
  have hd := need_dvd ha hn
  refine g.2.2 _ ⟨Nat.mul_pos (Nat.pos_of_dvd_of_pos hd g.1.1) hp.pos,?_,?_⟩ ?_
  · intro q hq
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem id hq) p
  · intro q hq hv
    have hq' := Nat.prime_of_mem_primeFactors (mem_inter.mp hq).1
    rcases hq'.dvd_mul.mp hv with h₁|h₁
    · exact g.1.2.2 q hq (h₁.trans hd)
    · have e := (Nat.prime_dvd_prime_iff_eq hq' hp).mp h₁
      exact h (n-1) (by omega) (e ▸ Nat.dvd_of_mem_primeFactors (mem_inter.mp hq).1)
  · intro i hi e
    exact h i hi (by rw [e]; exact dvd_mul_left _ _)

private theorem before_bound (ha : FollowsRule a) (hn : 2 ≤ n) (hp : p.Prime)
    (h : ∀ i ≤ n, ¬ p ∣ a i) :
    a n < (∏ r ∈ requiredFactors (a (n-2)) (a (n-1)), r) * p := by
  refine lt_of_le_of_ne (fresh_bound ha hn hp (fun i hi => h i hi.le)) ?_
  intro e
  exact h n le_rfl (by rw [e]; exact dvd_mul_left _ _)

private theorem square_bound (ha : FollowsRule a) (hp : p.Prime) (h₂ : 2 < p)
    (h : ∀ i ≤ n, ¬ p ∣ a i) : a n < p^2 := by
  have hp' : p ≤ p^2 := Nat.le_pow (by decide)
  rcases n with _|n
  · rw [ha.1]; omega
  rcases n with _|n
  · rw [ha.2.1]; omega
  have hneed : (∏ r ∈ requiredFactors (a (n+2-2)) (a (n+2-1)), r) < p := by
    rcases n with _|n
    · simpa [requiredFactors,ha.1,ha.2.1,Nat.prime_two.primeFactors] using h₂
    · have hh : 2 ≤ n+2 := by omega
      have hprev := before_bound ha hh hp (fun i hi => h i (by omega))
      have hmul := Nat.le_of_dvd (positive ha _) (consecutive_dvd ha hh)
      exact (Nat.mul_lt_mul_left (Nat.pos_of_dvd_of_pos (need_dvd ha hh)
        (positive ha _))).mp (hmul.trans_lt hprev)
  rw [sq]
  exact (before_bound ha (by omega) hp h).trans
    ((Nat.mul_lt_mul_right hp.pos).mpr hneed)

private theorem first_by_square (ha : FollowsRule a) (hp : p.Prime) (h₂ : 2 < p) :
    ∃ i < p^2, p ∣ a i ∧ ∀ j < i, ¬ p ∣ a j := by
  have ex : ∃ i, i < p^2 ∧ p ∣ a i := by
    by_contra! h
    have sub : Set.MapsTo a ↑(range (p^2)) ↑(Ico 1 (p^2)) := by
      intro i hi
      exact mem_Ico.mpr ⟨positive ha i, square_bound ha hp h₂
        (fun j hj => h j (lt_of_le_of_lt hj (mem_range.mp hi)))⟩
    have c := card_le_card_of_injOn a sub (followsRule_injective ha).injOn
    rw [card_range,Nat.card_Ico] at c
    have : 0 < p^2 := pow_pos hp.pos _
    omega
  obtain ⟨h₁,h₂'⟩ := Nat.find_spec ex
  refine ⟨_,h₁,h₂',?_⟩
  intro j hj hd
  exact Nat.find_min ex hj ⟨hj.trans h₁,hd⟩

private theorem debut_shape (ha : FollowsRule a) (hp : p.Prime) (h₂ : 2 < p)
    (hd : p ∣ a n) (hf : ∀ i < n, ¬ p ∣ a i) :
    2 ≤ n ∧ a n = (∏ r ∈ requiredFactors (a (n-2)) (a (n-1)), r) * p ∧ (∏ r ∈ requiredFactors (a (n-2)) (a (n-1)), r) ∣ a (n-1) := by
  have hn : 2 ≤ n := by
    have hu := Nat.le_of_dvd (positive ha n) hd
    by_contra! hsmall
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
    · rw [ha.1] at hu; omega
    · rw [ha.2.1] at hu; omega
  have hprev : (∏ r ∈ requiredFactors (a (n-2)) (a (n-1)), r) ∣ a (n-1) := by
    have sub : requiredFactors (a (n-2)) (a (n-1)) ⊆ (a (n-1)).primeFactors :=
      sdiff_subset
    exact (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)
  have hc : Nat.Coprime ((∏ r ∈ requiredFactors (a (n-2)) (a (n-1)), r)) p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => hf _ (by omega) (h.trans hprev))).symm
  have h := hc.mul_dvd_of_dvd_of_dvd (need_dvd ha hn) hd
  exact ⟨hn,le_antisymm (fresh_bound ha hn hp hf) (Nat.le_of_dvd (positive ha n) h),hprev⟩

private theorem larger_absent (ha : FollowsRule a) (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (h : ∀ i < n, ¬ p ∣ a i) : ∀ i < n, ¬ q ∣ a i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hq'
    obtain ⟨h₂,he,_⟩ := debut_shape ha hq (lt_of_le_of_lt hp.two_le hlt) hq'
      (fun j hj => ih j hj (hj.trans hi))
    have hl := fresh_bound ha h₂ hp (fun j hj => h j (hj.trans hi))
    rw [he] at hl
    exact (not_le_of_gt hlt) (Nat.le_of_mul_le_mul_left hl
      (Nat.pos_of_dvd_of_pos (need_dvd ha h₂) (positive ha i)))

private theorem bare_next (ha : FollowsRule a) (hp : p.Prime) (h₂ : 2 < p)
    (hf : ∀ i < n, ¬ p ∣ a i) (he : a n = p) : a (n+1) = 2*p := by
  have hn : 1 ≤ n := by
    by_contra! hz
    have : n = 0 := by omega
    rw [this,ha.1] at he
    omega
  have hg := ha.2.2 (n+1) (by omega)
  have hno : p ∉ (a (n-1)).primeFactors :=
    fun e => hf _ (by omega) (Nat.dvd_of_mem_primeFactors e)
  have hel : Eligible (a (n+1-2)) (a (n+1-1)) (2*p) := by
    rw [Nat.add_sub_cancel,he,show n+1-2 = n-1 by omega]
    refine ⟨by omega,?_,?_⟩
    · intro r hr
      have hr' := (mem_sdiff.mp hr).1
      rw [hp.primeFactors,mem_singleton] at hr'
      rw [hr']; exact dvd_mul_left _ _
    · intro r hr
      obtain ⟨hr',hs⟩ := mem_inter.mp hr
      rw [hp.primeFactors,mem_singleton] at hr'
      exact (hno (hr' ▸ hs)).elim
  have hu : UnusedBefore a (n+1) (2*p) := by
    intro i hi e
    rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with ht|rfl
    · exact hf i ht (by rw [e]; exact dvd_mul_left _ _)
    · omega
  have hle := hg.2.2 _ hel hu
  have hpd : p ∣ a (n+1) := by
    apply hg.1.2.1
    rw [Nat.add_sub_cancel,he,show n+1-2 = n-1 by omega]
    exact mem_sdiff.mpr ⟨by simp [hp.primeFactors],hno⟩
  have hne : a (n+1) ≠ p :=
    fun h => hg.2.1 n (by omega) (he.trans h.symm)
  have hpos := hg.1.1
  obtain ⟨k,hk⟩ := hpd
  have hk' : 2 ≤ k := by
    by_contra! ht
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · rw [mul_zero] at hk; omega
    · rw [mul_one] at hk; omega
  exact le_antisymm hle (by rw [hk,mul_comm 2 p]; exact Nat.mul_le_mul_left _ hk')

private theorem debut_pair (ha : FollowsRule a) (hp : p.Prime) (h₂ : 2 < p)
    (hd : p ∣ a n) (hf : ∀ i < n, ¬ p ∣ a i) :
    (a n = p ∧ a (n+1) = 2*p) ∨ a (n+1) = p := by
  by_cases he : a n = p
  · exact Or.inl ⟨he,bare_next ha hp h₂ hf he⟩
  right
  obtain ⟨hn,hs,hprev⟩ := debut_shape ha hp h₂ hd hf
  have g := ha.2.2 (n+1) (by omega)
  have hno : p ∉ (a (n-1)).primeFactors :=
    fun e => hf _ (by omega) (Nat.dvd_of_mem_primeFactors e)
  have hel : Eligible (a (n+1-2)) (a (n+1-1)) p := by
    rw [Nat.add_sub_cancel,show n+1-2 = n-1 by omega]
    refine ⟨hp.pos,?_,?_⟩
    · intro q hq
      obtain ⟨hx,hy⟩ := mem_sdiff.mp hq
      have qprime := Nat.prime_of_mem_primeFactors hx
      have hv := Nat.dvd_of_mem_primeFactors hx
      rw [hs] at hv
      exact (qprime.dvd_mul.mp hv).resolve_left (fun d =>
        hy (Nat.mem_primeFactors.mpr ⟨qprime,d.trans hprev,(positive ha _).ne'⟩))
    · intro q hq hqp
      have h₁ := (mem_inter.mp hq).2
      have h₂ := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors h₁) hp).mp hqp
      exact hno (h₂ ▸ h₁)
  have hpd : p ∣ a (n+1) := by
    apply g.1.2.1
    rw [Nat.add_sub_cancel,show n+1-2 = n-1 by omega]
    exact mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,(positive ha _).ne'⟩,hno⟩
  refine le_antisymm (g.2.2 _ hel ?_) (Nat.le_of_dvd g.1.1 hpd)
  intro i hi e
  rcases lt_or_eq_of_le (show i ≤ n by omega) with h|rfl
  · exact hf _ h (by rw [e])
  · exact he e

private theorem even_after (ha : FollowsRule a) (hp : p.Prime) (h₂ : 2 < p)
    (hd : p ∣ a n) (hf : ∀ i < n, ¬ p ∣ a i)
    {m : ℕ} (hm : 0 < m) (hme : 2 ∣ m) (hlt : m < p) :
    Eligible (a n) (a (n+1)) m := by
  have hne : ¬ p ∣ m := fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hm h)
  rcases debut_pair ha hp h₂ hd hf with ⟨hx,hy⟩|hy
  · have hpf : (2*p).primeFactors = {2,p} := by
      rw [Nat.primeFactors_mul (by decide) hp.ne_zero,Nat.prime_two.primeFactors,
        hp.primeFactors]
      ext i; simp
    rw [hx,hy]
    refine ⟨hm,?_,?_⟩
    · intro q hq
      simp only [requiredFactors,hpf,hp.primeFactors,mem_sdiff,mem_insert,mem_singleton] at hq
      rw [show q=2 by omega]
      exact hme
    · intro q hq
      have h := (mem_inter.mp hq).2
      rw [hp.primeFactors,mem_singleton] at h
      rwa [h]
  · rw [hy]
    refine ⟨hm,?_,?_⟩
    · intro q hq
      obtain ⟨h,h'⟩ := mem_sdiff.mp hq
      rw [hp.primeFactors,mem_singleton] at h
      subst q
      exact (h' (Nat.mem_primeFactors.mpr ⟨hp,hd,(positive ha _).ne'⟩)).elim
    · intro q hq
      have h := (mem_inter.mp hq).1
      rw [hp.primeFactors,mem_singleton] at h
      rwa [h]

/-- Every even positive integer occurs. -/

private theorem even_occurs (ha : FollowsRule a) {m : ℕ} (hm : 0 < m)
    (hme : 2 ∣ m) : ∃ i, a i = m := by
  by_contra! h
  obtain ⟨N,hN⟩ := ((Set.finite_Iic m).preimage (followsRule_injective ha).injOn).bddAbove
  let S := range (N+1)
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (S.sup a + m + 3)
  obtain ⟨n,_,hd,hf⟩ := first_by_square ha hp (by omega)
  have hel : Eligible (a (n+2-2)) (a (n+2-1)) m := by
    rw [show n+2-2=n by omega,show n+2-1=n+1 by omega]
    exact even_after ha hp (by omega) hd hf hm hme (by omega)
  have hle := (ha.2.2 (n+2) (by omega)).2.2 _ hel (fun i _ => h i)
  have hn : n+2 ≤ N := hN (show n+2 ∈ a ⁻¹' (Set.Iic m) from hle)
  have hv := (Nat.le_of_dvd (positive ha n) hd).trans
    (le_sup (f := a) (show n ∈ S from mem_range.mpr (by omega)))
  omega

private theorem large_holes (ha : FollowsRule a) (B : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℕ, 0 < v → UnusedBefore a n (2*v) → B < v := by
  classical
  let I := Ioc 0 B
  have ex : ∀ v ∈ I, ∃ i, a i = 2*v := by
    intro v hv
    obtain ⟨h,_⟩ := mem_Ioc.mp hv
    exact even_occurs ha (by omega) (dvd_mul_right _ _)
  choose! i hi using ex
  refine ⟨I.sup i + 1,?_⟩
  intro n hn v hv hu
  by_contra! h
  have hmem : v ∈ I := mem_Ioc.mpr ⟨hv,h⟩
  have hle := le_sup (f := i) hmem
  exact hu _ (by omega) (hi _ hmem)

private theorem after_bare (ha : FollowsRule a) (hp : p.Prime) (hq : q.Prime)
    (h₂ : 2 < p) (he : a n = p) (ht : a (n+1) = 2*p)
    (hf : ∀ i < n+2, ¬ q ∣ a i)
    (hcover : ∀ t, 0 < t → t < q → ∃ i < n+2, a i = 2*t) :
    a (n+2) = 2*q := by
  have g := ha.2.2 (n+2) (by omega)
  have hpf : (2*p).primeFactors = {2,p} := by
    rw [Nat.primeFactors_mul (by decide) hp.ne_zero,Nat.prime_two.primeFactors,
      hp.primeFactors]
    ext i; simp
  have hr : requiredFactors (a (n+2-2)) (a (n+2-1)) = {2} := by
    rw [show n+2-2=n by omega,show n+2-1=n+1 by omega,he,ht,requiredFactors,hpf,hp.primeFactors]
    ext r
    simp only [mem_sdiff,mem_insert,mem_singleton]
    omega
  have hl := fresh_bound ha (by omega) hq hf
  rw [hr,prod_singleton] at hl
  have hd : 2 ∣ a (n+2) := g.1.2.1 2 (by rw [hr]; exact mem_singleton_self _)
  obtain ⟨t,h⟩ := hd
  have hpos := g.1.1
  by_contra ne
  obtain ⟨j,hj,e⟩ := hcover t (by omega) (by omega)
  exact g.2.1 _ hj (e.trans h.symm)

/-- Filling all the small doubles except 2p forces a Type II prime in
the pair p,q, provided 2p is still missing and q is prime. -/

private theorem force_pair (ha : FollowsRule a) (hp : p.Prime) (hq : q.Prime)
    (h₂ : 2 < p) (hlt : p < q) (hu : UnusedBefore a n (2*p))
    (hc : ∀ t, 0 < t → t < q → t ≠ p → ∃ i < n, a i = 2*t) :
    ∃ r, (r = p ∨ r = q) ∧ ∃ i, r ∣ a i ∧ (∀ j < i, ¬ r ∣ a j) ∧ a i ≠ r := by
  obtain ⟨i,_,hd,hf⟩ := first_by_square ha hp h₂
  by_cases he : a i = p
  · have ht := bare_next ha hp h₂ hf he
    have hn : n ≤ i+1 := le_of_not_gt (fun l => hu _ l ht)
    have hqf : ∀ j < i+2, ¬ q ∣ a j := by
      intro j hj
      rcases lt_or_ge j i with h|h
      · exact larger_absent ha hp hq hlt hf j h
      rcases (show j = i ∨ j = i+1 by omega) with rfl|rfl
      · rw [he]
        exact fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hp.pos h)
      · rw [ht,hq.dvd_mul]
        exact fun h => h.elim
          (fun d => (by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega))
          (fun d => (not_le_of_gt hlt) (Nat.le_of_dvd hp.pos d))
    have cover : ∀ t, 0 < t → t < q → ∃ j < i+2, a j = 2*t := by
      intro t ht' htq
      by_cases e : t = p
      · exact ⟨i+1,by omega,by rw [e,ht]⟩
      obtain ⟨j,hj,h⟩ := hc t ht' htq e
      exact ⟨j,by omega,h⟩
    have next := after_bare ha hp hq h₂ he ht hqf cover
    exact ⟨q,Or.inr rfl,i+2,by rw [next];exact dvd_mul_left _ _,hqf,by omega⟩
  · exact ⟨p,Or.inl rfl,i,hd,hf,he⟩

/-- Among sufficiently late prefixes, the two smallest missing positive
even numbers sometimes both have their halves missing too. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, FollowsRule a → ∀ N : ℕ, ∃ n ≥ N, ∃ u v : ℕ, 0 < u ∧ u < v ∧
    UnusedBefore a n u ∧ UnusedBefore a n v ∧
    UnusedBefore a n (2*u) ∧ UnusedBefore a n (2*v) ∧
    ∀ t, 0 < t → t < v → t ≠ u → ∃ i < n, a i = 2*t

/-- If an odd composite and its double are both missing, there are two
smaller missing positive even numbers. It suffices to know this eventually. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, FollowsRule a → ∃ K : ℕ, ∀ m > K, 1 < m → Odd m → ¬ m.Prime →
    ∀ n : ℕ, UnusedBefore a n m → UnusedBefore a n (2*m) →
      ∃ s t : ℕ, 0 < s ∧ s < t ∧ t < m ∧
        UnusedBefore a n (2*s) ∧ UnusedBefore a n (2*t)

theorem main : H1 → H2 → OMA.R_OeisA280864_conjecture_R1.H2 := by
  intro h₁ h₂ a ha B
  have prime_or_interval :
      ∃ K : ℕ, ∀ n u v : ℕ, K < u → u < v →
        UnusedBefore a n u → UnusedBefore a n v →
        UnusedBefore a n (2*u) → UnusedBefore a n (2*v) →
        (∀ t, 0 < t → t < v → t ≠ u → ∃ i < n, a i = 2*t) →
        u.Prime ∧ ∃ q : ℕ, q.Prime ∧ u < q ∧ q ≤ v := by
    obtain ⟨K,hK⟩ := h₂ a ha
    refine ⟨max K 2,?_⟩
    intro n u v hu hv hu₀ hv₀ hu₂ hv₂ filled
    have lone : ∀ t, 0 < t → t < v → UnusedBefore a n (2*t) → t = u := by
      intro t ht ht' ht''
      by_contra e
      obtain ⟨i,hi,h⟩ := filled t ht ht' e
      exact ht'' i hi h
    have prime : ∀ z, u ≤ z → z ≤ v → Odd z → UnusedBefore a n z →
        UnusedBefore a n (2*z) → z.Prime := by
      intro z hz hz' odd h₁ h₂'
      by_contra h
      obtain ⟨s,t,hs,hst,ht,hs',ht'⟩ := hK z (by omega) (by omega) odd h n h₁ h₂'
      have h₃ := lone s hs (by omega) hs'
      have h₄ := lone t (by omega) (by omega) ht'
      omega
    have odd : Odd u := by
      apply Nat.not_even_iff_odd.mp
      intro e
      obtain ⟨t,h⟩ := even_iff_two_dvd.mp e
      have hm : UnusedBefore a n (2*t) := h ▸ hu₀
      have := lone t (by omega) (by omega) hm
      omega
    have hpu := prime u le_rfl hv.le odd hu₀ hu₂
    refine ⟨hpu,?_⟩
    rcases Nat.even_or_odd v with e|o
    · obtain ⟨t,h⟩ := even_iff_two_dvd.mp e
      have ht : UnusedBefore a n (2*t) := h ▸ hv₀
      have he := lone t (by omega) (by omega) ht
      obtain ⟨q,hq,hl,hr⟩ := Nat.bertrand u hpu.ne_zero
      exact ⟨q,hq,hl,by omega⟩
    · exact ⟨v,prime v hv.le le_rfl o hv₀ hv₂,hv,le_rfl⟩
  obtain ⟨K,hK⟩ := prime_or_interval
  obtain ⟨N,hN⟩ := large_holes ha (max B (max 2 K))
  obtain ⟨n,hn,u,v,hu,hv,hu₀,hv₀,hu₂,hv₂,hc⟩ := h₁ a ha N
  have h := hN n hn u hu hu₂
  obtain ⟨hpu,q,hq,hl,hr⟩ := hK n u v (by omega) hv hu₀ hv₀ hu₂ hv₂ hc
  obtain ⟨r,e,hi⟩ := force_pair ha hpu hq (by omega) hl hu₂
    (fun t ht htq => hc t ht (htq.trans_le hr))
  refine ⟨r,by omega,?_,hi⟩
  rcases e with rfl|rfl
  · exact hpu
  · exact hq

end OMA.R_OeisA280864_conjecture_R1_H2_R2
