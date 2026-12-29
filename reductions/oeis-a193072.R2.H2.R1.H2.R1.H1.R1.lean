import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H1.R1 of step oeis-a193072.R2.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1

open Finset

/- Put h(p) = (p²+p+1)/3 for p congruent to 1 modulo 3.
Starting from m, repeatedly take only prime divisors q of h(p) with
3q ≤ 2p+1. These edges strictly decrease. The two membership tests below
require T to consist of precisely the starting prime and its descendants.
The search never needs to add a prime above m. We only need roots
whose h(m) has no larger prime divisor, and at least three composite
outputs in the descending set. Distinct vertices are counted once even after a join. -/

-- Bound the number of prime values of h in the descending set.
def H1 : Prop :=
  ∀ m : ℕ, ∀ T : Finset ℕ,
    let h := fun p : ℕ => (p^2+p+1)/3
    m ∈ T →
    (∀ q ∈ T, 243 ≤ q ∧ q ≤ m ∧ q.Prime ∧ q % 3 = 1) →
    (∀ q ∈ T, q ≠ m → ∃ p ∈ T, q ∈ (h p).primeFactors ∧ 3*q ≤ 2*p+1) →
    (∀ p ∈ T, ∀ q ∈ (h p).primeFactors, 243 ≤ q ∧ (3*q ≤ 2*p+1 → q ∈ T)) →
    (∀ q ∈ (h m).primeFactors, q < m) →
    3 ≤ (T.filter fun p => ¬ (h p).Prime).card →
    9 ^ (T.filter fun p => (h p).Prime).card ≤ m

-- Bound the number of composite values of h independently.
def H2 : Prop :=
  ∀ m : ℕ, ∀ T : Finset ℕ,
    let h := fun p : ℕ => (p^2+p+1)/3
    m ∈ T →
    (∀ q ∈ T, 243 ≤ q ∧ q ≤ m ∧ q.Prime ∧ q % 3 = 1) →
    (∀ q ∈ T, q ≠ m → ∃ p ∈ T, q ∈ (h p).primeFactors ∧ 3*q ≤ 2*p+1) →
    (∀ p ∈ T, ∀ q ∈ (h p).primeFactors, 243 ≤ q ∧ (3*q ≤ 2*p+1 → q ∈ T)) →
    (∀ q ∈ (h m).primeFactors, q < m) →
    3 ≤ (T.filter fun p => ¬ (h p).Prime).card →
    9 ^ (T.filter fun p => ¬ (h p).Prime).card ≤ m

lemma small_eq {p : ℕ} (hp : p % 3 = 1) :
    (p^2+p+1) = 3 * ((p^2+p+1)/3) ∧ ((p^2+p+1)/3) % 3 = 1 := by
  obtain ⟨k,hk⟩ : ∃ k, p = 3*k+1 := ⟨p/3, by omega⟩
  have he : (p^2+p+1) = 3*(3*k^2+3*k+1) := by rw [hk]; ring
  rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  exact ⟨rfl,by omega⟩

lemma small_growth {p : ℕ} (hp : p % 3 = 1) (hp1 : 1 < p) :
    p < ((p^2+p+1)/3) ∧ ((p^2+p+1)/3) < p^2 := by
  have := (small_eq hp).1
  constructor <;> nlinarith

-- A nontrivial cube root has order three, as used in three_output
-- of the parent reduction by @MonMothma1ABY.
lemma split_prime {p q : ℕ} (hq : q.Prime) (hne : q ≠ 3)
    (hd : q ∣ (p^2+p+1)) : q % 3 = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q)^2+(p : ZMod q)+1 = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    push_cast at hz
    exact hz
  have ho : orderOf (p : ZMod q) ∣ 3 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    linear_combination ((p : ZMod q)-1)*hz
  have h3 : orderOf (p : ZMod q) = 3 := by
    refine ((Nat.dvd_prime Nat.prime_three).mp ho).resolve_left ?_
    intro h
    rw [orderOf_eq_one_iff.mp h] at hz
    have hh : ((3:ℕ) : ZMod q) = 0 := by
      convert hz using 1
      norm_num
    exact hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ q).mp hh))
  have h0 : (p : ZMod q) ≠ 0 := by
    intro he
    rw [he,orderOf_zero] at h3
    omega
  have hh := ZMod.orderOf_dvd_card_sub_one h0
  rw [h3] at hh
  have := hq.one_lt
  omega

lemma self_avoid {p : ℕ} (hp : p.Prime) : ¬ p ∣ (p^2+p+1) := by
  intro hd
  exact hp.not_dvd_one ((Nat.dvd_add_right
    (dvd_add (dvd_pow_self _ (by decide : 2 ≠ 0)) (dvd_refl p))).mp hd)

-- Distinct roots differ by a multiple of q or add to minus one modulo q.
-- The congruences at 3 supply an extra factor of 3 in either case.
lemma collision {p r q : ℕ} (hp : p % 3 = 1) (hr : r % 3 = 1)
    (hq : q.Prime) (hmod : q % 3 = 1) (hlt : p < r)
    (h₁ : q ∣ (p^2+p+1)) (h₂ : q ∣ (r^2+r+1)) :
    3*q ≤ r-p ∨ 3*q ≤ r+p+1 := by
  have hd : q ∣ (r-p)*(r+p+1) := by
    have he : (r^2+r+1) = (p^2+p+1) + (r-p)*(r+p+1) := by
      obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hlt.le
      rw [hw,Nat.add_sub_cancel_left]
      ring
    exact (Nat.dvd_add_right h₁).mp (he ▸ h₂)
  rcases hq.dvd_mul.mp hd with h|h
  · left
    obtain ⟨k,hk⟩ := h
    have hk3 : k % 3 = 0 := by
      have hh : (r-p) % 3 = 0 := by omega
      rw [hk,Nat.mul_mod,hmod,one_mul,Nat.mod_mod] at hh
      exact hh
    have hk0 : 0 < k := by
      by_contra! hu
      rw [show k = 0 by omega, mul_zero] at hk
      omega
    rw [hk,mul_comm 3]
    exact Nat.mul_le_mul_left q (by omega)
  · right
    obtain ⟨k,hk⟩ := h
    have hk3 : k % 3 = 0 := by
      have hh : (r+p+1) % 3 = 0 := by omega
      rw [hk,Nat.mul_mod,hmod,one_mul,Nat.mod_mod] at hh
      exact hh
    have hk0 : 0 < k := by
      by_contra! h
      rw [show k = 0 by omega, mul_zero] at hk
      omega
    rw [hk,mul_comm 3]
    exact Nat.mul_le_mul_left q (by omega)

lemma prod_support {C : Finset ℕ} (hc : ∀ p ∈ C, p.Prime ∧ p % 3 = 1)
    (hcl : ∀ p ∈ C, ∀ q : ℕ, q.Prime → q ∣ ((p^2+p+1)/3) → q ∈ C) :
    (∏ p ∈ C, ((p^2+p+1)/3)).primeFactors ⊆ C := by
  intro q hq
  obtain ⟨hqp,hqd,hqn⟩ := Nat.mem_primeFactors.mp hq
  by_contra hn
  have h := (hqp.dvd_iff_one_le_factorization hqn).mp hqd
  have hpos (p : ℕ) (hp : p ∈ C) : ((p^2+p+1)/3) ≠ 0 :=
    (lt_trans (hc p hp).1.pos (small_growth (hc p hp).2 (hc p hp).1.one_lt).1).ne'
  rw [Nat.factorization_prod_apply hpos, sum_eq_zero] at h
  · omega
  · exact fun p hp => Nat.factorization_eq_zero_of_not_dvd
      (fun hv => hn (hcl p hp q hqp hv))

-- Every vertex receives at most two factors. Charge a further copy
-- at the vertices in R which receive at most one.
lemma relative_bound {C R : Finset ℕ} (hc : ∀ p ∈ C, p.Prime ∧ p % 3 = 1)
    (hne : C.Nonempty) (hr : R ⊆ C)
    (hcl : ∀ p ∈ C, ∀ q : ℕ, q.Prime → q ∣ ((p^2+p+1)/3) → q ∈ C)
    (hcap : ∀ q ∈ C, (∏ p ∈ C, ((p^2+p+1)/3)).factorization q ≤ 2)
    (hone : ∀ q ∈ R, (∏ p ∈ C, ((p^2+p+1)/3)).factorization q ≤ 1) :
    (∏ q ∈ R, q) < 3 ^ C.card := by
  let V := ∏ p ∈ C, ((p^2+p+1)/3)
  have hz : V ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    exact fun p hp => (lt_trans (hc p hp).1.pos (small_growth (hc p hp).2 (hc p hp).1.one_lt).1).ne'
  have he : V = ∏ q ∈ C, q ^ V.factorization q := by
    calc
      V = ∏ q ∈ V.primeFactors, q ^ V.factorization q :=
        Nat.prod_primeFactors_pow_factorization hz
      _ = _ := by
        apply prod_subset (prod_support hc hcl)
        intro q hq hn
        have hq' : q ∉ V.factorization.support := by
          simpa only [Nat.support_factorization] using hn
        rw [Finsupp.notMem_support_iff.mp hq',pow_zero]
  have hR : (∏ q ∈ R, q) = ∏ q ∈ C, if q ∈ R then q else 1 := by
    rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr hr]
  have hle : V * (∏ q ∈ R, q) ≤ ∏ p ∈ C, p^2 := by
    conv_lhs => lhs; rw [he]
    rw [hR,← prod_mul_distrib]
    apply Finset.prod_le_prod' (fun p hp => ?_)
    split
    · next hm =>
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (hc p hp).1.pos (Nat.succ_le_succ (hone p hm))
    · rw [mul_one]
      exact Nat.pow_le_pow_right (hc p hp).1.pos (hcap p hp)
  have hlt : (∏ p ∈ C, p^2) < 3 ^ C.card * V := by
    unfold V
    rw [← prod_const,← prod_mul_distrib]
    apply prod_lt_prod_of_nonempty (fun p hp => pow_pos (hc p hp).1.pos 2) _ hne
    intro p hp
    rw [← (small_eq (hc p hp).2).1]
    omega
  rw [mul_comm] at hle
  exact lt_of_mul_lt_mul_right (hle.trans_lt hlt) (Nat.zero_le _)

-- Cover by descent from the vertices occurring at most once.
-- A least violation of the single-root estimate must have no
-- upward output, since a larger unused factor pays for the root.
set_option maxHeartbeats 4800000 in
lemma tree_limit (h₁ : H1) (h₂ : H2) {C : Finset ℕ}
    (hc : ∀ p ∈ C, p.Prime ∧ p % 3 = 1)
    (hb : ∀ p ∈ C, 243 ≤ p) (hne : C.Nonempty)
    (hcl : ∀ p ∈ C, ∀ q : ℕ, q.Prime → q ∣ ((p^2+p+1)/3) → q ∈ C)
    (hcap : ∀ q ∈ C, (∏ p ∈ C, ((p^2+p+1)/3)).factorization q ≤ 2) : False := by
  classical
  let F (p : ℕ) := p^2+p+1
  let small (p : ℕ) := F p / 3
  have local_eq {p : ℕ} (hp : p % 3 = 1) : F p = 3 * small p ∧ small p % 3 = 1 :=
    small_eq hp
  have local_growth {p : ℕ} (hp : p % 3 = 1) (hp1 : 1 < p) :
      p < small p ∧ small p < p^2 := small_growth hp hp1
  let low (B : Finset ℕ) := B.filter fun q => (∏ p ∈ B, small p).factorization q ≤ 1
  let kids (p : ℕ) := (small p).primeFactors.filter fun q => 3*q ≤ 2*p+1
  let edge (p q : ℕ) := q ∈ kids p
  let cone (B : Finset ℕ) (p : ℕ) := B.filter fun q => Relation.ReflTransGen edge p q
  -- A repeated divisor has a large source, even when one source supplies a square.
  have high_source {C : Finset ℕ} (hc : ∀ p ∈ C, p.Prime ∧ p % 3 = 1) {q : ℕ}
      (hq : q ∈ C) (h : q ∉ low C) :
      ∃ p ∈ C, q ∣ F p ∧ 3*q ≤ 2*p+1 := by
    have hfactor : ¬ (∏ p ∈ C, small p).factorization q ≤ 1 :=
      fun he => h (mem_filter.mpr ⟨hq,he⟩)
    let D := C.filter (fun p => q ∣ small p)
    have hpos (p : ℕ) (hp : p ∈ C) : small p ≠ 0 :=
      (lt_trans (hc p hp).1.pos (local_growth (hc p hp).2 (hc p hp).1.one_lt).1).ne'
    have hsum : (∏ p ∈ C, small p).factorization q = ∑ p ∈ D, (small p).factorization q := by
      rw [Nat.factorization_prod_apply hpos]
      symm
      apply sum_subset (show D ⊆ C from filter_subset _ _)
      intro p hp hn
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hn (mem_filter.mpr ⟨hp,hd⟩))
    have hd : D.Nonempty := by
      by_contra! he
      rw [hsum, he, sum_empty] at hfactor
      omega
    let p := D.max' hd
    obtain ⟨hp,hv⟩ := mem_filter.mp (show p ∈ D from max'_mem D hd)
    have hv' : q ∣ F p := by
      rw [(local_eq (hc p hp).2).1]
      exact dvd_mul_of_dvd_right hv _
    refine ⟨p,hp,hv',?_⟩
    by_contra! htop
    have hq1 := (hc q hq).1
    have hq2 := (hc q hq).2
    have hsing : D = {p} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨max'_mem D hd,?_⟩
      intro r hr
      obtain ⟨hrc,hrd⟩ := mem_filter.mp hr
      have hrp : r ≤ p := le_max' _ _ hr
      by_contra hn
      have hr' : q ∣ F r := by
        rw [(local_eq (hc r hrc).2).1]
        exact dvd_mul_of_dvd_right hrd _
      have := collision (hc r hrc).2 (hc p hp).2 hq1 hq2 (lt_of_le_of_ne hrp hn) hr' hv'
      omega
    rw [hsum, hsing, sum_singleton] at hfactor
    have hs := (hq1.pow_dvd_iff_le_factorization (hpos p hp)).mpr
      (show 2 ≤ (small p).factorization q by omega)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (hpos _ hp)) hs
    have he := (local_eq (hc p hp).2).1
    unfold F at he
    have hh := hq1.one_lt
    nlinarith [Nat.pow_le_pow_left (show 2*p+2 ≤ 3*q by omega) 2]
  have cone_mem {p q : ℕ} {C : Finset ℕ} :
      q ∈ cone C p ↔ q ∈ C ∧ Relation.ReflTransGen edge p q := by
    simp only [cone,mem_filter]
  -- Moving backwards from a repeated prime strictly increases the value.
  -- This must end at a vertex counted by low.
  have cone_cover {C : Finset ℕ} (hc : ∀ p ∈ C, p.Prime ∧ p % 3 = 1) :
      C ⊆ (low C).biUnion (cone C) := by
    suffices ∀ k, ∀ q ∈ C, C.sup id - q = k → q ∈ (low C).biUnion (cone C) from
      fun q hq => this _ _ hq rfl
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q hq hk
      by_cases hl : q ∈ low C
      · exact mem_biUnion.mpr ⟨q,hl,cone_mem.mpr ⟨hq,.refl⟩⟩
      obtain ⟨p,hp,hd,hb⟩ := high_source hc hq hl
      have hpq : q < p := by have := (hc q hq).1.one_lt; omega
      have hpM : p ≤ C.sup id := le_sup (f := id) hp
      obtain ⟨r,hr,hpr⟩ := mem_biUnion.mp
        (ih (C.sup id - p) (by omega) p hp rfl)
      have hdiv : q ∣ small p := by
        rw [(local_eq (hc p hp).2).1] at hd
        refine ((hc q hq).1.dvd_mul.mp hd).resolve_left ?_
        intro hy
        have := (Nat.prime_dvd_prime_iff_eq (hc q hq).1 Nat.prime_three).mp hy
        have := (hc q hq).2
        omega
      have hp0 : small p ≠ 0 :=
        (lt_trans (hc p hp).1.pos (local_growth (hc p hp).2 (hc p hp).1.one_lt).1).ne'
      have he : edge p q :=
        mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hc q hq).1,hdiv,hp0⟩,hb⟩
      exact mem_biUnion.mpr ⟨r,hr,cone_mem.mpr ⟨hq,((cone_mem.mp hpr).2).tail he⟩⟩
  -- A cover by sets of size at most log base 3 of their roots
  -- would contradict the product estimate for low.
  have cone_bad {C : Finset ℕ} (hc : ∀ p ∈ C, p.Prime ∧ p % 3 = 1)
      (hne : C.Nonempty)
      (hcl : ∀ p ∈ C, ∀ q : ℕ, q.Prime → q ∣ small p → q ∈ C)
      (hcap : ∀ q ∈ C, (∏ p ∈ C, small p).factorization q ≤ 2) :
      ∃ p ∈ C, p < 3 ^ (cone C p).card := by
    have hsub : low C ⊆ C := filter_subset _ _
    have hlt := relative_bound hc hne hsub hcl hcap (fun _ hq => (mem_filter.mp hq).2)
    by_contra! h
    have hle := (card_le_card (cone_cover hc)).trans card_biUnion_le
    apply (not_le.mpr hlt)
    calc
      _ ≤ 3 ^ (∑ p ∈ low C, (cone C p).card) := Nat.pow_le_pow_right (by decide) hle
      _ = ∏ p ∈ low C, 3 ^ (cone C p).card := (prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ _ := prod_le_prod' fun p hp => h p (hsub hp)
  have cone_split (C : Finset ℕ) (p : ℕ) :
      (cone C p).card ≤ (∑ q ∈ kids p, (cone C q).card) + 1 := by
    have hsub : cone C p ⊆ insert p ((kids p).biUnion (cone C)) := by
      intro q hq
      obtain ⟨hqc,h⟩ := cone_mem.mp hq
      rcases h.cases_head with h|⟨r,hr,h'⟩
      · exact mem_insert.mpr (.inl h.symm)
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨r,hr,cone_mem.mpr ⟨hqc,h'⟩⟩)
    exact (card_le_card hsub).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le 1))
  -- An output prime r > p does not pay for any descending child.
  -- Thus three times the product of the children is at most p.
  have large_unused {p r : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
      (hr : r ∈ (small p).primeFactors) (hlt : p < r) :
      3 * (∏ q ∈ kids p, q) ≤ p := by
    have hh := hp.one_lt
    have hnot : r ∉ kids p := by
      intro h
      have hb : 3*r ≤ 2*p+1 := (mem_filter.mp h).2
      omega
    have hsub : insert r (kids p) ⊆ (small p).primeFactors :=
      insert_subset_iff.mpr ⟨hr,filter_subset _ _⟩
    have hd := (prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hsub).trans
      (Nat.prod_primeFactors_dvd (small p))
    rw [prod_insert hnot] at hd
    have hle := Nat.le_of_dvd (hp.pos.trans (local_growth hp3 hh).1) hd
    have he := (local_eq hp3).1
    unfold F at he
    by_contra! h
    have hx := Nat.mul_le_mul (show p+1 ≤ r from hlt)
      (show p+1 ≤ 3*(∏ q ∈ kids p, q) from h)
    nlinarith
  have first_obstruction {C : Finset ℕ} (hc : ∀ p ∈ C, p.Prime ∧ p % 3 = 1)
      (hne : C.Nonempty)
      (hcl : ∀ p ∈ C, ∀ q : ℕ, q.Prime → q ∣ small p → q ∈ C)
      (hcap : ∀ q ∈ C, (∏ p ∈ C, small p).factorization q ≤ 2) :
      ∃ p ∈ C, p < 3 ^ (cone C p).card ∧
        (∀ r ∈ (small p).primeFactors, r < p) ∧
        (∀ q ∈ kids p, 3 ^ (cone C q).card ≤ q) := by
    let S := C.filter fun p => p < 3 ^ (cone C p).card
    obtain ⟨r,hr,he⟩ := cone_bad hc hne hcl hcap
    have hS : S.Nonempty := ⟨r,mem_filter.mpr ⟨hr,he⟩⟩
    let p := S.min' hS
    obtain ⟨hp,hbad⟩ := mem_filter.mp (show p ∈ S from min'_mem S hS)
    have hsmall (q : ℕ) (hq : q ∈ kids p) : 3 ^ (cone C q).card ≤ q := by
      obtain ⟨hm,hh⟩ := mem_filter.mp hq
      obtain ⟨hqp,hd,_⟩ := Nat.mem_primeFactors.mp hm
      have hqc := hcl p hp q hqp hd
      by_contra! hn
      have hh' : p ≤ q := min'_le S q (mem_filter.mpr ⟨hqc,hn⟩)
      have := hqp.one_lt
      omega
    refine ⟨p,hp,hbad,?_,hsmall⟩
    intro u hu
    have hn : p ≠ u := by
      intro he
      subst u
      apply self_avoid (hc p hp).1
      change p ∣ F p
      rw [(local_eq (hc p hp).2).1]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hu) 3
    by_contra! hlt
    have hh := large_unused (hc p hp).1 (hc p hp).2 hu (lt_of_le_of_ne hlt hn)
    apply (not_le_of_gt hbad)
    calc
      _ ≤ 3 ^ ((∑ q ∈ kids p, (cone C q).card) + 1) :=
        Nat.pow_le_pow_right (by decide) (cone_split C p)
      _ = 3 * (∏ q ∈ kids p, 3 ^ (cone C q).card) := by
        rw [prod_pow_eq_pow_sum,pow_succ,mul_comm]
      _ ≤ _ := (Nat.mul_le_mul_left 3 (prod_le_prod' hsmall)).trans hh
  -- All vertices other than the root divide the product of the
  -- composite outputs. Two such outputs give at most the fourth
  -- power of the root, but each distinct factor costs at least 3^5.
  have many_internal {T : Finset ℕ} {m : ℕ} (hm : m ∈ T)
      (hw : ∀ q ∈ T, 243 ≤ q ∧ q ≤ m ∧ q.Prime ∧ q % 3 = 1)
      (hpar : ∀ q ∈ T, q ≠ m → ∃ p ∈ T, edge p q)
      (hbad : m < 3 ^ T.card) :
      3 ≤ (T.filter (fun p => ¬ (small p).Prime)).card := by
    let I := T.filter fun p => ¬ (small p).Prime
    let A := ∏ p ∈ I, small p
    have hpos : 0 < A := by
      apply prod_pos
      intro p hp
      obtain ⟨_,_,hpp,h3⟩ := hw p (mem_filter.mp hp).1
      exact hpp.pos.trans (local_growth h3 hpp.one_lt).1
    have hsub : T.erase m ⊆ A.primeFactors := by
      intro q hq
      obtain ⟨hne,ht⟩ := mem_erase.mp hq
      obtain ⟨p,hp,he⟩ := hpar q ht hne
      obtain ⟨hdiv,hh⟩ := mem_filter.mp (show q ∈ kids p from he)
      obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hdiv
      obtain ⟨_,_,hpp,h3⟩ := hw p hp
      have hpi : p ∈ I := by
        refine mem_filter.mpr ⟨hp,?_⟩
        intro hl
        have := (Nat.prime_dvd_prime_iff_eq hq' hl).mp hd
        have := (local_growth h3 hpp.one_lt).1
        have := hpp.one_lt
        omega
      exact Nat.mem_primeFactors.mpr ⟨hq',hd.trans (dvd_prod_of_mem _ hpi),hpos.ne'⟩
    have hm0 := (hw m hm).1
    have hm1 : 5 < T.card := by
      by_contra! h
      have := hbad.trans_le (Nat.pow_le_pow_right (by decide) h)
      norm_num at this
      omega
    by_contra! hI
    have h2 : I.card ≤ 2 := Nat.le_of_lt_succ hI
    have hupper : A ≤ m^4 := by
      calc
        _ ≤ ∏ _p ∈ I, m^2 := by
          apply prod_le_prod'
          intro p hp
          obtain ⟨_,hle,hpp,h3⟩ := hw p (mem_filter.mp hp).1
          exact (local_growth h3 hpp.one_lt).2.le.trans (Nat.pow_le_pow_left hle 2)
        _ = (m^2)^I.card := prod_const _
        _ ≤ (m^2)^2 := Nat.pow_le_pow_right (by positivity) h2
        _ = m^4 := (pow_mul m 2 2).symm
    have hlow : (3:ℕ)^(T.card*4) ≤ A := by
      calc
        _ ≤ 3^(5*(T.erase m).card) := Nat.pow_le_pow_right (by decide)
          (by rw [card_erase_of_mem hm]; omega)
        _ = ∏ _p ∈ T.erase m, 243 := by rw [pow_mul,prod_const]; rfl
        _ ≤ ∏ p ∈ T.erase m, p := prod_le_prod' fun p hp => (hw p (mem_erase.mp hp).2).1
        _ ≤ _ := Nat.le_of_dvd hpos
          ((prod_dvd_prod_of_subset _ _ (fun x => x) hsub).trans (Nat.prod_primeFactors_dvd A))
    rw [pow_mul] at hlow
    exact (not_le.mpr (Nat.pow_lt_pow_left hbad (by decide : 4 ≠ 0))) (hlow.trans hupper)
  have cone_sane {C : Finset ℕ} (hc : ∀ p ∈ C, p.Prime ∧ p % 3 = 1)
      (hb : ∀ p ∈ C, 243 ≤ p) {m : ℕ} (hm : m ∈ C)
      (hcl : ∀ p ∈ C, ∀ q : ℕ, q.Prime → q ∣ small p → q ∈ C) :
      m ∈ cone C m ∧
      (∀ q ∈ cone C m, 243 ≤ q ∧ q ≤ m ∧ q.Prime ∧ q % 3 = 1) ∧
      (∀ q ∈ cone C m, q ≠ m → ∃ p ∈ cone C m, edge p q) ∧
      (∀ x ∈ cone C m, ∀ q ∈ (small x).primeFactors,
        243 ≤ q ∧ (3*q ≤ 2*x+1 → q ∈ cone C m)) := by
    have mem {q : ℕ} (h : Relation.ReflTransGen edge m q) : q ∈ C ∧ q ≤ m := by
      induction h with
      | refl => exact ⟨hm,le_rfl⟩
      | @tail p q _ he ih =>
        obtain ⟨hdiv,hh⟩ := mem_filter.mp (show q ∈ kids p from he)
        obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hdiv
        have := hq.one_lt
        exact ⟨hcl p ih.1 q hq hd, (show q ≤ p by omega).trans ih.2⟩
    refine ⟨cone_mem.mpr ⟨hm,.refl⟩,?_,?_,?_⟩
    · intro q hq
      obtain ⟨ht,he⟩ := cone_mem.mp hq
      exact ⟨hb q ht,(mem he).2,hc q ht⟩
    · intro q hq hn
      obtain ⟨p,hp,he⟩ := ((cone_mem.mp hq).2.cases_tail).resolve_left hn
      exact ⟨p,cone_mem.mpr ⟨(mem hp).1,hp⟩,he⟩
    · intro p hp q hq
      obtain ⟨ht,he⟩ := cone_mem.mp hp
      have hcq := hcl p ht q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
      exact ⟨hb q hcq,fun hh => cone_mem.mpr ⟨hcq,he.tail (mem_filter.mpr ⟨hq,hh⟩)⟩⟩
  obtain ⟨m,hm,hbad,hend,_⟩ := first_obstruction hc hne hcl hcap
  obtain ⟨hmem,hw,hpar,hkid⟩ := cone_sane hc hb hm hcl
  have hcnt := many_internal hmem hw hpar hbad
  let T := cone C m
  -- Count prime and composite outputs separately, then multiply
  -- the two bounds and take square roots.
  have he : ∀ q ∈ T, q ≠ m → ∃ p ∈ T, q ∈ (small p).primeFactors ∧ 3*q ≤ 2*p+1 := by
    intro q hq hn
    obtain ⟨p,hp,h⟩ := hpar q hq hn
    exact ⟨p,hp,mem_filter.mp h⟩
  have h₃ : 9 ^ (T.filter fun p => (small p).Prime).card ≤ m :=
    h₁ m T hmem hw he hkid hend hcnt
  have h₄ : 9 ^ (T.filter fun p => ¬ (small p).Prime).card ≤ m :=
    h₂ m T hmem hw he hkid hend hcnt
  have hpow := Nat.mul_le_mul h₃ h₄
  rw [← pow_add, card_filter_add_card_filter_not,← pow_two,
    show (9:ℕ) = 3^2 by decide, ← pow_mul, mul_comm 2, pow_mul] at hpow
  exact (not_le.mpr (Nat.pow_lt_pow_left hbad (by decide : 2 ≠ 0))) hpow

-- The fixed orbit contains a nonempty subset of primes 1 modulo 3
-- closed under the prime factors of h. The two paths from 5419
-- adapt seven_absent by @MonMothma1ABY. No sigma equality is assumed.
set_option maxHeartbeats 5000000 in
lemma orbit_contradiction (hbig : Nat.Prime 3737657091169) (h₁ : H1) (h₂ : H2) :
    ∀ d : ℕ, d.Prime → 37 ≤ d →
      let G := fun p : ℕ => ∑ i ∈ range (if p = 3 then d else 3), p^i
      let step := fun T : Finset ℕ => T ∪ (∏ p ∈ T, G p).primeFactors
      ∀ k : ℕ, let Z := step^[k] {3}
               step Z = Z → ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q^3 ∣ ∏ p ∈ Z, G p := by
  let g (d p : ℕ) : ℕ := ∑ i ∈ range (if p = 3 then d else 3), p^i
  let step (d : ℕ) (T : Finset ℕ) := T ∪ (∏ p ∈ T, g d p).primeFactors
  let hit (d : ℕ) (T : Finset ℕ) := ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q^3 ∣ ∏ p ∈ T, g d p
  let core (T : Finset ℕ) := T.filter fun q => q.Prime ∧ q % 3 = 1
  have g_eq (d p : ℕ) (h : p ≠ 3) : g d p = (p^2+p+1) := by
    simp [g, h, sum_range_succ]
    ring
  have g_pos {d : ℕ} (hd : 0 < d) (p : ℕ) : 0 < g d p := by
    apply sum_pos' (fun _ _ => by omega)
    exact ⟨0, mem_range.mpr (by split <;> omega), by simp⟩
  have seed (d k : ℕ) : 3 ∈ (step d)^[k] {3} := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  have fixed {d : ℕ} {T : Finset ℕ} (hd : 0 < d) (hs : step d T = T)
      {p q : ℕ} (hp : p ∈ T) (hq : q.Prime) (hv : q ∣ g d p) : q ∈ T := by
    have hh : q ∈ (∏ x ∈ T, g d x).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hv.trans (dvd_prod_of_mem _ hp),
        (prod_pos (fun i _ => g_pos hd i)).ne'⟩
    exact hs ▸ (show q ∈ step d T from mem_union_right _ hh)
  have follow {d : ℕ} {T : Finset ℕ} (hd : 0 < d) (hs : step d T = T)
      (p q : ℕ) (hp : p ∈ T) (hn : p ≠ 3) (hq : q.Prime) (hv : q ∣ (p^2+p+1)) : q ∈ T := by
    exact fixed hd hs hp hq (by rw [g_eq _ _ hn]; exact hv)
  have from5419 {d : ℕ} {T : Finset ℕ} (hd : 0 < d) (hs : step d T = T)
      (h : 5419 ∈ T) : hit d T := by
    have next := follow hd hs
    have h31 := next 5419 31 h (by decide) (by norm_num) (by decide)
    have h331 := next 31 331 h31 (by decide) (by norm_num) (by decide)
    have h313 := next 5419 313 h (by decide) (by norm_num) (by decide)
    have h181 := next 313 181 h313 (by decide) (by norm_num) (by decide)
    have h79 := next 181 79 h181 (by decide) (by norm_num) (by decide)
    have hsub : ({79,331} : Finset ℕ) ⊆ T := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨h79,h331⟩
    refine ⟨7,by norm_num,by decide,dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (g d) hsub)⟩
    rw [prod_pair (by decide : (79:ℕ) ≠ 331),g_eq _ _ (by decide),g_eq _ _ (by decide)]
    decide
  have from19 {d : ℕ} {T : Finset ℕ} (hd : 0 < d) (hs : step d T = T)
      (h : 19 ∈ T) : hit d T := by
    have h127 := follow hd hs 19 127 h (by decide) (by norm_num) (by decide)
    exact from5419 hd hs (follow hd hs 127 5419 h127 (by decide) (by norm_num) (by decide))
  have from7 {d : ℕ} {T : Finset ℕ} (hd : 0 < d) (hs : step d T = T)
      (h : 7 ∈ T) : hit d T :=
    from19 hd hs (follow hd hs 7 19 h (by decide) (by norm_num) (by decide))
  have from31 {d : ℕ} {T : Finset ℕ} (hd : 0 < d) (hs : step d T = T)
      (h : 31 ∈ T) : hit d T := by
    have h331 := follow hd hs 31 331 h (by decide) (by norm_num) (by decide)
    exact from7 hd hs (follow hd hs 331 7 h331 (by decide) (by norm_num) (by decide))
  have root_factor {d : ℕ} (hd : 37 ≤ d) : ∃ p, p.Prime ∧ p ≠ 3 ∧ p ∣ g d 3 := by
    have htv : g d 3 * 2 + 1 = 3^d := by
      have he := geom_sum_mul_of_one_le (show 1 ≤ (3:ℕ) by decide) d
      have hh : 0 < (3:ℕ)^d := by positivity
      simp only [g, if_true]
      omega
    have hl := Nat.pow_le_pow_right (show 0 < (3:ℕ) by decide) (show 2 ≤ d by omega)
    obtain ⟨p,hp,hv⟩ := Nat.exists_prime_and_dvd (show g d 3 ≠ 1 by omega)
    refine ⟨p,hp,?_,hv⟩
    intro he
    subst p
    have : 3 ∣ (3:ℕ)^d := dvd_pow_self 3 (by omega)
    omega
  have core_mem {q : ℕ} {T : Finset ℕ} :
      q ∈ core T ↔ q ∈ T ∧ q.Prime ∧ q % 3 = 1 := by simp [core]
  have child {d p : ℕ} {T : Finset ℕ} (hd : 0 < d) (hs : step d T = T)
      (hp : p ∈ T) (hn : p ≠ 3) (h1 : 1 < p) : (core T).Nonempty := by
    have h : ∃ q, q.Prime ∧ q ≠ 3 ∧ q ∣ (p^2+p+1) := by
      by_cases hm : p % 3 = 1
      · obtain ⟨q,hq,hv⟩ := Nat.exists_prime_and_dvd (show ((p^2+p+1)/3) ≠ 1 from
          (lt_trans h1 (small_growth hm h1).1).ne')
        obtain ⟨he,h3⟩ := small_eq hm
        refine ⟨q,hq,?_,he.symm ▸ (dvd_mul_of_dvd_right hv 3)⟩
        rintro rfl
        omega
      obtain ⟨q,hq,hv⟩ := Nat.exists_prime_and_dvd (show (p^2+p+1) ≠ 1 by omega)
      refine ⟨q,hq,?_,hv⟩
      rintro rfl
      rw [Nat.dvd_iff_mod_eq_zero,pow_two,Nat.add_mod,Nat.add_mod (p*p),Nat.mul_mod] at hv
      rcases (show p%3 = 0 ∨ p%3 = 2 by omega) with hb|hb <;> rw [hb] at hv <;> norm_num at hv
    obtain ⟨q,hq,hne,hv⟩ := h
    exact ⟨q,core_mem.mpr ⟨follow hd hs p q hp hn hq hv,hq,split_prime hq hne hv⟩⟩
  have core_nonempty {d : ℕ} {T : Finset ℕ} (hd : 37 ≤ d) (hs : step d T = T)
      (h3 : 3 ∈ T) : (core T).Nonempty := by
    obtain ⟨p,hp,hp3,hv⟩ := root_factor hd
    have h0 : 0 < d := by omega
    exact child h0 hs (fixed h0 hs h3 hp hv) hp3 hp.one_lt
  have core_closed {d : ℕ} {T : Finset ℕ} (hd : 0 < d) (hs : step d T = T)
      {p q : ℕ} (hp : p ∈ core T) (hq : q.Prime) (hv : q ∣ ((p^2+p+1)/3)) : q ∈ core T := by
    obtain ⟨hm,_,hp3⟩ := core_mem.mp hp
    obtain ⟨he,h3⟩ := small_eq hp3
    have hn : q ≠ 3 := by rintro rfl; omega
    have hqF : q ∣ (p^2+p+1) := by rw [he]; exact dvd_mul_of_dvd_right hv _
    exact core_mem.mpr ⟨follow hd hs p q hm (by omega) hq hqF,hq,split_prime hq hn hqF⟩
  have cap {d : ℕ} {T : Finset ℕ} (hno : ¬ hit d T) (q : ℕ) (hq : q ∈ core T) :
      (∏ p ∈ core T, ((p^2+p+1)/3)).factorization q ≤ 2 := by
    have hpos (p : ℕ) (hp : p ∈ core T) : ((p^2+p+1)/3) ≠ 0 := by
      obtain ⟨_,hp',hm⟩ := core_mem.mp hp
      exact (lt_trans hp'.pos (small_growth hm hp'.one_lt).1).ne'
    obtain ⟨_,hqp,hqm⟩ := core_mem.mp hq
    by_contra! hh
    have hd := (hqp.pow_dvd_iff_le_factorization (prod_ne_zero_iff.mpr hpos)).mpr
      (show 3 ≤ (∏ p ∈ core T, ((p^2+p+1)/3)).factorization q by omega)
    apply hno
    refine ⟨q,hqp,by omega,hd.trans ?_⟩
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (g d) (show core T ⊆ T from filter_subset _ _))
    apply prod_dvd_prod_of_dvd
    intro p hp
    have hm := (core_mem.mp hp).2.2
    rw [g_eq d p (by omega)]
    exact dvd_trans (Nat.dvd_mul_left _ 3) (dvd_of_eq (small_eq hm).1.symm)
  -- Check the small primes via short paths ending at 7.
  -- The primality of 3737657091169 is the parent's cert_big.
  have small_list (hbig : Nat.Prime 3737657091169) {d : ℕ} {T : Finset ℕ}
      (hd : 0 < d) (hs : step d T = T) (hno : ¬ hit d T) :
      ∀ p ∈ core T, 243 ≤ p := by
    have back (q r : ℕ) (hr : r ∉ T) (hn : q ≠ 3) (hrp : r.Prime)
        (h : r ∣ (q^2+q+1)) : q ∉ T :=
      fun hq => hr (follow hd hs q r hq hn hrp h)
    have n7 : 7 ∉ T := fun h => hno (from7 hd hs h)
    have n19 : 19 ∉ T := fun h => hno (from19 hd hs h)
    have n31 : 31 ∉ T := fun h => hno (from31 hd hs h)
    have n5419 : 5419 ∉ T := fun h => hno (from5419 hd hs h)
    have n127 := back 127 5419 n5419 (by decide) (by norm_num) (by decide)
    have n331 := back 331 7 n7 (by decide) (by norm_num) (by decide)
    have n79 := back 79 7 n7 (by decide) (by norm_num) (by decide)
    have n181 := back 181 79 n79 (by decide) (by norm_num) (by decide)
    have n3737657091169 := back 3737657091169 181 n181 (by decide) (by norm_num) (by decide)
    have n3348577 := back 3348577 3737657091169 n3737657091169 (by decide) hbig (by decide)
    have n3169 := back 3169 3348577 n3348577 (by decide) (by norm_num) (by decide)
    have n97 := back 97 3169 n3169 (by decide) (by norm_num) (by decide)
    have n61 := back 61 97 n97 (by decide) (by norm_num) (by decide)
    have n13 := back 13 61 n61 (by decide) (by norm_num) (by decide)
    have n37 := back 37 7 n7 (by decide) (by norm_num) (by decide)
    have n433 := back 433 37 n37 (by decide) (by norm_num) (by decide)
    have n631 := back 631 433 n433 (by decide) (by norm_num) (by decide)
    have n1801 := back 1801 7 n7 (by decide) (by norm_num) (by decide)
    have n3571 := back 3571 13 n13 (by decide) (by norm_num) (by decide)
    have n8269 := back 8269 7 n7 (by decide) (by norm_num) (by decide)
    have n13267 := back 13267 7 n7 (by decide) (by norm_num) (by decide)
    have n16651 := back 16651 19 n19 (by decide) (by norm_num) (by decide)
    have n19441 := back 19441 7 n7 (by decide) (by norm_num) (by decide)
    have htable : ∀ t : Fin 243, t.val.Prime → t.val % 3 = 1 →
        7 ∣ (t.val^2+t.val+1) ∨ 13 ∣ (t.val^2+t.val+1) ∨ 19 ∣ (t.val^2+t.val+1) ∨
          61 ∣ (t.val^2+t.val+1) ∨ 79 ∣ (t.val^2+t.val+1) ∨ 97 ∣ (t.val^2+t.val+1) ∨
          127 ∣ (t.val^2+t.val+1) ∨ 331 ∣ (t.val^2+t.val+1) ∨ 5419 ∣ (t.val^2+t.val+1) ∨
          631 ∣ (t.val^2+t.val+1) ∨ 1801 ∣ (t.val^2+t.val+1) ∨ 3571 ∣ (t.val^2+t.val+1) ∨
          8269 ∣ (t.val^2+t.val+1) ∨ 13267 ∣ (t.val^2+t.val+1) ∨ 16651 ∣ (t.val^2+t.val+1) ∨
          19441 ∣ (t.val^2+t.val+1) ∨ 3169 ∣ (t.val^2+t.val+1) := by
      decide +kernel
    intro p hp
    by_contra! hl
    obtain ⟨hpm,hpp,hm⟩ := core_mem.mp hp
    have hdiv := htable ⟨p,hl⟩ hpp hm
    have hne3 : p ≠ 3 := by omega
    rcases hdiv with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16
    · exact back p 7 n7 hne3 (by norm_num) h0 hpm
    · exact back p 13 n13 hne3 (by norm_num) h1 hpm
    · exact back p 19 n19 hne3 (by norm_num) h2 hpm
    · exact back p 61 n61 hne3 (by norm_num) h3 hpm
    · exact back p 79 n79 hne3 (by norm_num) h4 hpm
    · exact back p 97 n97 hne3 (by norm_num) h5 hpm
    · exact back p 127 n127 hne3 (by norm_num) h6 hpm
    · exact back p 331 n331 hne3 (by norm_num) h7 hpm
    · exact back p 5419 n5419 hne3 (by norm_num) h8 hpm
    · exact back p 631 n631 hne3 (by norm_num) h9 hpm
    · exact back p 1801 n1801 hne3 (by norm_num) h10 hpm
    · exact back p 3571 n3571 hne3 (by norm_num) h11 hpm
    · exact back p 8269 n8269 hne3 (by norm_num) h12 hpm
    · exact back p 13267 n13267 hne3 (by norm_num) h13 hpm
    · exact back p 16651 n16651 hne3 (by norm_num) h14 hpm
    · exact back p 19441 n19441 hne3 (by norm_num) h15 hpm
    · exact back p 3169 n3169 hne3 (by norm_num) h16 hpm
  intro d _ hd
  change ∀ k : ℕ, step d ((step d)^[k] {3}) = (step d)^[k] {3} → hit d ((step d)^[k] {3})
  intro k hs
  let T := (step d)^[k] {3}
  have hd0 : 0 < d := by omega
  by_contra hn
  apply tree_limit h₁ h₂ (C := core T) (fun _ h => (core_mem.mp h).2)
    (small_list hbig hd0 hs hn) (core_nonempty hd hs (seed d k))
  · exact fun _ hp _ hq hdv => core_closed hd0 hs hp hq hdv
  · exact cap hn

theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1.H1 := by
  exact orbit_contradiction OMA.R_oeis_a193072_R2_H2_R1_H2_R1.cert_big

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1
