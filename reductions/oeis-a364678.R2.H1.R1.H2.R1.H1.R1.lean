import OMAReductions.R_oeis_a364678_R2_H1_R1_H2_R1

-- Reduction oeis-a364678.R2.H1.R1.H2.R1.H1.R1
-- Source: https://oeis.org/A364678 (Brian Kehrig), A023193
-- Credit: Sudharsan Rajendiran for the statement and @josephabickel for the step.
-- Credit: @Hiphex for the sparse residue and totient arguments adapted below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a364678.R2.lean
-- Credit: @kumagi for this reduction.

namespace OMA.R_oeis_a364678_R2_H1_R1_H2_R1_H1_R1
open OMA.R_oeis_a364678_R2_H1_R1_H2_R1 hiding H1 H2 main
open Finset OMA.S_oeis_a364678
open Real
open scoped Classical

/-- The squarefree reciprocal weights have an explicit logarithmic moment. -/
lemma moment (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (L : ℝ) :
    ∑ T ∈ S.powerset, (L - log (↑(∏ p ∈ T, p) : ℝ)) / (↑(∏ p ∈ T, p) : ℝ) =
    (∏ p ∈ S, (1 + 1/(p : ℝ))) * (L - ∑ p ∈ S, log (p : ℝ) / (p+1)) := by
  induction S using Finset.induction_on generalizing L with
  | empty => simp
  | @insert p S hp ih =>
    have hp' : 0 < (p : ℝ) := by exact_mod_cast (hs p (mem_insert_self ..)).pos
    have hS : ∀ q ∈ S, Nat.Prime q := fun q h => hs q (mem_insert_of_mem h)
    rw [sum_powerset_insert hp, prod_insert hp, sum_insert hp, ih hS L]
    have he : (∑ T ∈ S.powerset,
        (L - log (↑(∏ q ∈ insert p T, q) : ℝ)) / (↑(∏ q ∈ insert p T, q) : ℝ)) =
        (∑ T ∈ S.powerset,
        (L - log p - log (↑(∏ q ∈ T, q) : ℝ)) / (↑(∏ q ∈ T, q) : ℝ)) / (p : ℝ) := by
      rw [sum_div]
      refine sum_congr rfl fun T hT => ?_
      have h := mem_powerset.mp hT
      have ht : p ∉ T := fun e => hp (h e)
      have hd : 0 < ∏ q ∈ T, q := prod_pos fun q hq => (hS q (h hq)).pos
      rw [prod_insert ht, Nat.cast_mul, log_mul hp'.ne' (by positivity)]
      ring
    rw [he, ih hS]
    have : 0 < (p : ℝ)+1 := by positivity
    field_simp
    ring

/-- Compare the first Legendre term at N² with the prime's contribution. -/
lemma log_budget (S : Finset ℕ) (N : ℕ) (hn : 1 < N)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ N) :
    ∑ p ∈ S, log (p : ℝ) / (p+1) ≤ 2 * log N := by
  let M := N^2
  have hm : 0 < M := by unfold M; positivity
  have hl : N ≤ M := by unfold M; nlinarith
  have hh : S ⊆ M.factorial.primeFactors := by
    intro p h
    obtain ⟨hp,he⟩ := hs p h
    exact Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_factorial.mpr (he.trans hl),M.factorial_ne_zero⟩
  have ht : ∏ p ∈ M.factorial.primeFactors, p ^ M.factorial.factorization p = M.factorial := by
    exact Nat.prod_factorization_pow_eq_self M.factorial_ne_zero
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < M by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, log (↑(p ^ M.factorial.factorization p) : ℝ) := by
      refine sum_le_sum fun p h => ?_
      obtain ⟨hp,hle⟩ := hs p h
      have hd : M/p ≤ M.factorial.factorization p := by
        rw [Nat.factorization_factorial hp (show Nat.log p M < Nat.log p M + 2 by omega)]
        simpa using single_le_sum (f := fun i : ℕ => M/p^i) (s := Ico 1 (Nat.log p M+2))
          (fun i _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p M+2) by simp)
      have hd' : p ≤ M/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by unfold M; nlinarith)
      have hu : M ≤ M.factorial.factorization p * (p+1) := by
        have := Nat.mod_add_div M p
        have := Nat.mod_lt M hp.pos
        nlinarith
      rw [Nat.cast_pow p, log_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have hv : (M : ℝ) ≤ (M.factorial.factorization p : ℝ) * (p+1) := by exact_mod_cast hu
      have hw := log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast hp.one_lt.le)
      nlinarith [mul_le_mul_of_nonneg_right hv hw]
    _ ≤ ∑ p ∈ M.factorial.primeFactors, log (↑(p ^ M.factorial.factorization p) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hh fun p h _ => log_nonneg (by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.pos_of_mem_primeFactors h).ne'))
    _ = log M.factorial := by
      rw [← log_prod (fun p h => by
        have := Nat.pos_of_mem_primeFactors h
        positivity), ← Nat.cast_prod, ht]
    _ ≤ log (↑(M^M) : ℝ) := log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow M)
    _ = _ := by rw [Nat.cast_pow, log_pow]; unfold M; rw [Nat.cast_pow, log_pow]; norm_num

/-- The positive part of the weighted sum is supported on d ≤ N⁴.
Squarefree products are distinct, so a harmonic sum bounds it. -/
lemma squarefree_estimate (S : Finset ℕ) (N : ℕ) (hn : 1 < N)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ N) :
    ∏ p ∈ S, (1 + 1/(p : ℝ)) ≤ 2 * (1 + 4 * log N) := by
  let D := fun T : Finset ℕ => ∏ p ∈ T, p
  let A := S.powerset.filter fun T => D T ≤ N^4
  let L := 4 * log N
  have hp (T : Finset ℕ) (ht : T ∈ S.powerset) (p : ℕ) (h : p ∈ T) : p.Prime :=
    (hs p (mem_powerset.mp ht h)).1
  have hd (T : Finset ℕ) (ht : T ∈ S.powerset) : 0 < D T :=
    prod_pos fun p h => (hp T ht p h).pos
  have hlog : log (↑(N^4) : ℝ) = L := by rw [Nat.cast_pow,log_pow]; norm_num [L]
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hn)
  have hL : 0 < L := by unfold L; positivity
  have hi : Set.InjOn D A := by
    intro T ht U hu he
    have h := congrArg Nat.primeFactors he
    unfold D at h
    rwa [Nat.primeFactors_prod (hp T (mem_filter.mp ht).1),
      Nat.primeFactors_prod (hp U (mem_filter.mp hu).1)] at h
  have hj : A.image D ⊆ Icc 1 (N^4) := by
    intro d h
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr ⟨hd T (mem_filter.mp hT).1,(mem_filter.mp hT).2⟩
  have ha : ∑ T ∈ A, (D T : ℝ)⁻¹ ≤ 1 + L := by
    have hh := harmonic_le_one_add_log (N^4)
    rw [hlog,harmonic_eq_sum_Icc] at hh
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
    apply le_trans _ hh
    rw [← sum_image hi (f := fun d : ℕ => (d : ℝ)⁻¹)]
    exact sum_le_sum_of_subset_of_nonneg hj (by intros; positivity)
  apply le_of_mul_le_mul_right _ (show 0 < 2 * log (N : ℝ) by positivity)
  calc
    _ ≤ (∏ p ∈ S, (1 + 1/(p : ℝ))) * (L - ∑ p ∈ S, log (p : ℝ) / (p+1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold L
      linarith [log_budget S N hn hs]
    _ = ∑ T ∈ S.powerset, (L - log (D T)) / (D T : ℝ) :=
      (moment S (fun p h => (hs p h).1) L).symm
    _ ≤ ∑ T ∈ S.powerset, if D T ≤ N^4 then L * (D T : ℝ)⁻¹ else 0 := by
      refine sum_le_sum fun T h => ?_
      split_ifs with he
      · rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ (log_nonneg (by exact_mod_cast hd T h)))
          (by positivity)
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      rw [sub_nonpos, ← hlog]
      exact log_le_log (by positivity) (by exact_mod_cast le_of_not_ge he)
    _ = L * ∑ T ∈ A, (D T : ℝ)⁻¹ := by rw [← sum_filter, mul_sum]
    _ ≤ L * (1 + L) := mul_le_mul_of_nonneg_left ha hL.le
    _ = _ := by unfold L; ring

lemma correction (N : ℕ) (hn : 1 ≤ N) :
    ∏ p ∈ Icc 2 N, ((p : ℝ)^2 / (p^2-1)) = 2 * N / ((N : ℝ)+1) := by
  induction N, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show Icc 2 (n+1) = insert (n+1) (Icc 2 n) by ext; simp; omega,
      prod_insert (by simp), ih, Nat.cast_add, Nat.cast_one]
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h' : 0 < ((n : ℝ)+1)^2-1 := by nlinarith
    field_simp
    ring

/-- Elementary finite upper bound for the Mertens product. -/
theorem prime_ratio (S : Finset ℕ) (N : ℕ) (hn : 1 < N)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ N) :
    ∏ p ∈ S, ((p : ℝ)/(p-1)) ≤ 4 * (1 + 4 * log N) := by
  have hi : S ⊆ Icc 2 N := fun p h => mem_Icc.mpr ⟨(hs p h).1.two_le,(hs p h).2⟩
  have hc : ∏ p ∈ S, ((p : ℝ)^2 / (p^2-1)) ≤ 2 := by
    calc
      _ ≤ ∏ p ∈ Icc 2 N, ((p : ℝ)^2 / (p^2-1)) := by
        apply prod_le_prod_of_subset_of_one_le hi
        · intro p h
          have h' : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (hi h)).1
          exact div_nonneg (sq_nonneg _) (by nlinarith)
        intro p h _
        have h' : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp h).1
        exact (one_le_div (by nlinarith)).mpr (by linarith)
      _ ≤ 2 := by rw [correction N hn.le, div_le_iff₀ (by positivity)]; linarith
  calc
    _ = (∏ p ∈ S, (1 + 1/(p : ℝ))) * ∏ p ∈ S, ((p : ℝ)^2 / (p^2-1)) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have h' : (2:ℝ) ≤ p := by exact_mod_cast (hs p h).1.two_le
      have : 0 < (p : ℝ)^2-1 := by nlinarith
      have : 0 < (p : ℝ)-1 := by linarith
      field_simp
      ring
    _ ≤ (∏ p ∈ S, (1 + 1/(p : ℝ))) * 2 := mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ _ := by linarith [squarefree_estimate S N hn hs]

lemma sieve (C P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    ∃ T ⊆ C, (∏ p ∈ P, (p-1))*C.card ≤ (∏ p ∈ P, p)*T.card ∧
      ∀ p ∈ P, ∃ r < p, ∀ x ∈ T, x%p ≠ r := by
  induction P using Finset.induction_on with
  | empty => exact ⟨C,Subset.rfl,by simp,by simp⟩
  | @insert p P h ih =>
    obtain ⟨A,ha,hl,hr⟩ := ih (fun q hq => hp q (mem_insert_of_mem hq))
    obtain ⟨T,ht,hm,hw⟩ := discard A p (hp p (mem_insert_self ..)).pos
    refine ⟨T,ht.trans ha,?_,?_⟩
    · rw [prod_insert h,prod_insert h, mul_assoc]
      calc
        _ ≤ (p-1)*((∏ q ∈ P, q)*A.card) := Nat.mul_le_mul_left _ hl
        _ = (∏ q ∈ P, q)*((p-1)*A.card) := by ring
        _ ≤ (∏ q ∈ P, q)*(p*T.card) := Nat.mul_le_mul_left _ hm
        _ = _ := by ring
    intro q hq
    rcases mem_insert.mp hq with rfl|he
    · exact hw
    obtain ⟨r,hr,he⟩ := hr q he
    exact ⟨r,hr,fun x hx => he x (ht hx)⟩

/-- Sieve the reduced residues only at the primes still missing.
The cost of a prime dividing n is charged just once. -/
lemma joint (n m : ℕ) (hn : 1 < n) (h : a n ≤ m) (U : Finset ℕ)
    (hu : n.primeFactors ⊆ U) (hp : ∀ p ∈ U, Nat.Prime p)
    (hf : ∀ p : ℕ, p.Prime → p ≤ m+1 → p ∈ U) :
    n * (∏ p ∈ U, (p-1)) ≤ m * (∏ p ∈ U, p) := by
  let C := (range n).filter (fun x => n.Coprime x)
  let P := U \ n.primeFactors
  obtain ⟨T,hT,hl,hr⟩ := sieve C P (fun p h => hp p (mem_sdiff.mp h).1)
  have ht : T.card ≤ m := by
    by_contra! hm
    obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (show m+1 ≤ T.card by omega)
    have had : Admissible S := by
      apply admissible_small S (m+1) hc.le
      intro q hq hle
      by_cases hd : q ∣ n
      · refine ⟨0,hq.pos,fun x hx he => ?_⟩
        exact hq.ne_one (Nat.eq_one_of_dvd_coprimes (mem_filter.mp (hT (hS hx))).2 hd
          (Nat.dvd_of_mod_eq_zero he))
      obtain ⟨r,hlt,hh⟩ := hr q (mem_sdiff.mpr ⟨hf q hq hle,
        fun hh => hd (Nat.mem_primeFactors.mp hh).2.1⟩)
      exact ⟨r,hlt,fun x hx => hh x (hS hx)⟩
    have hs : S ⊆ Ioo 0 n := by
      intro x hx
      have hi := mem_filter.mp (hT (hS hx))
      have h0 : 0 < x := by
        by_contra! h
        have : x=0 := by omega
        simp [this,Nat.Coprime] at hi
        omega
      exact mem_Ioo.mpr ⟨h0,mem_range.mp hi.1⟩
    have := lower hs (fun x hx => (mem_filter.mp (hT (hS hx))).2.symm) had
    omega
  have he : C.card = n.totient := (Nat.totient_eq_card_coprime n).symm
  rw [he] at hl
  rw [← prod_sdiff hu (f := fun p => p-1), ← prod_sdiff hu (f := fun p => p)]
  calc
    _ = (∏ p ∈ P, (p-1)) * (n * ∏ p ∈ n.primeFactors, (p-1)) := by unfold P; ring
    _ = ((∏ p ∈ P, (p-1))*n.totient) * ∏ p ∈ n.primeFactors, p := by
      rw [← Nat.totient_mul_prod_primeFactors, mul_assoc]
    _ ≤ ((∏ p ∈ P, p)*m) * ∏ p ∈ n.primeFactors, p :=
      Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left _ ht))
    _ = _ := by unfold P; ring

/-- Adding composite factors can only increase the ratio.
For the full interval the product telescopes. -/
lemma coarse (t : ℕ) (ht : 1 ≤ t) (S : Finset ℕ) (h : ∀ p ∈ S, 2 ≤ p ∧ p ≤ t) :
    (∏ p ∈ S, p) ≤ t * ∏ p ∈ S, (p-1) := by
  induction t, ht using Nat.le_induction generalizing S with
  | base =>
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by have := h p hp; omega
    simp [he]
  | succ t ht ih =>
    by_cases hh : t+1 ∈ S
    · have hh' := ih (S.erase (t+1)) (by
        intro p hp
        obtain ⟨hne,hp⟩ := mem_erase.mp hp
        have := h p hp
        omega)
      rw [← mul_prod_erase S (fun p => p) hh, ← mul_prod_erase S (fun p => p-1) hh,
        Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _ hh'
    exact (ih S (fun p hp => by
      have := h p hp
      have : p ≠ t+1 := by rintro rfl; contradiction
      omega)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- A computable upper limit using primes through m+1 only.
The cofactor after removing the large primes costs at least one,
so the product of their predecessors is at most m(m+1). Hence
there is at most one prime above m+1. -/
theorem cap {n m : ℕ} (hn : 1 < n) (h : a n ≤ m) :
    let B := (m+1).factorial.primeFactors
    n ≤ (m * (∏ p ∈ B, p) * (m+2)) / ((∏ p ∈ B, (p-1)) * (m+1)) := by
  intro B
  let E := n.primeFactors \ B
  have hB (p : ℕ) (h : p ∈ B) := Nat.prime_of_mem_primeFactors h
  have hE (p : ℕ) (h : p ∈ E) := Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  have he : 0 < ∏ p ∈ E, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hE p hp).one_lt
  have hb : 0 < ∏ p ∈ B, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hB p hp).one_lt
  have hu : n.primeFactors ⊆ E ∪ B := by
    intro p hp
    by_cases h : p ∈ B
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have hi : Disjoint E B := sdiff_disjoint
  have hj := joint n m hn h (E ∪ B) hu (fun p hp => (mem_union.mp hp).elim (hE p) (hB p))
    (fun p hp hl => mem_union_right _ (Nat.mem_primeFactors.mpr
      ⟨hp,hp.dvd_factorial.mpr hl,Nat.factorial_ne_zero _⟩))
  rw [prod_union hi, prod_union hi] at hj
  obtain ⟨c,hc⟩ := (prod_dvd_prod_of_subset E n.primeFactors (fun p => p) sdiff_subset).trans
    (Nat.prod_primeFactors_dvd n)
  have hpos : 0 < ∏ p ∈ E, p := prod_pos fun p hp => (hE p hp).pos
  have hc' : 0 < c := by
    by_contra! hh
    have : c = 0 := by omega
    rw [this,mul_zero] at hc
    omega
  have hcost : (∏ p ∈ E, (p-1)) * (∏ p ∈ B, (p-1)) ≤ m * (∏ p ∈ B, p) := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    apply le_trans _ (show n * ((∏ p ∈ E, (p-1)) * (∏ p ∈ B, (p-1))) ≤
        (∏ p ∈ E, p) * (m * (∏ p ∈ B, p)) by rw [mul_left_comm _ m]; exact hj)
    exact Nat.mul_le_mul_right _ (hc.symm ▸ Nat.le_mul_of_pos_right _ hc')
  have hsmall : (∏ p ∈ E, (p-1)) ≤ m * (m+1) := by
    apply Nat.le_of_mul_le_mul_right _ hb
    rw [mul_assoc m]
    exact hcost.trans (Nat.mul_le_mul_left _ (coarse (m+1) (by omega) B fun p hp =>
      ⟨(hB p hp).two_le, (hB p hp).dvd_factorial.mp (Nat.mem_primeFactors.mp hp).2.1⟩))
  have hlarge (p : ℕ) (hp : p ∈ E) : m+2 ≤ p := by
    by_contra! hl
    exact (mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr ⟨hE p hp,
      (hE p hp).dvd_factorial.mpr (by omega),Nat.factorial_ne_zero _⟩)
  have hcard : E.card ≤ 1 := by
    have ha : (m+1)^E.card ≤ ∏ p ∈ E, (p-1) := by
      rw [← prod_const]
      exact prod_le_prod (by intros; omega) fun p hp => by have := hlarge p hp; omega
    by_contra! hl
    have := (Nat.pow_le_pow_right (by omega : 0 < m+1) (by omega : 2 ≤ E.card)).trans
      (ha.trans hsmall)
    nlinarith
  have hex : (∏ p ∈ E, p) * (m+1) ≤ (∏ p ∈ E, (p-1)) * (m+2) := by
    rcases Nat.eq_zero_or_pos E.card with hz|hz
    · rw [card_eq_zero.mp hz]; simp
    obtain ⟨p,heq⟩ := card_eq_one.mp (show E.card = 1 by omega)
    have := hlarge p (heq ▸ mem_singleton_self p)
    rw [heq,prod_singleton,prod_singleton,Nat.sub_mul,one_mul,Nat.le_sub_iff_add_le (by nlinarith)]
    nlinarith
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  apply Nat.le_of_mul_le_mul_left _ he
  calc
    _ = n * ((∏ p ∈ E, (p-1)) * ∏ p ∈ B, (p-1)) * (m+1) := by ring
    _ ≤ m * ((∏ p ∈ E, p) * ∏ p ∈ B, p) * (m+1) := Nat.mul_le_mul_right _ hj
    _ = (m * ∏ p ∈ B, p) * ((∏ p ∈ E, p) * (m+1)) := by ring
    _ ≤ (m * ∏ p ∈ B, p) * ((∏ p ∈ E, (p-1)) * (m+2)) :=
      Nat.mul_le_mul_left _ hex
    _ = _ := by ring

/-- The shift need only be taken modulo the product of the primes
through t which do not divide n. -/
theorem small_shift (n t k : ℕ) (hk : k ≤ t) :
    let P := t.factorial.primeFactors \ n.primeFactors
    let Q := ∏ p ∈ P, p
    k ≤ a n ↔ ∃ b < Q,
      k ≤ ((Ioo 0 n).filter fun x : ℕ => x.Coprime n ∧ (b+x).Coprime Q).card := by
  intro P Q
  have hp (p : ℕ) (h : p ∈ P) := Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  have hQ : 0 < Q := prod_pos fun p h => (hp p h).pos
  have he : Q.primeFactors = P := Nat.primeFactors_prod hp
  constructor
  · intro h
    obtain ⟨S,hs,hc,ha,hcard⟩ := optimum n
    obtain ⟨b,hb⟩ := simultaneous S ha t
    refine ⟨b%Q,Nat.mod_lt _ hQ,?_⟩
    apply (h.trans hcard.ge).trans
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨hs hx,hc x hx,?_⟩
    apply Nat.coprime_of_dvd
    intro p hp hd hd'
    have hmod : b%Q ≡ b [MOD Q] := by simp [Nat.ModEq]
    have hP : p ∈ P := he ▸ (Nat.mem_primeFactors.mpr ⟨hp,hd',hQ.ne'⟩ : p ∈ Q.primeFactors)
    have hf := (Nat.mem_primeFactors.mp (mem_sdiff.mp hP).1).2.1
    exact hb p hp (hp.dvd_factorial.mp hf) x hx (((hmod.add_right x).dvd_iff hd').mp hd)
  rintro ⟨b,_,h⟩
  obtain ⟨S,hS,he⟩ := exists_subset_card_eq h
  have hs (x : ℕ) (hx : x ∈ S) := mem_filter.mp (hS hx)
  rw [← he]
  refine lower (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2.1) ?_
  apply admissible_small S t (he.le.trans hk)
  intro p hp hl
  by_cases hpn : p ∣ n
  · exact ⟨0,hp.pos,fun x hx hh => hp.ne_one (Nat.eq_one_of_dvd_coprimes (hs x hx).2.1
      (Nat.dvd_of_mod_eq_zero hh) hpn)⟩
  have hPQ : p ∣ Q := dvd_prod_of_mem (fun q => q) (show p ∈ P from mem_sdiff.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_factorial.mpr hl,Nat.factorial_ne_zero _⟩,
      fun h => hpn (Nat.mem_primeFactors.mp h).2.1⟩)
  let r := (p-b%p)%p
  refine ⟨r,Nat.mod_lt _ hp.pos,?_⟩
  intro x hx hxr
  have hd : p ∣ b+x := by
    have h' : x ≡ p-b%p [MOD p] := hxr
    have hb : b ≡ b%p [MOD p] := by simp [Nat.ModEq]
    apply ((hb.add h').dvd_iff (dvd_refl p)).mpr
    rw [Nat.add_sub_of_le (Nat.mod_lt b hp.pos).le]
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (hs x hx).2.2 hd hPQ)

lemma base_primes (m : ℕ) :
    (m+1).factorial.primeFactors = (range (m+2)).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primeFactors, mem_filter, mem_range]
  exact ⟨fun ⟨hp,hd,_⟩ => ⟨Nat.lt_succ_of_le (hp.dvd_factorial.mp hd),hp⟩,
    fun ⟨hl,hp⟩ => ⟨hp,hp.dvd_factorial.mpr (Nat.le_of_lt_succ hl),Nat.factorial_ne_zero _⟩⟩

/-- Explicit logarithmic estimate for the integer search cap. -/
theorem cap_bound (m : ℕ) (hm : 0 < m) :
    let B := (range (m+2)).filter Nat.Prime
    let K : ℕ := (m * (∏ p ∈ B, p) * (m+2)) / ((∏ p ∈ B, (p-1)) * (m+1))
    (K : ℝ) ≤ (m : ℝ) * (4 * (1 + 4 * log (↑(m+1) : ℝ))) *
      (((m : ℝ)+2)/((m : ℝ)+1)) := by
  intro B K
  have hh (p : ℕ) (hp : p ∈ B) : Nat.Prime p ∧ p ≤ m+1 :=
    ⟨(mem_filter.mp hp).2,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)⟩
  have hb : 0 < ∏ p ∈ B, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hh p hp).1.one_lt
  have he : ∏ p ∈ B, ((p : ℝ)-1) = ↑(∏ p ∈ B, (p-1)) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (hh p hp).1.one_lt.le,Nat.cast_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (prime_ratio B (m+1) (by omega) hh) (Nat.cast_nonneg m)) (by positivity))
  rw [prod_div_distrib,he, ← Nat.cast_prod, ← mul_div_assoc (m : ℝ),div_mul_div_comm,
    le_div_iff₀ (by positivity)]
  have hd : K * ((∏ p ∈ B, (p-1)) * (m+1)) ≤ m * (∏ p ∈ B, p) * (m+2) :=
    Nat.div_mul_le_self _ _
  exact_mod_cast hd

/-- Bound the occupancy of any short interval by an admissible set. -/
lemma short (S : Finset ℕ) (p L : ℕ) (hl : L ≤ 6)
    (hs : ∀ x ∈ S, p ≤ x ∧ x < p+L)
    (h2 : ∃ r < 2, ∀ x ∈ S, x%2 ≠ r)
    (h3 : ∃ r < 3, ∀ x ∈ S, x%3 ≠ r) :
    S.card ≤ min 2 ((L+1)/2) := by
  obtain ⟨r,hr,h⟩ := h2
  obtain ⟨t,ht,hh⟩ := h3
  apply le_min
  · have he : ((range 3).erase t).card = 2 := by
      rw [card_erase_of_mem (mem_range.mpr ht), card_range]
    rw [← he]
    apply card_le_card_of_injOn (fun x => x%3)
    · exact fun x hx => mem_erase.mpr ⟨hh x hx,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    intro x hx y hy he
    change x%3 = y%3 at he
    have := hs x hx
    have := hs y hy
    have := h x hx
    have := h y hy
    omega
  rw [← card_range ((L+1)/2)]
  apply card_le_card_of_injOn (fun x => (x-p)/2)
  · intro x hx
    have := hs x hx
    apply mem_range.mpr
    change (x-p)/2 < (L+1)/2
    omega
  intro x hx y hy he
  change (x-p)/2 = (y-p)/2 at he
  have := hs x hx
  have := hs y hy
  have := h x hx
  have := h y hy
  omega

lemma blocks (L p : ℕ) (S : Finset ℕ)
    (hs : ∀ x ∈ S, p ≤ x ∧ x < p+L)
    (h2 : ∃ r < 2, ∀ x ∈ S, x%2 ≠ r)
    (h3 : ∃ r < 3, ∀ x ∈ S, x%3 ≠ r) :
    S.card ≤ 2*(L/6) + min 2 ((L%6+1)/2) := by
  induction L using Nat.strong_induction_on generalizing S with
  | h L ih =>
    by_cases hl : L < 6
    · simpa [Nat.div_eq_of_lt hl,Nat.mod_eq_of_lt hl] using short S p L hl.le hs h2 h3
    let T := S.filter fun x => x < p+(L-6)
    have hT : T ⊆ S := filter_subset _ _
    obtain ⟨r,hr,hr'⟩ := h2
    obtain ⟨t,ht,ht'⟩ := h3
    have ha := ih (L-6) (by omega) T (fun x hx => ⟨(hs x (hT hx)).1,(mem_filter.mp hx).2⟩)
      ⟨r,hr,fun x hx => hr' x (hT hx)⟩ ⟨t,ht,fun x hx => ht' x (hT hx)⟩
    have hb := short (S \ T) (p+(L-6)) 6 le_rfl (by
      intro x hx
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
      have := hs x h1
      have : ¬ x < p+(L-6) := fun h => h2 (mem_filter.mpr ⟨h1,h⟩)
      omega) ⟨r,hr,fun x hx => hr' x (mem_sdiff.mp hx).1⟩
        ⟨t,ht,fun x hx => ht' x (mem_sdiff.mp hx).1⟩
    have := card_sdiff_add_card_eq_card hT
    have hmod : (L-6)%6 = L%6 := by omega
    rw [hmod] at ha
    omega

theorem jump_six (p n : ℕ) (hp : p.Prime) (hpn : p < n) :
    a n ≤ a p + (2*((n-p)/6) + min 2 (((n-p)%6+1)/2)) := by
  obtain ⟨S,hs,_,ha,he⟩ := optimum n
  let T := S.filter fun x => x < p
  have ht := (show T ⊆ S from filter_subset _ _)
  have hT : T.card ≤ a p := by
    apply lower
    · intro x hx
      exact mem_Ioo.mpr ⟨(mem_Ioo.mp (hs (ht hx))).1,(mem_filter.mp hx).2⟩
    · intro x hx
      exact (Nat.coprime_of_lt_prime (mem_Ioo.mp (hs (ht hx))).1.ne'
        (mem_filter.mp hx).2 hp).symm
    intro r hr
    obtain ⟨b,hb,hh⟩ := ha r hr
    exact ⟨b,hb,fun x hx => hh x (ht hx)⟩
  have hpart := card_sdiff_add_card_eq_card ht
  have hd (r : ℕ) (h : Nat.Prime r) : ∃ t < r, ∀ x ∈ S \ T, x%r ≠ t := by
    obtain ⟨t,ht,hh⟩ := ha r h
    exact ⟨t,ht,fun x hx => hh x (mem_sdiff.mp hx).1⟩
  have := blocks (n-p) p (S \ T) (by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    have := (mem_Ioo.mp (hs h1)).2
    have : ¬ x < p := fun h => h2 (mem_filter.mpr ⟨h1,h⟩)
    omega) (hd 2 Nat.prime_two) (hd 3 Nat.prime_three)
  omega

/-- Exact search with an integer cap and a squarefree shift modulus.
When the jump budget is exhausted only one shift needs to be exhibited. -/
theorem search_iff (m p : ℕ) (hp : p.Prime) :
  let J := fun L : ℕ => 2*(L/6) + min 2 ((L%6+1)/2)
  let B := (range (m+2)).filter Nat.Prime
  let K : ℕ := (m * (∏ p ∈ B, p) * (m+2)) / ((∏ p ∈ B, (p-1)) * (m+1))
  let Q := fun n : ℕ => ∏ r ∈ B \ n.primeFactors, r
  let f := fun n b : ℕ => ((Ioo 0 n).filter fun x : ℕ =>
    x.Coprime n ∧ (b+x).Coprime (Q n)).card
  (∃ n ∈ Ioc p K, ¬ n.Prime ∧ m ≤ a p + J (n-p) ∧
    (∃ b < Q n, m ≤ f n b) ∧ (m < a p + J (n-p) → ∀ b < Q n, f n b ≤ m)) ↔
  (∃ n : ℕ, p < n ∧ ¬ n.Prime ∧ a n = m) := by
  intro J B K Q f
  have test (n k : ℕ) (hk : k ≤ m+1) :
      k ≤ a n ↔ ∃ b < Q n, k ≤ f n b := by
    have hh := small_shift n (m+1) k hk
    rw [base_primes] at hh
    exact hh
  constructor
  · rintro ⟨n,hn,hc,_,hw,ht⟩
    have hl := (test n m (by omega)).mpr hw
    have hj : a n ≤ a p + J (n-p) := jump_six p n hp (mem_Ioc.mp hn).1
    refine ⟨n,(mem_Ioc.mp hn).1,hc,le_antisymm ?_ hl⟩
    by_contra! hu
    obtain ⟨b,hb,he⟩ := (test n (m+1) le_rfl).mp hu
    have := ht (hu.trans_le hj) b hb
    omega
  rintro ⟨n,hpn,hc,he⟩
  have hn := cap (hp.one_lt.trans hpn) he.le
  rw [base_primes] at hn
  refine ⟨n,mem_Ioc.mpr ⟨hpn,hn⟩,hc,he.ge.trans (jump_six p n hp hpn),
    (test n m (by omega)).mp he.ge,?_⟩
  intro _ b hb
  by_contra! hh
  have := (test n (m+1) le_rfl).mpr ⟨b,hb,hh⟩
  omega

/-- Exactly one missing value. At p+1 and p+2, exhibiting one
shift is enough, since at most one new point can be used. -/
def H1 : Prop := ∀ m p q : ℕ, 0 < m → p.Prime → q.Prime →
  p < q → q ≤ 2*p → p ≤ 6*m^2 → (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
  a p + 1 = m → a q = m+1 → 3 ≤ q-p →
  let J := fun L : ℕ => 2*(L/6) + min 2 ((L%6+1)/2)
  let B := (range (m+2)).filter Nat.Prime
  let K : ℕ := (m * (∏ p ∈ B, p) * (m+2)) / ((∏ p ∈ B, (p-1)) * (m+1))
  let Q := fun n : ℕ => ∏ r ∈ B \ n.primeFactors, r
  let f := fun n b : ℕ => ((Ioo 0 n).filter fun x : ℕ =>
    x.Coprime n ∧ (b+x).Coprime (Q n)).card
  ∃ n ∈ Ioc p K, ¬ n.Prime ∧ m ≤ a p + J (n-p) ∧
    (∃ b < Q n, m ≤ f n b) ∧ (m < a p + J (n-p) → ∀ b < Q n, f n b ≤ m)

/-- A larger jump. This needs at least seven new positions.
The last skipped value uses a budget of at least two points. -/
def H2 : Prop := ∀ m p q : ℕ, 0 < m → p.Prime → q.Prime →
  p < q → q ≤ 2*p → p ≤ 6*m^2 → (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
  a p + 1 < m → a q = m+1 → 7 ≤ q-p →
  let J := fun L : ℕ => 2*(L/6) + min 2 ((L%6+1)/2)
  let B := (range (m+2)).filter Nat.Prime
  let K : ℕ := (m * (∏ p ∈ B, p) * (m+2)) / ((∏ p ∈ B, (p-1)) * (m+1))
  let Q := fun n : ℕ => ∏ r ∈ B \ n.primeFactors, r
  let f := fun n b : ℕ => ((Ioo 0 n).filter fun x : ℕ =>
    x.Coprime n ∧ (b+x).Coprime (Q n)).card
  m+1 ≤ a p + J (q-p) →
  ∃ n ∈ Ioc p K, ¬ n.Prime ∧ m ≤ a p + J (n-p) ∧
    (∃ b < Q n, m ≤ f n b) ∧ (m < a p + J (n-p) → ∀ b < Q n, f n b ≤ m)

theorem main : H1 → H2 → OMA.R_oeis_a364678_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 m p q hm hp hq hpq h2p hb hg hl hu hd
  have hw : ∃ n : ℕ, p < n ∧ ¬ n.Prime ∧ a n = m := by
    apply (search_iff m p hp).mp
    by_cases h : a p + 1 = m
    · exact h1 m p q hm hp hq hpq h2p hb hg h hu hd
    have hj := jump_six p q hp hpq
    have hh : 7 ≤ q-p := by
      by_contra! he
      have he' : q-p ≤ 6 := by omega
      interval_cases hd' : q-p <;> norm_num at hj <;> omega
    exact h2 m p q hm hp hq hpq h2p hb hg (by omega) hu hh (hu.ge.trans hj)
  obtain ⟨n,hpn,hc,he⟩ := hw
  exact ⟨n,mem_Ioc.mpr ⟨hpn,quadratic (hp.one_lt.trans hpn) he.le⟩,hc,(exact_test n m).mp he⟩

theorem equivalence : (H1 ∧ H2) ↔ OMA.R_oeis_a364678_R2_H1_R1_H2_R1.H1 := by
  constructor
  · exact fun ⟨h1,h2⟩ => main h1 h2
  intro h
  constructor
  · intro m p q hm hp hq hpq h2p hb hg hl hu hd
    obtain ⟨n,hn,hc,ht⟩ := h m p q hm hp hq hpq h2p hb hg (by omega) hu hd
    exact (search_iff m p hp).mpr ⟨n,(mem_Ioc.mp hn).1,hc,(exact_test n m).mpr ht⟩
  intro m p q hm hp hq hpq h2p hb hg hl hu hd J B K Q f _
  obtain ⟨n,hn,hc,ht⟩ := h m p q hm hp hq hpq h2p hb hg (by omega) hu (by omega)
  exact (search_iff m p hp).mpr ⟨n,(mem_Ioc.mp hn).1,hc,(exact_test n m).mpr ht⟩

end OMA.R_oeis_a364678_R2_H1_R1_H2_R1_H1_R1
