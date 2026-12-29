import OMAReductions.R_oeis_a095224_R1

-- Reduction oeis-a095224.R1.H2.R2 of step oeis-a095224.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a095224_R1_H2_R2

/-
Write F(k) for the Fibonacci number. A prime is fresh at d if d is its
first positive index. For B at least 2, consider positive indices k with
at most two distinct prime divisors. Each must exceed B and must not divide F(k).
Divisors of such indices are eligible too.

H1 is a local question about the two neighbors of p. If a large prime
p congruent to 1 modulo 4 has its square dividing F(p-1) or F(p+1), the corresponding
index should have no eligible divisor d with p dividing F(d), for some
fixed B. The lemma local_criterion proves this is necessary and sufficient
for squarefreeness at all eligible indices for some B. For each fixed p
the required tests use only finitely many indices at most p+1.

H2 concerns distinct sums of fresh layer sizes, regardless of multiplicity.
Adjoin 0 through 30 since those counts are proved independently below.
For arbitrarily large cutoffs, let m be the length of the lower half
of this ordered set. H2 asks that its total excess over 0,1,...,m-1
be at most (1-1/(2C))m, for some fixed positive integer C depending on B.
Both H1 and H2 remain open.

The number of distinct sums grows without bound unconditionally, by
growth along prime powers. A missing n in a list of m distinct natural
numbers forces excess at least m-n. This contradicts H2 for large m.
-/

/-- A restriction on repeated prime divisors at the two neighbors of p. -/
def H1 : Prop :=
    ∃ B : ℕ, 2 ≤ B ∧
    let A := fun k : ℕ => k.primeFactors.card ≤ 2 ∧
      ∀ q ∈ k.primeFactors, B < q ∧ ¬q ∣ Nat.fib k
    ∀ p : ℕ, 10000 < p → p.Prime → p % 4 = 1 →
      ∀ j ∈ ({p-1,p+1} : Finset ℕ), p*p ∣ Nat.fib j →
        ∀ d ∈ j.divisors, A d → ¬p ∣ Nat.fib d

/-- A first moment bound on the lower half of the distinct layer sums with the finite range included. -/
def H2 : Prop :=
    ∀ B : ℕ, 2 ≤ B →
    let A := fun k : ℕ => k.primeFactors.card ≤ 2 ∧
      ∀ q ∈ k.primeFactors, B < q ∧ ¬q ∣ Nat.fib k
    let fresh := fun d : ℕ => (Nat.fib d).primeFactors.filter
      (fun p => ∀ j < d, 0 < j → ¬p ∣ Nat.fib j)
    let count := fun k : ℕ => ∑ d ∈ k.divisors, (fresh d).card
    let S := fun X : ℕ => ((Finset.Icc 1 X).filter A).image count
    let V := fun X => Finset.range 31 ∪ S X
    let low := fun X => ((V X).sort (· ≤ ·)).take ((V X).card / 2)
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
      C * (2 * (low X).sum) + (low X).length ≤ C * ((low X).length ^ 2 + (low X).length)

/- The first positive index of p divides every index of occurrence by the Fibonacci gcd law. -/
lemma first_dvd {d p : ℕ} (hd : 0 < d) (hp : p ∣ Nat.fib d)
    (hs : ∀ j, 0 < j → j < d → ¬ p ∣ Nat.fib j) (k : ℕ) :
    p ∣ Nat.fib k ↔ d ∣ k := by
  constructor
  · intro hk
    apply Nat.gcd_eq_left_iff_dvd.mp
    apply le_antisymm (Nat.gcd_le_left _ hd)
    by_contra! h
    apply hs (Nat.gcd d k) (Nat.gcd_pos_of_pos_left k hd) h
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hp hk
  · intro hk
    exact hp.trans (Nat.fib_dvd d k hk)

lemma first_exists {k p : ℕ} (hk : 0 < k) (hp : p ∣ Nat.fib k) :
    ∃ d, 0 < d ∧ p ∣ Nat.fib d ∧ (∀ j, 0 < j → j < d → ¬ p ∣ Nat.fib j) ∧ d ∣ k := by
  have H : ∃ d, 0 < d ∧ p ∣ Nat.fib d := ⟨k,hk,hp⟩
  obtain ⟨hd,hpd⟩ := Nat.find_spec H
  have hs : ∀ j, 0 < j → j < Nat.find H → ¬ p ∣ Nat.fib j :=
    fun j hj hjl hjp => Nat.find_min H hjl ⟨hj,hjp⟩
  exact ⟨Nat.find H, hd, hpd, hs, (first_dvd hd hpd hs k).mp hp⟩

/- An addition formula and its first order expansion at a multiple of d. -/
lemma shift (m d : ℕ) (hd : 0 < d) :
    Nat.fib (m+d) + Nat.fib m * Nat.fib d =
      Nat.fib m * Nat.fib (d+1) + Nat.fib (m+1) * Nat.fib d := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [← Nat.add_assoc m j 1, Nat.fib_add, Nat.fib_add_two (n:=j)]
  ring

lemma step_multiple (d m : ℕ) (hd : 0 < d) :
    Nat.fib (d*(m+1)) ≡ Nat.fib (d*m) * Nat.fib (d+1) +
      Nat.fib (d*m+1) * Nat.fib d [MOD Nat.fib d * Nat.fib d] := by
  have h : Nat.fib d ∣ Nat.fib (d*m) := Nat.fib_dvd d _ (dvd_mul_right d m)
  have hm : Nat.fib (d*m) * Nat.fib d ≡ 0 [MOD Nat.fib d * Nat.fib d] :=
    Nat.modEq_zero_iff_dvd.mpr (mul_dvd_mul h dvd_rfl)
  rw [Nat.mul_succ, ← shift (d*m) d hd]
  simpa only [add_zero] using (hm.add_left (Nat.fib (d*m+d))).symm

lemma neighbor (d m : ℕ) :
    Nat.fib (d*m+1) ≡ Nat.fib (d+1)^m [MOD Nat.fib d] := by
  induction m with
  | zero => simp; rfl
  | succ m ih =>
    rw [Nat.mul_succ, Nat.fib_add, pow_succ]
    have hz : Nat.fib (d*m) * Nat.fib d ≡ 0 [MOD Nat.fib d] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    simpa only [zero_add] using hz.add (ih.mul_right (Nat.fib (d+1)))

lemma lift_fib (d m : ℕ) (hd : 0 < d) :
    Nat.fib (d*(m+1)) ≡ Nat.fib d * ((m+1) * Nat.fib (d+1)^m) [MOD Nat.fib d * Nat.fib d] := by
  induction m with
  | zero => simp; rfl
  | succ m ih =>
    apply (step_multiple d (m+1) hd).trans
    refine ((ih.mul_right (Nat.fib (d+1))).add ((neighbor d (m+1)).mul_right' (Nat.fib d))).trans ?_
    rw [pow_succ]
    have he : Nat.fib d * ((m+1) * Nat.fib (d+1)^m) * Nat.fib (d+1) +
          Nat.fib (d+1)^m * Nat.fib (d+1) * Nat.fib d =
        Nat.fib d * ((m+1+1) * (Nat.fib (d+1)^m * Nat.fib (d+1))) := by ring
    rw [he]

/- A prime dividing F(d) repeats in F(dm) precisely when it already repeats or divides m. -/
lemma sq_mul_iff {A B p : ℕ} (h : Nat.Prime p) (ha : p ∣ A) :
    p*p ∣ A*B ↔ p*p ∣ A ∨ p ∣ B := by
  obtain ⟨a, rfl⟩ := ha
  rw [Nat.mul_assoc, Nat.mul_dvd_mul_iff_left h.pos, Nat.mul_dvd_mul_iff_left h.pos,
    h.dvd_mul]

lemma repeated_prime {d p : ℕ} (hd : 0 < d) (hp : Nat.Prime p)
    (hpd : p ∣ Nat.fib d) (m : ℕ) :
    p*p ∣ Nat.fib (d*m) ↔ p*p ∣ Nat.fib d ∨ p ∣ m := by
  cases m with
  | zero => simp
  | succ m =>
    have hc := (Nat.fib_coprime_fib_succ d).of_dvd_left hpd
    have hnp : ¬p ∣ Nat.fib (d+1)^m :=
      fun h => hp.coprime_iff_not_dvd.mp hc (hp.dvd_of_dvd_pow h)
    rw [(lift_fib d m hd).dvd_iff (mul_dvd_mul hpd hpd),
      sq_mul_iff hp hpd, hp.dvd_mul, or_iff_left hnp]

/- The fresh layers over divisors of k form a disjoint partition of the primes of F(k). -/
lemma no_overlap {d e p : ℕ} (hd : 0 < d) (he : 0 < e)
    (hp : p ∣ Nat.fib d) (hq : p ∣ Nat.fib e)
    (hd' : ∀ j < d, 0 < j → ¬ p ∣ Nat.fib j)
    (he' : ∀ j < e, 0 < j → ¬ p ∣ Nat.fib j) : d = e := by
  rcases lt_trichotomy d e with h|h|h
  · exact (he' d h hd hp).elim
  · exact h
  · exact (hd' e h he hq).elim

lemma layers (k : ℕ) (hk : 0 < k) :
    let newP := fun d : ℕ => (Nat.fib d).primeFactors.filter
        (fun p => ∀ j < d, 0 < j → ¬p ∣ Nat.fib j)
    (Nat.fib k).primeFactors.card = ∑ d ∈ k.divisors, (newP d).card := by
  intro newP
  have heq : (Nat.fib k).primeFactors = k.divisors.biUnion newP := by
    ext p
    simp only [Finset.mem_biUnion, newP, Finset.mem_filter, Nat.mem_primeFactors,
      Nat.mem_divisors]
    constructor
    · rintro ⟨hp,hpk,_⟩
      obtain ⟨d,hd,hpd,hs,hdk⟩ := first_exists hk hpk
      exact ⟨d,⟨hdk,hk.ne'⟩,⟨hp,hpd,(Nat.fib_pos.mpr hd).ne'⟩,fun j hj hj' => hs j hj' hj⟩
    · rintro ⟨d,⟨hdk,_⟩,⟨hp,hpd,_⟩,_⟩
      exact ⟨hp,hpd.trans (Nat.fib_dvd d k hdk),(Nat.fib_pos.mpr hk).ne'⟩
  rw [heq]
  apply Finset.card_biUnion
  intro d hd e he hne
  apply Finset.disjoint_left.mpr
  intro p hp1 hp2
  obtain ⟨hp1,hs⟩ := Finset.mem_filter.mp hp1
  obtain ⟨hp2,ht⟩ := Finset.mem_filter.mp hp2
  obtain ⟨_,hp,hd'⟩ := Nat.mem_primeFactors.mp hp1
  obtain ⟨_,hq,he'⟩ := Nat.mem_primeFactors.mp hp2
  exact hne (no_overlap (Nat.fib_pos.mp (Nat.pos_of_ne_zero hd'))
    (Nat.fib_pos.mp (Nat.pos_of_ne_zero he')) hp hq hs ht)

/- Exact criterion at an arbitrary positive index. Removing a prime divisor
of k detects repetitions caused by lifting from a smaller index. -/
lemma free_criterion (k : ℕ) (hk : 0 < k) :
    Squarefree (Nat.fib k) ↔
    (∀ p : ℕ, Nat.Prime p → p ∣ k → ¬ p ∣ Nat.fib (k/p)) ∧
    (∀ d ∈ k.divisors, ∀ p : ℕ, Nat.Prime p → p ∣ Nat.fib d →
      (∀ j < d, 0 < j → ¬ p ∣ Nat.fib j) → ¬p*p ∣ Nat.fib d) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro hf
    constructor
    · intro p hp hpk hq
      have hd := Nat.div_pos (Nat.le_of_dvd hk hpk) hp.pos
      have hs := (repeated_prime hd hp hq p).mpr (Or.inr dvd_rfl)
      rw [Nat.div_mul_cancel hpk] at hs
      exact hf p hp hs
    · intro d hd p hp _ _ hp2
      exact hf p hp (hp2.trans (Nat.fib_dvd _ _ (Nat.mem_divisors.mp hd).1))
  · rintro ⟨ha,hb⟩ p hp hp2
    have hpk : p ∣ Nat.fib k := (dvd_mul_right p p).trans hp2
    obtain ⟨d,hd,hpd,hs,hdk⟩ := first_exists hk hpk
    obtain ⟨m,hm⟩ := id hdk
    rw [hm] at hp2
    have hprim := hb d (Nat.mem_divisors.mpr ⟨hdk,hk.ne'⟩) p hp hpd
      (fun j hj hjp => hs j hjp hj)
    have hpm := ((repeated_prime hd hp hpd m).mp hp2).resolve_left hprim
    have hpdiv : p ∣ k := hm ▸ (hpm.trans (dvd_mul_left m d))
    apply ha p hp hpdiv
    apply hpd.trans (Nat.fib_dvd _ _ ?_)
    rw [Nat.dvd_div_iff_mul_dvd hpdiv, mul_comm p d, hm]
    exact mul_dvd_mul_left _ hpm

/- One simple occurrence anywhere suffices to certify the first one. -/
lemma first_clear {d p : ℕ} (hd : 0 < d) (hp : p ∣ Nat.fib d)
    (hs : ∀ j < d, 0 < j → ¬p ∣ Nat.fib j)
    (hw : ∃ k, p ∣ Nat.fib k ∧ ¬p*p ∣ Nat.fib k) :
    ¬p*p ∣ Nat.fib d := by
  obtain ⟨k,hpk,hsq⟩ := hw
  have hdk := (first_dvd hd hp (fun j hpos hj => hs j hj hpos) k).mp hpk
  exact fun h => hsq (h.trans (Nat.fib_dvd d k hdk))

/- Keep the pair F(p-1), F(p) in a single scan. For each p find a proper
divisor or prove simple occurrence at one of p-1, p and p+1. The particular
list of divisors is untrusted. Only divisibility and strict bounds are used. -/
lemma scan_table (L : List ℕ) (N : ℕ) :
    let clears := fun p x : ℕ => decide (p ∣ x ∧ ¬p*p ∣ x)
    let bases : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
    let tick : Bool × ℕ × ℕ × ℕ → ℕ → Bool × ℕ × ℕ × ℕ :=
      fun s _ =>
        let p := s.2.1
        let a := s.2.2.1
        let c := s.2.2.2
        (s.1 && (bases.any (fun b => decide (1 < b ∧ b < p ∧ b ∣ p)) ||
          clears p a || clears p c || clears p (a+c)), p+1, c, a+c)
    let start : Bool × ℕ × ℕ × ℕ := (true,2,1,1)
    let state := L.foldl tick start
    state.1 = true ∧ N < state.2.1 →
    ∀ p : ℕ, p ≤ N → p.Prime → ∃ k, p ∣ Nat.fib k ∧ ¬ p*p ∣ Nat.fib k := by
  intro clears bases tick start state
  let valid := fun s : Bool × ℕ × ℕ × ℕ => 1 ≤ s.2.1 ∧
      s.2.2.1 = Nat.fib (s.2.1-1) ∧ s.2.2.2 = Nat.fib s.2.1 ∧
      (s.1 = true → ∀ p < s.2.1, p.Prime → ∃ k, p ∣ Nat.fib k ∧ ¬p*p ∣ Nat.fib k)
  have hs : valid start := by
    refine ⟨by decide, rfl, rfl, ?_⟩
    intro _ p hp hpr
    exact (Nat.not_lt_of_ge hpr.two_le hp).elim
  have step (s : Bool × ℕ × ℕ × ℕ) (b : ℕ) (hs : valid s) : valid (tick s b) := by
    obtain ⟨ok,i,a,c⟩ := s
    obtain ⟨hi,ha,hc,hgood⟩ := hs
    change 1 ≤ i at hi
    change a = Nat.fib (i-1) at ha
    change c = Nat.fib i at hc
    have hn : a+c = Nat.fib (i+1) := by rw [Nat.fib_add_one (by omega : i ≠ 0), ha, hc]
    refine ⟨Nat.succ_pos _, ?_, hn, ?_⟩
    · exact hc
    intro h p hp hpr
    change p < i+1 at hp
    simp only [tick, Bool.and_eq_true, Bool.or_eq_true, clears, decide_eq_true_eq] at h
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hp) with rfl|hlt
    · rcases h.2 with ((h|h)|h)|h
      · obtain ⟨t,_,ht⟩ := List.any_eq_true.mp h
        have hv := of_decide_eq_true ht
        rcases (Nat.dvd_prime hpr).mp hv.2.2 with he|he <;> omega
      · exact ⟨p-1,ha ▸ h⟩
      · exact ⟨p,hc ▸ h⟩
      · exact ⟨p+1,hn ▸ h⟩
    · exact hgood h.1 p hlt hpr
  have fold (T : List ℕ) (s : Bool × ℕ × ℕ × ℕ) (hs : valid s) : valid (T.foldl tick s) := by
    induction T generalizing s with
    | nil => exact hs
    | cons a T ih => exact ih _ (step s a hs)
  intro h p hp
  exact (fold L start hs).2.2.2 h.1 p (hp.trans_lt h.2)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
lemma small_primes : ∀ p : ℕ, p ≤ 10000 → p.Prime → ∃ k, p ∣ Nat.fib k ∧ ¬ p*p ∣ Nat.fib k := by
  apply scan_table (List.range 9999) 10000
  decide +kernel

/- Put w² = w + 1. Its powers record consecutive Fibonacci numbers.
Frobenius takes 2w-1 to itself or its negative since its square is 5.
This yields divisibility at p-1 or p+1 without assuming a first index. -/
lemma golden_power (p n : ℕ) :
    (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)^(n+1) =
      ⟨Nat.fib n, Nat.fib (n+1)⟩ := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ' _ (n+1), ih, QuadraticAlgebra.omega_mul_mk, Nat.fib_add_two]
    simp

lemma golden_sign {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) :
    let w : QuadraticAlgebra (ZMod p) 1 1 := QuadraticAlgebra.omega
    w^p = w ∨ w^p = 1-w := by
  intro w
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let Q := QuadraticAlgebra (ZMod p) 1 1
  let f := algebraMap (ZMod p) Q
  let _ : CharP Q p := by
    constructor
    intro n
    rw [← map_natCast f, map_eq_zero_iff f QuadraticAlgebra.algebraMap_injective,
      ZMod.natCast_eq_zero_iff]
  have h5 : (5 : ZMod p) ≠ 0 := by
    change (↑(5 : ℕ) : ZMod p) ≠ 0
    exact mt (ZMod.natCast_eq_zero_iff 5 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp5)
  have h2 : (2 : ZMod p) ≠ 0 := by
    change (↑(2 : ℕ) : ZMod p) ≠ 0
    exact mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hu : IsUnit (2 : Q) := by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h2).map f
  have hw : w^2 = 1+w := by
    dsimp only [w]
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_add, one_smul, one_smul]
  have hdisc : (2*w-1)^2 = 5 := by linear_combination 4 * hw
  let m := (p-1)/2
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp' : p = 2*m+1 := by dsimp [m]; omega
  have hs : (5 : ZMod p)^m = 1 ∨ (5 : ZMod p)^m = -1 := by
    apply sq_eq_one_iff.mp
    rw [← pow_mul, show m*2 = p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h5
  have hmain : (2 : Q) * w^p - 1 = f ((5 : ZMod p)^m) * (2*w-1) := by
    rw [map_pow, map_ofNat, ← hdisc, ← pow_mul, ← pow_succ, ← hp']
    rw [sub_pow_char, mul_pow, one_pow]
    have hpow : (2 : Q)^p = 2 := by simpa only [map_pow, map_ofNat] using congrArg f (ZMod.pow_card (2 : ZMod p))
    rw [hpow]
  rcases hs with hs|hs
  · left
    rw [hs, map_one, one_mul] at hmain
    exact hu.mul_right_inj.mp (sub_left_inj.mp hmain)
  · right
    rw [hs, map_neg, map_one] at hmain
    apply hu.mul_right_inj.mp
    linear_combination hmain

lemma neighbor_index {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) :
    ∃ j ∈ ({p-1,p+1} : Finset ℕ), p ∣ Nat.fib j := by
  have h := golden_power p (p-1)
  rw [Nat.sub_add_cancel hp.pos] at h
  rcases golden_sign hp hp5 with he|he
  · refine ⟨p-1,by simp,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    exact congrArg QuadraticAlgebra.re (h.symm.trans he)
  · refine ⟨p+1,by simp,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    have hi := congrArg QuadraticAlgebra.im (golden_power p p).symm
    rw [pow_succ, he, sub_mul, one_mul, QuadraticAlgebra.omega_mul_omega_eq_add,
      one_smul, one_smul] at hi
    simpa only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one,
      zero_add, sub_self] using hi

/- Cassini rules out primes congruent to 3 modulo 4 at odd indices.
The multiple-index expansion above supplies strict growth even if there
are repeated prime factors at intermediate indices. -/
lemma cassini_mod (q n : ℕ) :
    (Nat.fib (n+1) : ZMod q)^2 - (Nat.fib n : ZMod q) * Nat.fib (n+2) = (-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (-1 : ZMod q) n, ← ih, Nat.fib_add_two (n:=n+1), Nat.fib_add_two (n:=n)]
    push_cast
    ring

lemma avoids {q k : ℕ} (hq : q.Prime) (hm : q % 4 = 3) (hk : Odd k) : ¬q ∣ Nat.fib k := by
  intro h
  have hv := cassini_mod q k
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr h, zero_mul, sub_zero, hk.neg_one_pow] at hv
  have hmem : q ∈ q.primeFactors := by rw [hq.primeFactors]; simp
  exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hmem
    ⟨Nat.fib (k+1), by rw [← sq]; exact hv.symm⟩ hm

lemma grow_by_coprime {k q : ℕ} (hk : 2 ≤ k) (hq : 1 < q) (hc : q.Coprime (Nat.fib k)) :
    (Nat.fib k).primeFactors.card < (Nat.fib (k*q)).primeFactors.card := by
  have hk' : 0 < k := by omega
  have hf := Nat.fib_pos.mpr hk'
  have hlt : Nat.fib k < Nat.fib (k*q) := (Nat.fib_lt_fib hk).mpr
    (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq hk')
  have hd := Nat.fib_dvd k (k*q) (dvd_mul_right k q)
  obtain ⟨t,ht⟩ := id hd
  have ht' : 1 < t := by
    rw [ht, ← mul_one (Nat.fib k)] at hlt
    nlinarith
  obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd ht'.ne'
  have hf' : Nat.fib (k*q) ≠ 0 := (hf.trans hlt).ne'
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (Nat.primeFactors_mono hd hf')).mpr
  refine ⟨p,Nat.mem_primeFactors.mpr ⟨hp,ht.symm ▸ dvd_mul_of_dvd_right hpt _,hf'⟩,?_⟩
  intro h
  have hpk := (Nat.mem_primeFactors.mp h).2.1
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hl := lift_fib k m hk'
  rw [ht] at hl
  have hc' := hc.mul_left ((Nat.fib_coprime_fib_succ k).symm.pow_left m)
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt
    (((Nat.ModEq.mul_left_cancel' hf.ne' hl).dvd_iff hpk).mp hpt) hpk hc'

lemma powers_grow {q : ℕ} (hq : q.Prime) (hm : q % 4 = 3) :
    StrictMono (fun j : ℕ => (Nat.fib (q^(j+1))).primeFactors.card) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [pow_succ _ (j+1)]
  exact grow_by_coprime (Nat.one_lt_pow (by omega) hq.one_lt) hq.one_lt
    (hq.coprime_iff_not_dvd.mpr (avoids hq hm (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hm)).pow))

/- Count distinct values only. Inserting a missing element into a finite
set and applying the triangular lower bound detects any gap below m/(2C). -/
lemma triangle (S : Finset ℕ) :
    S.card*S.card ≤ 2 * (∑ a ∈ S, a) + S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have h : a ∉ S := fun h => lt_irrefl _ (ha a h)
    have hc : S.card ≤ a := by
      rw [← Finset.card_range a]
      exact Finset.card_le_card (fun b hb => Finset.mem_range.mpr (ha b hb))
    rw [Finset.sum_insert h, Finset.card_insert_of_notMem h]
    nlinarith

lemma hit_middle (S : Finset ℕ) (C n : ℕ) (hn : 2*C*n < S.card)
    (hs : C * (2 * (∑ a ∈ S, a)) + S.card ≤ C * (S.card^2 + S.card)) : n ∈ S := by
  by_contra h
  have hm := triangle (insert n S)
  rw [Finset.sum_insert h, Finset.card_insert_of_notMem h] at hm
  have hx : S.card^2 + S.card ≤ 2 * (∑ a ∈ S, a) + 2*n := by nlinarith
  have hy := Nat.mul_le_mul_left C hx
  nlinarith

lemma low_hit (S : Finset ℕ) (C n : ℕ) (hn : 2*(2*C*n)+1 < S.card) :
    let low := (S.sort (· ≤ ·)).take (S.card/2)
    C * (2 * low.sum) + low.length ≤ C * (low.length^2 + low.length) → n ∈ S := by
  intro low h
  have hd : low.Nodup := (S.sort_nodup _).sublist (List.take_sublist _ _)
  have hl : low.length = S.card / 2 := by
    dsimp only [low]
    rw [List.length_take, Finset.length_sort, min_eq_left (by omega)]
  have hc : low.toFinset.card = low.length := List.toFinset_card_of_nodup hd
  have hi : 2*C*n < low.toFinset.card := by omega
  have hm : C * (2 * (∑ a ∈ low.toFinset, a)) + low.toFinset.card ≤
      C * (low.toFinset.card^2 + low.toFinset.card) := by
    rw [hc, List.sum_toFinset _ hd]
    simpa using h
  have hmem := List.mem_toFinset.mp (hit_middle low.toFinset C n hi hm)
  exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hmem)

/- Cassini, the neighbor test and the lift give the exact local criterion.
Conversely, a repeat at a neighbor cannot arise from the multiplier,
as p does not divide p-1 or p+1. -/
lemma admissible_dvd {B d k : ℕ} (hk : 0 < k) (hdk : d ∣ k) :
    let A := fun k : ℕ => k.primeFactors.card ≤ 2 ∧
      ∀ q ∈ k.primeFactors, B < q ∧ ¬q ∣ Nat.fib k
    A k → A d := by
  intro A ha
  have hsub := Nat.primeFactors_mono hdk hk.ne'
  refine ⟨(Finset.card_le_card hsub).trans ha.1,?_⟩
  intro q hq
  obtain ⟨hlt,hno⟩ := ha.2 q (hsub hq)
  exact ⟨hlt, fun h => hno (h.trans (Nat.fib_dvd d k hdk))⟩

lemma local_criterion : H1 ↔
    ∃ B : ℕ, 2 ≤ B ∧
    let A := fun k : ℕ => k.primeFactors.card ≤ 2 ∧
      ∀ q ∈ k.primeFactors, B < q ∧ ¬q ∣ Nat.fib k
    ∀ k : ℕ, 0 < k → A k → Squarefree (Nat.fib k) := by
  constructor
  · intro h
    obtain ⟨B,hB,h⟩ := h
    refine ⟨B,hB,?_⟩
    intro A k hk ha
    apply (free_criterion k hk).mpr
    constructor
    · intro p hp hpk hh
      exact (ha.2 p (Nat.mem_primeFactors.mpr ⟨hp,hpk,hk.ne'⟩)).2
        (hh.trans (Nat.fib_dvd _ _ (Nat.div_dvd_of_dvd hpk)))
    · intro d hd
      have hdk := (Nat.mem_divisors.mp hd).1
      have hdpos := Nat.pos_of_dvd_of_pos hdk hk
      intro p hp hpd hs
      rcases le_or_gt p 10000 with hle | hgt
      · exact first_clear hdpos hpd hs (small_primes p hle hp)
      · have ha' := admissible_dvd hk hdk ha
        have hodd : Odd d := by
          have h2 : ¬2 ∣ d := fun h2 => (Nat.not_lt_of_ge hB)
            (ha'.2 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hdpos.ne'⟩)).1
          rw [Nat.odd_iff]
          omega
        have hne : p % 4 ≠ 3 := fun hn => avoids hp hn hodd hpd
        have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        have hm : p % 4 = 1 := by omega
        obtain ⟨j,hj,hpj⟩ := neighbor_index hp (by omega)
        have hjpos : j ≠ 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          omega
        have hdj := (first_dvd hdpos hpd (fun i hi hlt => hs i hlt hi) j).mp hpj
        exact first_clear hdpos hpd hs ⟨j,hpj,fun hsq =>
          h p hgt hp hm j hj hsq d (Nat.mem_divisors.mpr ⟨hdj,hjpos⟩) ha' hpd⟩
  · rintro ⟨B,hB,h⟩
    refine ⟨B,hB,?_⟩
    intro A p _ hp _ j hj hsq d hd ha hpd
    obtain ⟨hdj,hj0⟩ := Nat.mem_divisors.mp hd
    have hd' := Nat.pos_of_dvd_of_pos hdj (Nat.pos_of_ne_zero hj0)
    have hno := Nat.squarefree_iff_prime_squarefree.mp (h d hd' ha) p hp
    obtain ⟨m,heq⟩ := hdj
    rw [heq] at hsq
    have hpm := ((repeated_prime hd' hp hpd m).mp hsq).resolve_left hno
    have hpj : p ∣ j := heq ▸ (hpm.trans (dvd_mul_left m d))
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (by omega)) hpj
    · obtain rfl := Finset.mem_singleton.mp hj
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hpj)

/- For every fixed B, choose a prime q above B congruent to 3 modulo 4.
Its successive positive powers give a growing set of distinct counts. -/
lemma many_counts (B m : ℕ) :
    let A := fun k : ℕ => k.primeFactors.card ≤ 2 ∧
      ∀ q ∈ k.primeFactors, B < q ∧ ¬q ∣ Nat.fib k
    let fresh := fun d : ℕ => (Nat.fib d).primeFactors.filter
      (fun p => ∀ j < d, 0 < j → ¬p ∣ Nat.fib j)
    let count := fun k : ℕ => ∑ d ∈ k.divisors, (fresh d).card
    let S := fun X : ℕ => ((Finset.Icc 1 X).filter A).image count
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → m < (S X).card := by
  intro A fresh count S
  obtain ⟨q,hb,hq,hm⟩ := Nat.forall_exists_prime_gt_and_modEq B (q:=4) (a:=3)
    (by decide) (by decide)
  change q % 4 = 3 at hm
  refine ⟨q^(m+1),?_⟩
  intro X hx
  let f := fun j : ℕ => (Nat.fib (q^(j+1))).primeFactors.card
  have hf : StrictMono f := powers_grow hq hm
  have inc : (Finset.range (m+1)).image f ⊆ S X := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    have hjm := Finset.mem_range.mp hj
    have hpos : 0 < q^(j+1) := Nat.pow_pos hq.pos
    apply Finset.mem_image.mpr
    refine ⟨q^(j+1), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,?_⟩,?_⟩,?_⟩
    · exact (Nat.pow_le_pow_right hq.pos (by omega)).trans hx
    · unfold A
      rw [Nat.primeFactors_pow _ (Nat.succ_ne_zero j), hq.primeFactors]
      refine ⟨by simp,?_⟩
      intro p hp
      obtain rfl := Finset.mem_singleton.mp hp
      exact ⟨hb,avoids hq hm (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hm)).pow⟩
    · exact (layers _ hpos).symm
  have hc := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range] at hc
  exact hc

/- H2 supplies the mean bound at a sufficiently large cutoff. Membership
outside 0 through 30 must come from an actual eligible index. -/
lemma larger_counts (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 30 < n) :
    ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = n := by
  obtain ⟨B,hb,hB⟩ := local_criterion.mp h₁
  let A := fun k : ℕ => k.primeFactors.card ≤ 2 ∧
      ∀ q ∈ k.primeFactors, B < q ∧ ¬q ∣ Nat.fib k
  let fresh := fun d : ℕ => (Nat.fib d).primeFactors.filter
    (fun p => ∀ j < d, 0 < j → ¬p ∣ Nat.fib j)
  let count := fun k : ℕ => ∑ d ∈ k.divisors, (fresh d).card
  let S := fun X : ℕ => ((Finset.Icc 1 X).filter A).image count
  let V := fun X => Finset.range 31 ∪ S X
  obtain ⟨C,_,hmoment⟩ := h₂ B hb
  obtain ⟨N,hN⟩ := many_counts B (2*(2*C*n)+1)
  obtain ⟨X,hx,hs⟩ := hmoment N
  have hx' : 2*(2*C*n)+1 < (S X).card := hN X hx
  have hi : (S X).card ≤ (V X).card := Finset.card_le_card Finset.subset_union_right
  have hm := low_hit (V X) C n (hx'.trans_le hi) hs
  have hh : n ∈ S X := (Finset.mem_union.mp hm).resolve_left
    (fun h => Nat.not_lt.mpr hn (Finset.mem_range.mp h))
  obtain ⟨k,hk,hc⟩ := Finset.mem_image.mp hh
  obtain ⟨hk,ha⟩ := Finset.mem_filter.mp hk
  have hk' : 0 < k := (Finset.mem_Icc.mp hk).1
  exact ⟨k,Nat.fib_pos.mpr hk',hB k hk' ha,(layers k hk').trans hc⟩

/- Unconditional finite range. The indices through count 24 are from
Amiram Eldar's table for OEIS A095224. The additional witnesses use
data from OEIS A022307, A038575 and A060442. We prove existence only.
All indices, products, distinctness and primality are checked below. -/
lemma product_witness (n k : ℕ) (ps : List ℕ) (hpos : 0 < k)
    (hlen : ps.length = n) (hnd : ps.Nodup) (hprime : ∀ p ∈ ps, Nat.Prime p)
    (heq : ps.prod = Nat.fib k) :
    ∃ j : ℕ, 1 ≤ Nat.fib j ∧ Squarefree (Nat.fib j) ∧ (Nat.fib j).primeFactors.card = n := by
  have hf := Nat.fib_pos.mpr hpos
  have hperm := Nat.primeFactorsList_unique heq hprime
  have hfree := hperm.nodup_iff.mp hnd
  refine ⟨k, hf, (Nat.squarefree_iff_nodup_primeFactorsList hf.ne').mpr hfree, ?_⟩
  change (Nat.fib k).primeFactorsList.toFinset.card = n
  rw [List.toFinset_card_of_nodup hfree, ← hperm.length_eq, hlen]

/- Binary exponentiation and the link to the modular test in Lucas primality. -/
lemma value_mod (p a n : ℕ) (hp : 1 < p) :
    let E := fun p a : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ g n => ((g (n/2))^2 * a^(n%2)) % p)
    let test := fun p a n : ℕ => E p a (n.log2+1) n
    (a : ZMod p)^n = 1 ↔ test p a n = 1 := by
  intro E test
  have hE (b : ℕ) : ∀ i : ℕ, i < 2^b →
      (↑(E p a b i) : ZMod p) = (a : ZMod p)^i := by
    induction b with
    | zero =>
      intro i hi
      have hz : i = 0 := by simpa using hi
      change ((1 : ℕ) : ZMod p) = _
      simp [hz]
    | succ b ih =>
      intro i hi
      have hj : i/2 < 2^b := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at hi)
      change (↑(((E p a b (i/2))^2 * a^(i%2)) % p) : ZMod p) = _
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih _ hj,
        ← pow_mul, ← pow_add, Nat.mul_comm (i/2) 2, Nat.div_add_mod]
  have hlt : test p a n < p := Nat.mod_lt _ (by omega)
  rw [← hE (n.log2+1) n Nat.lt_log2_self]
  change (↑(test p a n) : ZMod p) = 1 ↔ _
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt hp] at hv
  · intro h
    rw [h, Nat.cast_one]

lemma prime_in_list {q : ℕ} (hp : q.Prime) (L : List ℕ)
    (h : ∀ u ∈ L, Nat.Prime u) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons a L ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hq|hq
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (h a (by simp))).mp hq))
    · exact List.mem_cons.mpr (.inr (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) hq))

/- Each row contains the new prime candidate p, a witness a and a list
of previously proved primes whose product must be p-1. -/
lemma certify_primes (small target : List ℕ) (table : List (ℕ × ℕ × List ℕ)) :
    let E := fun p a : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ g n => ((g (n/2))^2 * a^(n%2)) % p)
    let test := fun p a n : ℕ => E p a (n.log2+1) n
    let tick : Bool × List ℕ → (ℕ × ℕ × List ℕ) → Bool × List ℕ :=
      fun state c =>
        let p := c.1
        let a := c.2.1
        let qs := c.2.2
        (state.1 && decide (1 < p) && decide (qs.prod = p-1) &&
          decide (test p a (p-1) = 1) &&
          qs.all (fun q => state.2.contains q && decide (test p a ((p-1)/q) ≠ 1)), p::state.2)
    let state := table.foldl tick (true,small)
    (∀ p ∈ small, Nat.Prime p) → state.1 = true →
    target.all (fun p => state.2.contains p) = true → ∀ p ∈ target, Nat.Prime p := by
  intro E test tick state hsmall hstate htarget p hpt
  let valid := fun s : Bool × List ℕ => s.1 = true → ∀ p ∈ s.2, Nat.Prime p
  have step (s : Bool × List ℕ) (c : ℕ × ℕ × List ℕ) (hs : valid s) : valid (tick s c) := by
    obtain ⟨p,a,qs⟩ := c
    intro hok u hu
    simp only [tick, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.contains_iff_mem] at hok
    obtain ⟨⟨⟨⟨hb,hp⟩,hprod⟩,ha⟩,hq⟩ := hok
    change u ∈ p :: s.2 at hu
    rcases List.mem_cons.mp hu with rfl|h
    · apply lucas_primality u (a : ZMod u) ((value_mod u a (u-1) hp).mpr ha)
      intro q hprime hdiv
      have hmem := prime_in_list hprime qs (fun v hv => hs hb v (hq v hv).1)
        (hprod.symm ▸ hdiv)
      exact fun h => (hq q hmem).2 ((value_mod u a ((u-1)/q) hp).mp h)
    · exact hs hb _ h
  have fold (L : List (ℕ × ℕ × List ℕ)) (s : Bool × List ℕ) (hs : valid s) :
      valid (L.foldl tick s) := by
    induction L generalizing s with
    | nil => exact hs
    | cons c L ih => exact ih _ (step s c hs)
  exact fold table (true,small) (fun _ => hsmall) hstate p
    (List.contains_iff_mem.mp (List.all_eq_true.mp htarget p hpt))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma certified : ∀ p ∈ ([2,3,5,7,11,13,29,
    37,41,43,47,61,67,71,
    89,97,103,113,127,131,139,
    191,199,233,239,263,281,307,
    461,491,521,641,661,761,881,
    911,967,1087,1151,1361,1381,1409,
    1471,1597,1601,2081,2161,2207,2281,
    2381,3041,3121,3329,3457,3571,4481,
    4561,4969,5147,5441,5881,5981,7841,
    8581,9349,9521,10711,19801,24571,28657,
    29641,40801,40961,41611,42293,63443,86461,
    90481,99961,119809,141961,217121,229769,253367,
    275449,324301,474541,518101,631121,686551,897601,
    900241,988681,1158551,1957099,2120119,4832521,6168709,
    7123481,9321929,12760031,15252467,20786921,21183761,29134601,
    51734341,57089761,66992641,67735001,87382901,88972241,93058241,
    102193207,106513889,325759201,562418561,599786069,748787341,782747561,
    1655770201,1932300241,3415914041,4353947431,8310112721,9022425301,10694421739,
    12317523121,14736206161,15062006801,44729401601,186812208641,459807660691,552241075891,
    1088663430401,1784714380021,2152958650459,6086461133983,9506372193863,23230657239121,23725145626561,
    27932732439809,28677143808961,61025309469041,150705552969371,174795553490801,351301301942501,557558314698529,
    728172423628721,1091346396980401,2441129996120243,2441738887963981,2535918135079561,3116523496881881,5836312049326721,
    6780056714526721,8200100029286401,42426476041450801,61859474392640261,319702847642258783,900164950225760603,11614654211954032961,
    17276792316211992881,127654132789883268521,151654236902860817921,159512939815855788121,1929584153756850496621,2224700455311857347241,3891324187650256896001,
    4698167634523379875583,878132240443974874201601,952510147649352149463041,3834936832404134644974961,4651115729702571326164661,62379555831803099867272961,305157902492334788859520001,
    5079180256659675431743744001,13092861035652370656608696909281,226933236739177149692402935818041,128955073914024460192651484843195641,653745898640081439497994347696773261,121350293508255150886076715657270663061,1931734634522754726108707718410439174358483201,
    104641758597793369564291770632634826877317038542801,929967340482033846923210210831820066103506705843823801,6005637578455656716285540173350865292588894394197418401,33537683195074386504970032502263745564778952960326126761,3664070903679134651504147239691801017828556945985573198721,563504519143107704829108230319955765370106413332631265653477323623652254765409] : List ℕ), Nat.Prime p := by
  apply certify_primes [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,
    53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,
    127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,
    199,211,227,229,233,239,241,251,257,263,269,271,277,281,283,
    307,311,313,317,331,347,353,367,373,389,397,409,419,421,461,
    463,467,479,491,499,503,509,521,523,541,547,557,577,599,601,
    607,617,619,631,641,647,653,659,661,691,709,719,757,761,773,
    809,821,829,857,877,881,911,929,937,953,967] _
    [(1013,3,[2,2,11,23]),
      (1019,2,[2,509]),
      (1031,14,[2,5,103]),
      (1039,3,[2,3,173]),
      (1051,7,[2,3,5,5,7]),
      (1087,3,[2,3,181]),
      (1103,5,[2,19,29]),
      (1151,17,[2,5,5,23]),
      (1163,5,[2,7,83]),
      (1213,2,[2,2,3,101]),
      (1217,3,[2,2,2,2,2,2,19]),
      (1279,3,[2,3,3,71]),
      (1289,6,[2,2,2,7,23]),
      (1307,2,[2,653]),
      (1319,13,[2,659]),
      (1361,3,[2,2,2,2,5,17]),
      (1381,2,[2,2,3,5,23]),
      (1409,3,[2,2,2,2,2,2,2,11]),
      (1433,3,[2,2,2,179]),
      (1453,2,[2,2,3,11,11]),
      (1471,6,[2,3,5,7,7]),
      (1481,3,[2,2,2,5,37]),
      (1483,2,[2,3,13,19]),
      (1523,2,[2,761]),
      (1559,19,[2,19,41]),
      (1571,2,[2,5,157]),
      (1579,3,[2,3,263]),
      (1597,11,[2,2,3,7,19]),
      (1601,3,[2,2,2,2,2,2,5,5]),
      (1609,7,[2,2,2,3,67]),
      (1627,3,[2,3,271]),
      (1723,3,[2,3,7,41]),
      (1741,2,[2,2,3,5,29]),
      (1747,2,[2,3,3,97]),
      (1789,6,[2,2,3,149]),
      (1823,5,[2,911]),
      (1877,2,[2,2,7,67]),
      (1879,6,[2,3,313]),
      (1889,3,[2,2,2,2,2,59]),
      (1913,3,[2,2,2,239]),
      (2029,2,[2,2,3,13,13]),
      (2039,7,[2,1019]),
      (2053,2,[2,2,3,3,3,19]),
      (2063,5,[2,1031]),
      (2081,3,[2,2,2,2,2,5,13]),
      (2143,3,[2,3,3,7,17]),
      (2161,23,[2,2,2,2,3,3,3,5]),
      (2203,5,[2,3,367]),
      (2207,5,[2,1103]),
      (2281,7,[2,2,2,3,5,19]),
      (2381,3,[2,2,5,7,17]),
      (2417,3,[2,2,2,2,151]),
      (2531,2,[2,5,11,23]),
      (2543,5,[2,31,41]),
      (2609,3,[2,2,2,2,163]),
      (2729,3,[2,2,2,11,31]),
      (2741,2,[2,2,5,137]),
      (2767,3,[2,3,461]),
      (2837,2,[2,2,709]),
      (2917,5,[2,2,3,3,3,3,3,3]),
      (2963,2,[2,1481]),
      (3019,2,[2,3,503]),
      (3041,3,[2,2,2,2,2,5,19]),
      (3121,7,[2,2,2,2,3,5,13]),
      (3137,3,[2,2,2,2,2,2,7,7]),
      (3319,6,[2,3,7,79]),
      (3329,3,[2,2,2,2,2,2,2,2,13]),
      (3457,7,[2,2,2,2,2,2,2,3,3,3]),
      (3499,2,[2,3,11,53]),
      (3571,2,[2,3,5,7,17]),
      (3643,2,[2,3,607]),
      (3659,2,[2,31,59]),
      (3779,2,[2,1889]),
      (3923,2,[2,37,53]),
      (4049,3,[2,2,2,2,11,23]),
      (4057,5,[2,2,2,3,13,13]),
      (4073,3,[2,2,2,509]),
      (4127,5,[2,2063]),
      (4243,2,[2,3,7,101]),
      (4273,5,[2,2,2,2,3,89]),
      (4289,3,[2,2,2,2,2,2,67]),
      (4297,5,[2,2,2,3,179]),
      (4481,3,[2,2,2,2,2,2,2,5,7]),
      (4561,11,[2,2,2,2,3,5,19]),
      (4603,2,[2,3,13,59]),
      (4637,2,[2,2,19,61]),
      (4793,3,[2,2,2,599]),
      (4831,3,[2,3,5,7,23]),
      (4967,5,[2,13,191]),
      (4969,11,[2,2,2,3,3,3,23]),
      (4993,5,[2,2,2,2,2,2,2,3,13]),
      (5051,2,[2,5,5,101]),
      (5147,2,[2,31,83]),
      (5279,7,[2,7,13,29]),
      (5431,3,[2,3,5,181]),
      (5441,3,[2,2,2,2,2,2,5,17]),
      (5483,2,[2,2741]),
      (5527,5,[2,3,3,307]),
      (5531,10,[2,5,7,79]),
      (5623,5,[2,3,937]),
      (5881,31,[2,2,2,3,5,7,7]),
      (5903,5,[2,13,227]),
      (5981,3,[2,2,5,13,23]),
      (6053,2,[2,2,17,89]),
      (6079,17,[2,3,1013]),
      (6491,2,[2,5,11,59]),
      (6763,2,[2,3,7,7,23]),
      (6917,2,[2,2,7,13,19]),
      (6977,3,[2,2,2,2,2,2,109]),
      (7433,3,[2,2,2,929]),
      (7559,13,[2,3779]),
      (7841,12,[2,2,2,2,2,5,7,7]),
      (8059,3,[2,3,17,79]),
      (8101,6,[2,2,3,3,3,3,5,5]),
      (8317,6,[2,2,3,3,3,7,11]),
      (8581,6,[2,2,3,5,11,13]),
      (9349,2,[2,2,3,19,41]),
      (9491,2,[2,5,13,73]),
      (9521,3,[2,2,2,2,5,7,17]),
      (9871,3,[2,3,5,7,47]),
      (10391,19,[2,5,1039]),
      (10501,2,[2,2,3,5,5,5,7]),
      (10559,23,[2,5279]),
      (10711,3,[2,3,3,5,7,17]),
      (11257,10,[2,2,2,3,7,67]),
      (11981,2,[2,2,5,599]),
      (12107,2,[2,6053]),
      (12821,2,[2,2,5,641]),
      (14153,3,[2,2,2,29,61]),
      (14461,2,[2,2,3,5,241]),
      (14503,3,[2,3,2417]),
      (14923,2,[2,3,3,829]),
      (15329,3,[2,2,2,2,2,479]),
      (17333,2,[2,2,7,619]),
      (18043,2,[2,3,31,97]),
      (18097,5,[2,2,2,2,3,13,29]),
      (19183,3,[2,3,23,139]),
      (19801,13,[2,2,2,3,3,5,5,11]),
      (20369,3,[2,2,2,2,19,67]),
      (20639,11,[2,17,607]),
      (20731,2,[2,3,5,691]),
      (20749,2,[2,2,3,7,13,19]),
      (21019,2,[2,3,31,113]),
      (21751,3,[2,3,5,5,5,29]),
      (22109,2,[2,2,5527]),
      (22697,3,[2,2,2,2837]),
      (24571,7,[2,3,3,3,5,7,13]),
      (24763,2,[2,3,4127]),
      (24821,2,[2,2,5,17,73]),
      (25097,3,[2,2,2,3137]),
      (25111,3,[2,3,3,3,3,5,31]),
      (26437,5,[2,2,3,2203]),
      (26801,3,[2,2,2,2,5,5,67]),
      (28081,19,[2,2,2,2,3,3,3,5,13]),
      (28387,2,[2,3,3,19,83]),
      (28657,5,[2,2,2,2,3,3,199]),
      (29633,3,[2,2,2,2,2,2,463]),
      (29641,7,[2,2,2,3,5,13,19]),
      (29803,7,[2,3,4967]),
      (30133,5,[2,2,3,3,3,3,3,31]),
      (30937,15,[2,2,2,3,1289]),
      (31721,11,[2,2,2,5,13,61]),
      (35419,2,[2,3,5903]),
      (37021,6,[2,2,3,5,617]),
      (38153,3,[2,2,2,19,251]),
      (38303,5,[2,11,1741]),
      (40801,13,[2,2,2,2,2,3,5,5,17]),
      (40961,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,5]),
      (41611,2,[2,3,5,19,73]),
      (42293,2,[2,2,97,109]),
      (42841,23,[2,2,2,3,3,5,7,17]),
      (43669,2,[2,2,3,3,1213]),
      (44207,5,[2,23,31,31]),
      (44983,3,[2,3,3,3,7,7,17]),
      (45053,2,[2,2,7,1609]),
      (50441,6,[2,2,2,5,13,97]),
      (53719,6,[2,3,7,1279]),
      (62603,2,[2,113,277]),
      (62983,5,[2,3,3,3499]),
      (63367,3,[2,3,59,179]),
      (63443,2,[2,31721]),
      (64613,2,[2,2,29,557]),
      (65101,2,[2,2,3,5,5,7,31]),
      (65239,3,[2,3,83,131]),
      (67477,2,[2,2,3,5623]),
      (72173,2,[2,2,18043]),
      (72643,2,[2,3,12107]),
      (76607,5,[2,38303]),
      (79889,3,[2,2,2,2,4993]),
      (83737,5,[2,2,2,3,3,1163]),
      (85781,2,[2,2,5,4289]),
      (86461,2,[2,2,3,5,11,131]),
      (87481,29,[2,2,2,3,3,3,3,3,3,3,5]),
      (89591,13,[2,5,17,17,31]),
      (90107,2,[2,45053]),
      (90481,14,[2,2,2,2,3,5,13,29]),
      (94079,13,[2,17,2767]),
      (99961,31,[2,2,2,3,5,7,7,17]),
      (108791,7,[2,5,11,23,43]),
      (109423,3,[2,3,3,6079]),
      (111973,2,[2,2,3,7,31,43]),
      (113623,3,[2,3,29,653]),
      (115099,3,[2,3,19183]),
      (116579,2,[2,7,11,757]),
      (119809,11,[2,2,2,2,2,2,2,2,2,2,3,3,13]),
      (125207,5,[2,62603]),
      (126551,19,[2,5,5,2531]),
      (126683,2,[2,97,653]),
      (136033,5,[2,2,2,2,2,3,13,109]),
      (141677,2,[2,2,35419]),
      (141961,31,[2,2,2,3,5,7,13,13]),
      (148579,2,[2,3,24763]),
      (148927,3,[2,3,24821]),
      (157837,2,[2,2,3,7,1879]),
      (160807,3,[2,3,26801]),
      (180799,21,[2,3,30133]),
      (217121,3,[2,2,2,2,2,5,23,59]),
      (224527,5,[2,3,23,1627]),
      (226267,5,[2,3,43,877]),
      (229769,3,[2,2,2,7,11,373]),
      (253103,5,[2,126551]),
      (253367,5,[2,126683]),
      (253417,5,[2,2,2,3,10559]),
      (275449,7,[2,2,2,3,23,499]),
      (303713,3,[2,2,2,2,2,9491]),
      (324301,6,[2,2,3,5,5,23,47]),
      (331697,3,[2,2,2,2,20731]),
      (361687,7,[2,3,13,4637]),
      (387007,5,[2,3,53,1217]),
      (406789,6,[2,2,3,109,311]),
      (450533,2,[2,2,163,691]),
      (474437,2,[2,2,17,6977]),
      (474541,13,[2,2,3,5,11,719]),
      (490579,3,[2,3,11,7433]),
      (495557,2,[2,2,229,541]),
      (518101,10,[2,2,3,5,5,11,157]),
      (544133,2,[2,2,136033]),
      (558253,5,[2,2,3,3,3,3,1723]),
      (566179,3,[2,3,197,479]),
      (585757,2,[2,2,3,3,53,307]),
      (591289,7,[2,2,2,3,71,347]),
      (615299,2,[2,17,18097]),
      (631121,3,[2,2,2,2,5,7,7,7,23]),
      (665207,5,[2,23,14461]),
      (681451,2,[2,3,5,5,7,11,59]),
      (686551,3,[2,3,5,5,23,199]),
      (696427,2,[2,3,19,41,149]),
      (850063,3,[2,3,141677]),
      (870329,3,[2,2,2,108791]),
      (877937,3,[2,2,2,2,37,1483]),
      (882631,6,[2,3,3,3,5,7,467]),
      (897601,14,[2,2,2,2,2,2,3,5,5,11,17]),
      (900241,7,[2,2,2,2,3,5,11,11,31]),
      (901067,2,[2,450533]),
      (914189,2,[2,2,11,79,263]),
      (954253,2,[2,2,3,3,13,2039]),
      (988681,13,[2,2,2,3,5,7,11,107]),
      (1158551,7,[2,5,5,17,29,47]),
      (1286387,2,[2,317,2029]),
      (1340363,2,[2,37,59,307]),
      (1363477,2,[2,2,3,113623]),
      (1421093,2,[2,2,47,7559]),
      (1527287,5,[2,37,20639]),
      (1530329,3,[2,2,2,23,8317]),
      (1705271,7,[2,5,7,17,1433]),
      (1869271,3,[2,3,5,13,4793]),
      (1957099,2,[2,3,11,13,2281]),
      (1998569,3,[2,2,2,11,13,1747]),
      (2120119,3,[2,3,7,11,13,353]),
      (2371297,5,[2,2,2,2,2,3,17,1453]),
      (2504141,2,[2,2,5,125207]),
      (2512897,10,[2,2,2,2,2,2,2,2,2,2,2,3,409]),
      (2534171,2,[2,5,253417]),
      (2605523,2,[2,17,197,389]),
      (2946667,5,[2,3,61,83,97]),
      (2973343,3,[2,3,495557]),
      (3514543,6,[2,3,585757]),
      (3789601,11,[2,2,2,2,2,3,5,5,1579]),
      (4454239,6,[2,3,17,43669]),
      (4635269,2,[2,2,11,11,61,157]),
      (4832521,23,[2,2,2,3,5,7,11,523]),
      (5406421,2,[2,2,3,5,90107]),
      (6168709,6,[2,2,3,3,7,7,13,269]),
      (7123481,3,[2,2,2,5,7,13,19,103]),
      (7626233,3,[2,2,2,89,10711]),
      (8339831,17,[2,5,647,1289]),
      (9270539,2,[2,4635269]),
      (9321929,13,[2,2,2,7,11,37,409]),
      (9466423,5,[2,3,7,263,857]),
      (12760031,7,[2,5,17,47,1597]),
      (15252467,2,[2,7626233]),
      (15633139,2,[2,3,2605523]),
      (17032201,17,[2,2,2,3,5,5,28387]),
      (19222757,2,[2,2,7,19,23,1571]),
      (19895303,7,[2,7,1421093]),
      (20786921,6,[2,2,2,5,7,11,17,397]),
      (21183761,3,[2,2,2,2,5,13,20369]),
      (21414221,2,[2,2,5,17,62983]),
      (22764769,28,[2,2,2,2,2,3,13,17,29,37]),
      (22902073,5,[2,2,2,3,954253]),
      (27390151,15,[2,3,3,3,3,5,5,6763]),
      (29134601,3,[2,2,2,5,5,11,17,19,41]),
      (30873289,11,[2,2,2,3,1286387]),
      (32689721,15,[2,2,2,5,7,313,373]),
      (37865693,2,[2,2,9466423]),
      (39298663,3,[2,3,3,3,13,17,37,89]),
      (39790607,5,[2,19895303]),
      (41775793,7,[2,2,2,2,3,870329]),
      (42314873,3,[2,2,2,89,103,577]),
      (49991779,2,[2,3,3,31,89591]),
      (51333367,5,[2,3,7,419,2917]),
      (51734341,2,[2,2,3,3,5,7,19,2161]),
      (57089761,86,[2,2,2,2,2,3,5,7,13,1307]),
      (62678431,3,[2,3,3,5,696427]),
      (66992641,17,[2,2,2,2,2,2,2,2,2,3,5,11,13,61]),
      (67735001,3,[2,2,2,5,5,5,5,19,23,31]),
      (70630849,17,[2,2,2,2,2,2,3,3,47,2609]),
      (82402657,10,[2,2,2,2,2,3,7,47,2609]),
      (85105799,7,[2,3319,12821]),
      (87382901,3,[2,2,5,5,11,19,37,113]),
      (88972241,6,[2,2,2,2,5,7,7,22697]),
      (93058241,3,[2,2,2,2,2,2,5,11,26437]),
      (93268061,2,[2,2,5,29,160807]),
      (102193207,3,[2,3,17032201]),
      (106513889,3,[2,2,2,2,2,13,53,4831]),
      (108797177,3,[2,2,2,23,591289]),
      (123493157,2,[2,2,30873289]),
      (141568033,5,[2,2,2,2,2,3,131,11257]),
      (164554021,2,[2,2,3,3,5,914189]),
      (192729487,5,[2,3,83,387007]),
      (197059253,2,[2,2,13,3789601]),
      (230680817,3,[2,2,2,2,1789,8059]),
      (288520409,3,[2,2,2,11,1597,2053]),
      (299222177,5,[2,2,2,2,2,11,850063]),
      (325759201,7,[2,2,2,2,2,3,5,5,13,53,197]),
      (328681813,2,[2,2,3,27390151]),
      (562418561,3,[2,2,2,2,2,2,2,5,11,79889]),
      (599786069,2,[2,2,7,7,211,14503]),
      (748787341,2,[2,2,3,5,7,19,103,911]),
      (757313861,2,[2,2,5,37865693]),
      (782747561,3,[2,2,2,5,7,7,19,21019]),
      (796610713,5,[2,2,2,3,61,544133]),
      (1124535569,3,[2,2,2,2,13,5406421]),
      (1255882241,6,[2,2,2,2,2,2,2,2,2,5,490579]),
      (1304745017,3,[2,2,2,181,901067]),
      (1655770201,46,[2,2,2,3,5,5,7,19,20749]),
      (1707333841,13,[2,2,2,2,3,3,5,2371297]),
      (1844710403,2,[2,59,15633139]),
      (1932300241,41,[2,2,2,2,3,5,13,17,17,2143]),
      (2511764483,2,[2,1255882241]),
      (2674132141,2,[2,2,3,5,67,665207]),
      (3415914041,6,[2,2,2,5,7,11,17,65239]),
      (3935871031,12,[2,3,5,7,13,89,97,167]),
      (4152254707,2,[2,3,3,230680817]),
      (4238287253,2,[2,2,53,277,72173]),
      (4353947431,6,[2,3,5,7,7,67,44207]),
      (5363137453,2,[2,2,3,6917,64613]),
      (6919030777,10,[2,2,2,3,7,269,283,541]),
      (8050991099,2,[2,37,108797177]),
      (8310112721,3,[2,2,2,2,5,7,13,17,83,809]),
      (9022425301,2,[2,2,3,3,3,5,5,7,17,28081]),
      (10694421739,10,[2,3,3,3,3,3,7,11,13,13,19,89]),
      (11691330227,2,[2,37,179,882631]),
      (12317523121,39,[2,2,2,2,3,3,3,5,7,47,17333]),
      (12780326059,2,[2,3,193,1051,10501]),
      (13007624519,7,[2,7,25097,37021]),
      (13317180257,5,[2,2,2,2,2,19,19,53,21751]),
      (14736206161,7,[2,2,2,2,3,3,5,13,29,233,233]),
      (15062006801,6,[2,2,2,2,5,5,17,19,116579]),
      (16101982199,7,[2,8050991099]),
      (17264284061,2,[2,2,5,29,347,85781]),
      (44729401601,3,[2,2,2,2,2,2,2,2,5,5,13,197,2729]),
      (44937654007,7,[2,3,7,47,22764769]),
      (51121304237,2,[2,2,12780326059]),
      (54863234203,2,[2,3,7,61,21414221]),
      (64271886983,5,[2,227,141568033]),
      (69870564479,7,[2,11,13,5431,44983]),
      (161584995119,7,[2,1289,62678431]),
      (186812208641,3,[2,2,2,2,2,2,2,2,2,5,67,773,1409]),
      (239778197783,5,[2,23,131,39790607]),
      (265638298033,5,[2,2,2,2,3,3,1844710403]),
      (347187164531,2,[2,5,23,181,8339831]),
      (415141846621,10,[2,2,3,5,6919030777]),
      (459807660691,2,[2,3,5,7,7,89,3514543]),
      (503644323641,3,[2,2,2,5,4273,2946667]),
      (552241075891,2,[2,3,5,7,17,227,681451]),
      (658358810437,2,[2,2,3,54863234203]),
      (701479813621,7,[2,2,3,5,11691330227]),
      (753038866519,3,[2,3,179,10391,67477]),
      (895072874107,3,[2,3,87481,1705271]),
      (1088663430401,6,[2,2,2,2,2,2,2,2,5,5,7,13,1869271]),
      (1326777700939,2,[2,3,17,13007624519]),
      (1606848050089,11,[2,2,2,3,3,3,3,3,9871,83737]),
      (1714220416627,3,[2,3,23,953,1609,8101]),
      (1784714380021,7,[2,2,3,3,5,11,11,13,67,94079]),
      (2152958650459,7,[2,3,7,7,11,11,19,19,23,37,197]),
      (2485196488273,10,[2,2,2,2,3,37,89,3659,4297]),
      (2917546774433,3,[2,2,2,2,2,17,5363137453]),
      (3231699902381,2,[2,2,5,161584995119]),
      (3621751031387,2,[2,281,2543,2534171]),
      (4029154589129,3,[2,2,2,503644323641]),
      (6086461133983,6,[2,3,109423,9270539]),
      (6767993479979,2,[2,23,361687,406789]),
      (9506372193863,5,[2,3643,1304745017]),
      (13930672742171,2,[2,5,31,44937654007]),
      (14911178929639,3,[2,3,2485196488273]),
      (23230657239121,7,[2,2,2,2,3,3,3,3,5,17,19,47,107,2207]),
      (23725145626561,29,[2,2,2,2,2,2,3,3,3,5,7,7,23,47,47,1103]),
      (27932732439809,3,[2,2,2,2,2,2,2,2,7,17,3019,303713]),
      (28227708049517,2,[2,2,101,69870564479]),
      (28677143808961,13,[2,2,2,2,2,2,3,5,23,251,1319,3923]),
      (39803331028171,2,[2,3,5,1326777700939]),
      (61025309469041,3,[2,2,2,2,5,7,7,79,197059253]),
      (96488582606153,3,[2,2,2,11,37,22109,1340363]),
      (150705552969371,7,[2,5,7,17,63367,1998569]),
      (174795553490801,7,[2,2,2,2,5,5,11,19,37,37,1527287]),
      (272347748226293,2,[2,2,331,2417,85105799]),
      (349700964991909,2,[2,2,3,17,1714220416627]),
      (351301301942501,2,[2,2,5,5,5,5,7,13,19,547,148579]),
      (391036033981651,2,[2,3,5,5,151,17264284061]),
      (557558314698529,53,[2,2,2,2,2,3,3,11,13,89,601,253103]),
      (728172423628721,3,[2,2,2,2,5,7,17,101,757313861]),
      (1091346396980401,23,[2,2,2,2,3,3,3,3,5,5,11,17,19,41,107,2161]),
      (1194099930845131,3,[2,3,5,39803331028171]),
      (1234737004475837,2,[2,2,180799,1707333841]),
      (2441129996120243,2,[2,7,7,73,76607,4454239]),
      (2441738887963981,2,[2,2,3,5,11,23,107,29803,50441]),
      (2535918135079561,13,[2,2,2,3,5,7,11,11,11,17,239,558253]),
      (3116523496881881,3,[2,2,2,5,23,43,1013,6491,11981]),
      (3427876820351323,2,[2,3,3,2963,64271886983]),
      (3484702134716471,7,[2,5,29,43,71,3935871031]),
      (5836312049326721,3,[2,2,2,2,2,2,2,5,13,701479813621]),
      (6252036210112261,10,[2,2,3,5,251,415141846621]),
      (6780056714526721,21,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,23,479,2504141]),
      (8200100029286401,13,[2,2,2,2,2,2,2,2,2,2,2,3,5,5,277,192729487]),
      (19563466755686369,3,[2,2,2,2,2,41,14911178929639]),
      (23731215217974001,17,[2,2,2,2,3,3,3,3,5,5,5,11,13317180257]),
      (42426476041450801,7,[2,2,2,2,3,5,5,13,65101,41775793]),
      (61859474392640261,3,[2,2,5,7,17,43,107,113,49991779]),
      (66160079888680927,5,[2,3,3,15329,239778197783]),
      (114829813785311747,2,[2,11,29633,115099,1530329]),
      (133739192254654673,5,[2,2,2,2,7,1194099930845131]),
      (284774582615688013,2,[2,2,3,23731215217974001]),
      (319702847642258783,5,[2,13,367,111973,299222177]),
      (900164950225760603,2,[2,1151,391036033981651]),
      (1140896992135673389,13,[2,2,3,7,11,1234737004475837]),
      (11614654211954032961,3,[2,2,2,2,2,2,5,7,17,19,53,89,5531,615299]),
      (17276792316211992881,3,[2,2,2,2,5,17,1877,6767993479979]),
      (29129154631447267931,2,[2,5,13,167,5051,265638298033]),
      (127654132789883268521,3,[2,2,2,5,7,7,19,3427876820351323]),
      (151654236902860817921,3,[2,2,2,2,2,2,2,2,2,5,17,3484702134716471]),
      (159512939815855788121,13,[2,2,2,3,5,7,17,19,19,47,658358810437]),
      (184636668965180175907,3,[2,3,23,367,4073,895072874107]),
      (1094913626915728034747,2,[2,39298663,13930672742171]),
      (1929584153756850496621,2,[2,2,3,5,11,13,19,4057,2917546774433]),
      (2224700455311857347241,3,[2,2,2,5,13,19,23,43,53719,4238287253]),
      (2272074061252886898619,2,[2,3,13,29129154631447267931]),
      (3891324187650256896001,13,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,5,5,7,11,17,19,97,4243,30937]),
      (4698167634523379875583,5,[2,73,5147,6252036210112261]),
      (6962003999085167395901,2,[2,2,5,5,19222757,3621751031387]),
      (8261975026955129221601,6,[2,2,2,2,2,5,5,139,93268061,796610713]),
      (8861876049067648762979,2,[2,47,821,114829813785311747]),
      (22720740612528868986191,11,[2,5,2272074061252886898619]),
      (82962292058076399233801,3,[2,2,2,5,5,19,226267,96488582606153]),
      (324030036366534750795979,2,[2,3,157837,82402657,4152254707]),
      (878132240443974874201601,3,[2,2,2,2,2,2,2,2,2,5,5,19,70630849,51121304237]),
      (952510147649352149463041,3,[2,2,2,2,2,2,2,2,2,2,2,2,5,566179,2512897,32689721]),
      (1072767983466879230573971,3,[2,3,3,3,5,17,4049,4603,38153,328681813]),
      (3834936832404134644974961,13,[2,2,2,2,3,5,17,1039,224527,4029154589129]),
      (4651115729702571326164661,2,[2,2,5,7,7,11,17,17,37,25111,1606848050089]),
      (13019459920725349645828189,2,[2,2,3,127,131,229,284774582615688013]),
      (62379555831803099867272961,6,[2,2,2,2,2,2,2,2,5,7,6962003999085167395901]),
      (305157902492334788859520001,3,[2,2,2,2,2,2,2,2,2,2,5,5,5,5,1363477,349700964991909]),
      (5079180256659675431743744001,11,[2,2,2,2,2,2,2,2,2,2,2,5,5,5,7,42841,66160079888680927]),
      (5489716876121831747985476219,2,[2,43,197,324030036366534750795979]),
      (13092861035652370656608696909281,19,[2,2,2,2,2,3,5,11,13,877937,288520409,753038866519]),
      (163821344994394044229479283965853,2,[2,2,3,164554021,82962292058076399233801]),
      (226933236739177149692402935818041,3,[2,2,2,5,7,17,317,1124535569,133739192254654673]),
      (128955073914024460192651484843195641,23,[2,2,2,3,5,7,7,13,13,29,29,103,211,257,281,421,14503,16101982199]),
      (653745898640081439497994347696773261,14,[2,2,3,5,7,19,14923,5489716876121831747985476219]),
      (23294412330132866725166577304240501483,2,[2,3,13,1823,163821344994394044229479283965853]),
      (121350293508255150886076715657270663061,11,[2,2,3,3,5,7,17,19,22902073,13019459920725349645828189]),
      (60938182655627579353035766227893151879529,17,[2,2,2,3,109,23294412330132866725166577304240501483]),
      (1931734634522754726108707718410439174358483201,47,[2,2,2,2,2,2,2,2,3,5,5,7,11,61,19563466755686369,1094913626915728034747]),
      (104641758597793369564291770632634826877317038542801,6,[2,2,2,2,5,5,17,19,19,631,1523,72643,148927,474437,2674132141,3231699902381]),
      (929967340482033846923210210831820066103506705843823801,22,[2,2,2,3,5,5,7,19,19,211,14153,42314873,51333367,347187164531,272347748226293]),
      (6005637578455656716285540173350865292588894394197418401,12,[2,2,2,2,2,5,5,7,23,1913,22720740612528868986191,1072767983466879230573971]),
      (33537683195074386504970032502263745564778952960326126761,23,[2,2,2,3,5,7,7,181,1559,331697,60938182655627579353035766227893151879529]),
      (3664070903679134651504147239691801017828556945985573198721,7,[2,2,2,2,2,2,2,3,5,13,23,5483,123493157,1140896992135673389,8261975026955129221601]),
      (563504519143107704829108230319955765370106413332631265653477323623652254765409,38,[2,2,2,2,2,3,7,11,13,17,2973343,2511764483,28227708049517,184636668965180175907,8861876049067648762979])]
  · decide +kernel
  · decide +kernel
  · decide +kernel

/- One row per desired count. The same list of proved primes serves every row. -/
lemma table_sound (T : List (ℕ × List ℕ)) (P : List ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (N : ℕ) :
    let f : ℕ → ℕ × ℕ := Nat.rec (0,1) (fun _ v => (v.2, v.1 + v.2))
    let valid := fun n : ℕ => T.any (fun row =>
      decide (row.2.length = n) && decide (0 < row.1) && decide row.2.Nodup &&
      row.2.all (fun p => P.contains p) && decide (row.2.prod = (f row.1).1))
    (List.range (N+1)).all valid = true →
    ∀ n ≤ N, ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = n := by
  intro f valid hv n hn
  have hf : ∀ j, f j = (Nat.fib j, Nat.fib (j+1)) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change ((f j).2, (f j).1 + (f j).2) = _
      rw [ih, Nat.fib_add_two (n:=j)]
  have h := List.all_eq_true.mp hv n (List.mem_range.mpr (by omega))
  simp only [valid, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨k,L⟩,_,⟨⟨⟨⟨hlen,hk⟩,hd⟩,hsub⟩,hprod⟩⟩ := h
  apply product_witness n k L hk hlen hd (fun p h => hp p (hsub p h))
  change L.prod = (f k).1 at hprod
  rw [hf k] at hprod
  exact hprod

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 9000 in
lemma first_counts : ∀ n ≤ 30, ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = n := by
  apply table_sound
    [(1,[]),
      (3,[2]),
      (8,[3,7]),
      (15,[2,5,61]),
      (20,[3,5,11,41]),
      (44,[3,43,89,199,307]),
      (40,[3,5,7,11,41,2161]),
      (70,[5,11,13,29,71,911,141961]),
      (128,[3,7,47,127,1087,2207,4481,186812208641]),
      (80,[3,5,7,11,41,47,1601,2161,3041]),
      (165,[2,5,61,89,661,19801,86461,474541,518101,900241]),
      (140,[3,5,11,13,29,41,71,281,911,141961,12317523121]),
      (176,[3,7,43,47,89,199,263,307,881,967,93058241,562418561]),
      (260,[3,5,11,41,131,233,521,2081,3121,24571,90481,14736206161,
        42426476041450801]),
      (308,[3,13,29,43,89,199,281,307,229769,988681,4832521,9321929,
        15252467,900164950225760603]),
      (320,[3,5,7,11,41,47,641,1087,1601,2161,2207,3041,
        4481,23725145626561,878132240443974874201601]),
      (352,[3,7,43,47,89,199,263,307,881,967,1409,2207,
        93058241,562418561,6086461133983,319702847642258783]),
      (460,[3,5,11,41,139,461,1151,1381,4969,5981,28657,275449,
        324301,686551,2441738887963981,3116523496881881,2224700455311857347241]),
      (380,[3,5,11,37,41,113,191,761,2281,4561,9349,29641,
        41611,29134601,67735001,87382901,782747561,174795553490801]),
      (640,[3,5,7,11,41,47,127,641,1087,1601,2161,2207,
        3041,4481,186812208641,23725145626561,878132240443974874201601,62379555831803099867272961,5079180256659675431743744001]),
      (704,[3,7,43,47,89,199,263,307,881,967,1087,1409,
        2207,4481,93058241,562418561,6086461133983,319702847642258783,3891324187650256896001,1931734634522754726108707718410439174358483201]),
      (520,[3,5,7,11,41,103,131,233,521,2081,2161,3121,
        24571,90481,21183761,57089761,102193207,1932300241,14736206161,5836312049326721,42426476041450801]),
      (680,[3,5,7,11,41,67,1361,1597,2161,3571,5441,9521,
        40801,63443,897601,1158551,12760031,3415914041,23230657239121,11614654211954032961,17276792316211992881,3834936832404134644974961]),
      (760,[3,5,7,11,37,41,113,191,761,2161,2281,4561,
        9349,29641,41611,29134601,67735001,87382901,782747561,15062006801,174795553490801,1091346396980401,104641758597793369564291770632634826877317038542801]),
      (920,[3,5,7,11,41,139,461,1151,1381,2161,4969,5981,
        28657,217121,253367,275449,324301,686551,9506372193863,28677143808961,2441738887963981,3116523496881881,2224700455311857347241,6005637578455656716285540173350865292588894394197418401]),
      (1144,[3,7,43,89,103,199,233,263,307,521,881,967,
        5147,8581,90481,1957099,2120119,66992641,102193207,1784714380021,557558314698529,2441129996120243,1929584153756850496621,13092861035652370656608696909281,
        563504519143107704829108230319955765370106413332631265653477323623652254765409]),
      (980,[3,5,11,13,29,41,71,97,281,491,911,1471,
        5881,7841,99961,141961,631121,6168709,88972241,599786069,4353947431,12317523121,459807660691,61025309469041,
        128955073914024460192651484843195641,33537683195074386504970032502263745564778952960326126761]),
      (1280,[3,5,7,11,41,47,127,641,1087,1601,2161,2207,
        3041,4481,40961,119809,186812208641,23725145626561,6780056714526721,8200100029286401,151654236902860817921,4698167634523379875583,878132240443974874201601,952510147649352149463041,
        62379555831803099867272961,305157902492334788859520001,5079180256659675431743744001]),
      (1190,[5,11,13,29,71,239,911,1597,2381,3571,9521,10711,
        141961,1158551,12760031,20786921,3415914041,8310112721,9022425301,552241075891,27932732439809,150705552969371,728172423628721,2535918135079561,
        61859474392640261,159512939815855788121,4651115729702571326164661,226933236739177149692402935818041]),
      (1330,[5,11,13,29,37,71,113,191,761,911,3457,9349,
        29641,41611,42293,141961,7123481,51734341,67735001,87382901,748787341,1655770201,10694421739,2152958650459,
        351301301942501,127654132789883268521,653745898640081439497994347696773261,121350293508255150886076715657270663061,929967340482033846923210210831820066103506705843823801]),
      (1040,[3,5,7,11,41,47,103,131,233,521,1601,2081,
        2161,3041,3121,3329,24571,90481,21183761,57089761,102193207,106513889,325759201,1932300241,
        14736206161,44729401601,1088663430401,5836312049326721,42426476041450801,3664070903679134651504147239691801017828556945985573198721])]
    _ certified 30
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a095224_R1.H2 := by
  intro h₁ h₂ n _
  rcases le_or_gt n 30 with hn|hn
  · exact first_counts n hn
  · exact larger_counts h₁ h₂ n hn

end OMA.R_oeis_a095224_R1_H2_R2
