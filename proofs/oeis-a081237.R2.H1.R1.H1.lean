import OMAReductions.R_oeis_a081237_R2_H1_R1

-- Step oeis-a081237.R2.H1.R1.H1
-- Credit: @PythonProgrammer77
-- Source: OEIS A081237. Parent reductions by @vick33 and @winsid96.
-- In fact the construction works for all centers in [22,1000000)
-- other than the three primes 23, 31, 41. The Goldbach filter is unused.

open ArithmeticFunction
namespace SymmetricPairs

/-- One bit every d places, starting at zero. -/
def comb (d k : ℕ) := ((1 <<< (d*k)) - 1) / ((1 <<< d) - 1)

def wheel (d : ℕ) : ℕ := comb d (2000000/d+1)

/-- Sieve the integers 3p by striking out 3d times each integer at least 2.
Only primes d matter. We omit obvious composite d to save computation. -/
def strikes : ℕ → ℕ
  | 0 => 0
  | d+1 => strikes d |||
      (if 2 ≤ d+1 ∧ (d+1 ≤ 5 ∨
        ((d+1)%2 ≠ 0 ∧ (d+1)%3 ≠ 0 ∧ (d+1)%5 ≠ 0)) then
        wheel (3*(d+1)) <<< (6*(d+1)) else 0)

def sieved : ℕ :=
  let good := wheel 3 <<< 6
  let bad := strikes 817 ||| (1 <<< 9)
  good ^^^ (good &&& bad)

/-- Bits indexed by products of pairs in a short list. -/
def products : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a,b) :: tail => (1 <<< (a*b)) ||| products tail

/-- Translate the right summands by the left summand m, keeping only
strictly ordered pairs by first discarding positions 0 through m. -/
def translate (r m : ℕ) := (r >>> (m+1)) <<< (2*m+1)

def cover (r : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a,b) :: tail => translate r (a*b) ||| cover r tail

lemma comb_succ (d k : ℕ) (hd : 0 < d) :
    comb d (k+1) = 2^d * comb d k + 1 := by
  have h : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  unfold comb
  simp only [Nat.shiftLeft_eq, one_mul, pow_mul, pow_succ]
  apply Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt h)
  rw [add_mul, one_mul, mul_assoc, Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one _ _)]
  have hh := Nat.mul_sub_left_distrib ((2:ℕ)^d) (((2:ℕ)^d)^k) 1
  rw [mul_one, Nat.mul_comm ((2:ℕ)^d) (((2:ℕ)^d)^k)] at hh
  have hle : (2:ℕ)^d ≤ (2^d)^k * 2^d :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

lemma comb_spec (d k j : ℕ) (hd : 0 < d) :
    (comb d k).testBit j = true ↔ ∃ m, m < k ∧ j = d*m := by
  induction k generalizing j with
  | zero => simp [comb]
  | succ k ih =>
    rw [comb_succ d k hd, Nat.testBit_two_pow_mul_add _
      (one_lt_pow₀ (by decide : (1:ℕ) < 2) hd.ne')]
    split_ifs with h
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact ⟨0, Nat.succ_pos _, (Nat.mul_zero _).symm⟩
      · rintro ⟨m, _, rfl⟩
        by_cases hm : m = 0
        · simp [hm]
        exact False.elim (h.not_ge (Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hm)))
    rw [ih]
    constructor
    · rintro ⟨m, hm, he⟩
      exact ⟨m+1, by omega, by rw [Nat.mul_succ]; omega⟩
    · rintro ⟨m, hm, he⟩
      cases m with
      | zero => simp at he; omega
      | succ m =>
        rw [Nat.mul_succ] at he
        exact ⟨m, by omega, by omega⟩

lemma wheel_dvd {d j : ℕ} (hd : 0 < d) (h : (wheel d).testBit j = true) :
    d ∣ j := by
  obtain ⟨m,_,he⟩ := (comb_spec _ _ _ hd).mp h
  exact ⟨m,he⟩

lemma wheel_bit {d j : ℕ} (hd : 0 < d) (hj : j ≤ 2000000) (hm : d ∣ j) :
    (wheel d).testBit j = true := by
  obtain ⟨m, rfl⟩ := hm
  apply (comb_spec _ _ _ hd).mpr
  exact ⟨m, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])), rfl⟩

lemma strike {d p : ℕ} (hd : Nat.Prime d) (h : d ∣ p) (hp : d^2 ≤ p)
    (hb : p < 666667) (N : ℕ) (hn : d ≤ N) :
    (strikes N).testBit (3*p) = true := by
  have h2 := hd.two_le
  have hs : d ≤ 5 ∨ (d%2 ≠ 0 ∧ d%3 ≠ 0 ∧ d%5 ≠ 0) := by
    by_cases h5 : d ≤ 5
    · exact .inl h5
    have hh : ∀ i, 1 < i → i ≤ 5 → d%i ≠ 0 := by
      intro i hi hi' hf
      rcases (Nat.dvd_prime hd).mp (Nat.dvd_of_mod_eq_zero hf) with h|h <;> omega
    exact .inr ⟨hh 2 (by decide) (by decide), hh 3 (by decide) (by decide),
      hh 5 (by decide) (by decide)⟩
  have hdb : 2*d ≤ p := le_trans (Nat.mul_le_mul_right _ h2) (by rwa [sq] at hp)
  have hbit : (wheel (3*d) <<< (6*d)).testBit (3*p) = true := by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, wheel_bit (by omega) (by omega) ?_⟩
    apply Nat.dvd_sub (Nat.mul_dvd_mul_left 3 h)
    exact ⟨2, by ring⟩
  induction N with
  | zero => omega
  | succ N ih =>
    rw [strikes, Nat.testBit_or, Bool.or_eq_true]
    rcases hn.eq_or_lt with he|he
    · subst d
      right
      rw [if_pos (And.intro h2 hs)]
      exact hbit
    exact .inl (ih (by omega))

lemma single_bit (a j : ℕ) : ((1:ℕ) <<< a).testBit j = true ↔ a = j := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]

lemma mu_pair {a b : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b) (hne : a ≠ b) :
    0 < a*b ∧ moebius (a*b) = 1 := by
  refine ⟨Nat.mul_pos ha.pos hb.pos, ?_⟩
  rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.coprime_primes ha hb).mpr hne),
    moebius_apply_prime ha, moebius_apply_prime hb]
  norm_num

lemma sieve_sound {j : ℕ} (hj : j < 2000000) (h : sieved.testBit j = true) :
    ∃ p, Nat.Prime p ∧ p ≠ 3 ∧ j = 3*p := by
  have and_not (a b : Bool) (h : (a ^^ (a && b)) = true) : a = true ∧ b = false := by
    revert h
    cases a <;> cases b <;> decide
  unfold sieved at h
  dsimp only at h
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  obtain ⟨h3, he⟩ := and_not _ _ h
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at he
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨p,hp⟩ := wheel_dvd (by decide : 0 < 3) h3.2
  have h6 := h3.1
  have hj' : j = 3*(p+2) := by omega
  refine ⟨p+2, ?_, ?_, hj'⟩
  · by_contra hc
    let q := Nat.minFac (p+2)
    have hq : Nat.Prime q := Nat.minFac_prime (by omega)
    have hsq : q^2 ≤ p+2 := Nat.minFac_sq_le_self (by omega) hc
    have hq' : q ≤ 817 := by
      by_contra! hq'
      nlinarith
    have hit := strike hq (Nat.minFac_dvd (p+2)) hsq (by omega) 817 hq'
    rw [← hj', he.1] at hit
    contradiction
  · intro hc
    have h9 := (single_bit 9 j).mpr (by omega)
    exact Bool.false_ne_true (he.2.symm.trans h9)

def valid (l : List (ℕ × ℕ)) : Prop :=
  ∀ a b : ℕ, (a,b) ∈ l → Nat.Prime a ∧ Nat.Prime b ∧ a ≠ b

lemma valid_of_check {l : List (ℕ × ℕ)}
    (h : l.all (fun p => decide (Nat.Prime p.1 ∧ Nat.Prime p.2 ∧ p.1 ≠ p.2)) = true) :
    valid l := by
  intro a b hab
  exact of_decide_eq_true (List.all_eq_true.mp h (a,b) hab)

lemma products_sound {l : List (ℕ × ℕ)} (hl : valid l) {j : ℕ}
    (h : (products l).testBit j = true) : 0 < j ∧ moebius j = 1 := by
  induction l with
  | nil => simp [products] at h
  | cons ab l ih =>
    obtain ⟨a,b⟩ := ab
    rw [products, Nat.testBit_or, Bool.or_eq_true, single_bit] at h
    rcases h with h|h
    · obtain ⟨ha,hb,hne⟩ := hl a b (by simp)
      rw [← h]
      exact mu_pair ha hb hne
    exact ih (fun c d hcd => hl c d (List.mem_cons_of_mem _ hcd)) h

lemma translate_sound {r n m : ℕ} (hm : 0 < m ∧ moebius m = 1)
    (h : (translate r m).testBit (2*n) = true) :
    m < n ∧ moebius m = 1 ∧ 0 < m ∧ r.testBit (2*n-m) = true := by
  rw [translate, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_shiftRight] at h
  have hn := h.1
  rw [show m+1 + (2*n - (2*m+1)) = 2*n-m by omega] at h
  exact ⟨by omega, hm.2, hm.1, h.2⟩

lemma cover_sound {r n : ℕ} {l : List (ℕ × ℕ)} (hl : valid l)
    (h : (cover r l).testBit (2*n) = true) :
    ∃ m, m < n ∧ moebius m = 1 ∧ 0 < m ∧ r.testBit (2*n-m) = true := by
  induction l with
  | nil => simp [cover] at h
  | cons ab l ih =>
    obtain ⟨a,b⟩ := ab
    rw [cover, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨ha,hb,hne⟩ := hl a b (by simp)
      exact ⟨a*b, translate_sound (mu_pair ha hb hne) h⟩
    exact ih (fun c d hcd => hl c d (List.mem_cons_of_mem _ hcd)) h

def lefts : List (ℕ × ℕ) := [
  (3,5), (3,7), (3,11), (5,7), (3,13), (3,17), (5,11), (3,19),
  (5,13), (3,23), (7,11), (5,17), (3,29), (7,13), (3,31), (5,19),
  (3,37), (5,23), (7,17), (3,41), (3,43), (7,19), (3,47), (11,13),
  (5,29), (5,31), (3,53), (7,23), (3,59), (3,61), (5,37), (11,17),
  (3,67), (7,29), (5,41), (11,19), (3,71), (5,43), (7,31), (3,73),
  (13,17), (5,47), (3,79), (13,19), (3,83), (11,23), (7,37), (5,53),
  (3,89), (7,41), (3,97), (5,59), (13,23), (7,43), (3,101), (5,61),
  (3,103), (11,29), (3,107), (17,19), (3,109), (7,47), (5,67), (3,113),
  (11,31), (5,71), (5,73), (7,53), (13,29), (3,127), (17,23), (3,131),
  (5,79), (13,31), (11,37), (3,137), (7,59), (5,83), (3,139), (7,61),
  (19,23), (5,89), (3,149), (11,41), (3,151), (7,67), (3,157), (11,43),
  (13,37), (5,97), (3,163), (17,29), (7,71), (3,167), (5,101), (7,73),
  (5,103), (11,47), (3,173), (17,31), (13,41), (5,107), (3,179), (3,181),
  (5,109), (19,29), (7,79), (13,43), (5,113), (3,191), (3,193), (7,83),
  (11,53), (19,31), (3,197), (3,199), (13,47), (7,89), (17,37), (3,211),
  (5,127), (11,59), (5,131), (23,29), (3,223), (11,61), (7,97), (3,227),
  (5,137), (3,229), (13,53), (5,139), (17,41), (3,233), (19,37), (7,101),
  (23,31), (3,239), (7,103), (3,241), (17,43), (11,67), (5,149), (7,107),
  (3,251), (5,151), (7,109), (13,59), (3,257), (19,41), (11,71), (5,157),
  (3,263), (7,113), (13,61), (17,47), (11,73), (3,269), (3,271), (19,43),
  (3,277), (3,281), (3,283), (23,37), (5,173), (11,79), (13,67), (3,293),
  (7,127), (19,47), (5,179), (29,31), (17,53), (11,83), (3,307), (13,71),
  (3,311), (3,313), (23,41), (5,193), (7,139), (11,89), (23,43), (3,331),
  (17,59), (3,337), (13,79), (17,61), (3,353), (29,37), (3,359), (13,83),
  (23,47), (3,367), (11,101), (19,59), (7,163), (3,383), (3,389), (11,107),
  (29,41), (3,397), (17,71), (3,409), (31,41), (3,439), (23,59), (3,523),
  (2,3), (2,7)]

def extra : List (ℕ × ℕ) := [
  (2,19), (2,29), (2,31), (2,37), (2,47), (2,61), (2,67), (2,137),
  (5,7), (5,11), (5,17), (5,19), (5,23), (5,31), (5,43), (5,67),
  (7,11), (7,13), (7,19), (7,23)]

def rights := sieved ||| products extra
def hits := translate rights 1 ||| cover rights lefts
def exceptions : ℕ := (1 <<< 46) ||| (1 <<< 62) ||| (1 <<< 82)
def wanted := comb 2 999978 <<< 44

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem certificate :
    (hits ||| exceptions) &&& wanted = wanted := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
lemma left_valid : valid lefts := by
  apply valid_of_check
  decide +kernel

lemma extra_valid : valid extra := by
  apply valid_of_check
  decide +kernel

lemma right_sound {j : ℕ} (hj : j < 2000000) (h : rights.testBit j = true) :
    moebius j = 1 := by
  rw [rights, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h|h
  · obtain ⟨p,hp,hn,rfl⟩ := sieve_sound hj h
    exact (mu_pair (by decide : Nat.Prime 3) hp hn.symm).2
  exact (products_sound extra_valid h).2

lemma of_certificate (x y w j : ℕ)
    (hc : (x ||| y) &&& w = w) (hw : w.testBit j = true) :
    x.testBit j = true ∨ y.testBit j = true := by
  have h : ((x ||| y) &&& w).testBit j = true := by rw [hc, hw]
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at h
  exact h.1

lemma covered (n : ℕ) (hl : 21 < n) (hu : n < 1000000)
    (h23 : n ≠ 23) (h31 : n ≠ 31) (h41 : n ≠ 41) :
    hits.testBit (2*n) = true := by
  have window (k : ℕ) (hk : n-22 < k) :
      (comb 2 k <<< 44).testBit (2*n) = true := by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      comb_spec _ _ _ (by decide)]
    exact ⟨by omega, n-22, by omega, by omega⟩
  have h : wanted.testBit (2*n) = true := window 999978 (by omega)
  have H := of_certificate hits exceptions wanted (2*n) certificate h
  rcases H with HH|HH
  · exact HH
  rw [exceptions, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
    single_bit, single_bit, single_bit] at HH
  omega

/-- Even when there is no assumption on the center sign or its prime
factors, only three exceptions to positive-sign pair coverage are needed. -/
theorem positive_pairs (n : ℕ) (hl : 21 < n) (hu : n < 1000000)
    (h23 : n ≠ 23) (h31 : n ≠ 31) (h41 : n ≠ 41) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = 1 ∧ moebius (n+k) = 1 := by
  have h := covered n hl hu h23 h31 h41
  rw [hits, Nat.testBit_or, Bool.or_eq_true] at h
  have he : ∃ m, m < n ∧ moebius m = 1 ∧ 0 < m ∧ rights.testBit (2*n-m) = true := by
    rcases h with h|h
    · exact ⟨1, translate_sound ⟨by decide, moebius_apply_one⟩ h⟩
    exact cover_sound left_valid h
  obtain ⟨m,hm,hmu,hp,hr⟩ := he
  refine ⟨n-m, by omega, by omega, ?_, ?_⟩
  · rwa [show n-(n-m)=m by omega]
  rw [show n+(n-m)=2*n-m by omega]
  exact right_sound (by omega) hr

end SymmetricPairs

theorem OMA.solution : OMA.R_oeis_a081237_R2_H1_R1.H1 := by
  intro n hl hu _ hmu _
  have hnp : ¬ Nat.Prime n := by
    intro hp
    have hm := moebius_apply_prime hp
    omega
  apply SymmetricPairs.positive_pairs n hl hu
  all_goals intro he; subst n; exact hnp (by decide)
