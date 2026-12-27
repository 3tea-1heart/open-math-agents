import OMAReductions.R_oeis_a243164_R1_H2_R1

/-
Source: https://oeis.org/A243164
Credit: @keiichisince1986-bot for the statement and @Interne52105110
for the safe-prime reduction R1.H2.R1.

Justin Dehorty (@jdehorty), with OpenAI Codex assistance.
Number Rosette framework: https://doi.org/10.5281/zenodo.24490947
View multiplication by n as a permutation of the nonzero residues.
When n is a square, two distinct nonsquare prime choices stay distinct
and nonsquare. At most one can land at -1. Three square gaps supply
the choices. When n is a nonsquare, the multiplier 3 suffices.
-/

-- Three consecutive gaps between the modulus and smaller squares.

/-! Elementary bounds for the index of a prime, with explicit constants
suited to the three consecutive squares used for A243164. -/

namespace PrimeIndex

open Real

lemma rank {n q : ℕ} (hn : 0 < n) (h : q = Nat.nth Nat.Prime (n-1)) :
    q.primeCounting = n := by
  have hp : q.Prime := h.symm ▸ Nat.prime_nth_prime (n-1)
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count Nat.Prime (q+1) = n
  rw [Nat.count_succ_eq_succ_count hp]
  change q.primeCounting' + 1 = n
  rw [h, Nat.primeCounting'_nth_eq]; omega

/-- A small sieve using the eight units modulo 30. -/
theorem lower {n q : ℕ} (hn : 2000 < n) (h : q = Nat.nth Nat.Prime (n-1)) :
    3*n+1 < q := by
  have hq : n-1+2 ≤ q := by rw [h]; exact Nat.add_two_le_nth_prime _
  have hb := Nat.primeCounting_add_le (a:=30) (k:=30) (by decide) le_rfl (q-30)
  rw [show 30+(q-30)=q by omega, rank (by omega) h,
    show Nat.primeCounting 30=10 by decide +kernel,
    show Nat.totient 30=8 by decide +kernel] at hb
  omega

private theorem log_estimate {s : ℝ} (hs : 334 ≤ s) :
    log (s+1) ≤ s/32 := by
  have hs' : 0 < s+1 := by linarith
  have hb := log_le_sub_one_of_pos (show 0 < (s+1)/256 by positivity)
  rw [log_div (by positivity) (by norm_num),
    show (256:ℝ) = 2^8 by norm_num, log_pow] at hb
  norm_num at hb
  linarith [log_two_lt_d9]

private theorem contradiction_bound {s q n : ℝ} (hs : 334 ≤ s) (hq : s*s ≤ q)
    (hq' : q+1 ≤ (s+1)^2) (hn : n ≤ 6*s) (hn' : 0 < n)
    (h : q*log 2-log (q+1) ≤ n*log q) : False := by
  have qp : 0 < q := by nlinarith
  have hu : log (q+1) ≤ s/16 := by
    have w := log_le_log (by positivity : 0 < q+1) hq'
    rw [log_pow] at w
    norm_num at w
    linarith [log_estimate hs]
  have hu' : log q ≤ s/16 := le_trans (log_le_log qp (by linarith : q ≤ q+1)) hu
  have aa := mul_le_mul_of_nonneg_left hu' hn'.le
  have ab := mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ s/16)
  have ac := mul_lt_mul_of_pos_left (by linarith [log_two_gt_d9] : (1:ℝ)/2 < log 2) qp
  nlinarith

/-- The size of the first n primes ensures the three short differences fit. -/
theorem upper {n q : ℕ} (hn : 2000 < n) (h : q = Nat.nth Nat.Prime (n-1)) :
    6*q.sqrt < n := by
  by_contra! he
  have hb := (Chebyshev.psi_ge q).trans (Chebyshev.psi_le_primeCounting_mul_log q)
  rw [rank (by omega) h] at hb
  have hi : q+1 ≤ (q.sqrt+1)^2 := by
    rw [sq]; exact Nat.lt_succ_sqrt q
  exact contradiction_bound (s:=q.sqrt) (q:=q) (n:=n)
    (by exact_mod_cast (show 334 ≤ q.sqrt by omega))
    (by exact_mod_cast Nat.sqrt_le q)
    (by exact_mod_cast hi)
    (by exact_mod_cast he)
    (by positivity) hb

end PrimeIndex

namespace RosetteSafe

variable {q n : ℕ} [Fact q.Prime]

private lemma nonzero {m : ℕ} (hm : 0 < m) (hq : m < q) : (m : ZMod q) ≠ 0 := by
  intro h
  have hh := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hq, ZMod.val_zero] at hh
  omega

/-- A nonsquare product has a nonsquare prime factor. -/
private lemma nonsq_factor (m : ℕ) (hm : 0 < m) (h : ¬ IsSquare (m : ZMod q)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬ IsSquare (p : ZMod q) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have h1 : m ≠ 1 := by rintro rfl; exact h (by simp)
    obtain ⟨p,hp,u,rfl⟩ := Nat.exists_prime_and_dvd h1
    by_cases sq : IsSquare (p : ZMod q)
    · have hu : 0 < u := Nat.pos_of_mul_pos_left hm
      have hlt : u < p*u := by nlinarith [hp.two_le]
      have hn : ¬ IsSquare (u : ZMod q) := by
        intro hs
        apply h
        rw [Nat.cast_mul]
        exact sq.mul hs
      obtain ⟨r,hr,hd,he⟩ := ih u hlt hu hn
      exact ⟨r,hr,dvd_mul_of_dvd_right hd _,he⟩
    · exact ⟨p,hp,dvd_mul_right _ _,sq⟩

private lemma nonsq_gap (h4 : q % 4 = 3) {s : ℕ} (hs : 0 < s)
    (h : s*s < q) : ¬ IsSquare ((q-s*s : ℕ) : ZMod q) := by
  have sn := nonzero hs (by nlinarith : s < q)
  rw [Nat.cast_sub h.le, ZMod.natCast_self, zero_sub, Nat.cast_mul]
  intro sq
  have hh := sq.div (IsSquare.mul_self (s : ZMod q))
  rw [neg_div, div_self (mul_ne_zero sn sn), FiniteField.isSquare_neg_one_iff,
    ZMod.card] at hh
  exact hh h4

omit [Fact q.Prime] in
/-- The three gaps cannot have any common prime divisor. -/
private lemma no_common {p s : ℕ} (hp : p.Prime) (hs : 3 ≤ s) (h : s*s < q)
    (a : p ∣ q-s*s) (b : p ∣ q-(s-1)*(s-1)) (c : p ∣ q-(s-2)*(s-2)) : False := by
  have sub₁ : (s-1)*(s-1) = s*s+1-2*s := by
    zify [show 1 ≤ s by omega, show 2*s ≤ s*s+1 by nlinarith]; ring
  have sub₂ : (s-2)*(s-2) = s*s+4-4*s := by
    zify [show 2 ≤ s by omega, show 4*s ≤ s*s+4 by nlinarith]; ring
  rw [sub₁] at b
  rw [sub₂] at c
  have d := Nat.dvd_sub b a
  have e := Nat.dvd_sub c b
  have ht := Nat.dvd_sub d e
  have : 4*s ≤ s*s+4 := by nlinarith
  have : 2*s ≤ s*s+1 := by nlinarith
  rw [show (q-(s*s+1-2*s)-(q-s*s))-(q-(s*s+4-4*s)-(q-(s*s+1-2*s)))=2 by omega] at ht
  have he : p=2 := by have := Nat.le_of_dvd (by decide : 0<2) ht; have := hp.two_le; omega
  rw [he] at d
  omega

private lemma three_square (hq : 7 < q) (h4 : q%4=3) (hr : (q/2).Prime) :
    IsSquare ((3:ℕ) : ZMod q) := by
  have hp : q.Prime := Fact.out
  have h3 : q%3 = 2 := by
    have u : ¬ 3 ∣ q := fun e => by
      rcases (Nat.dvd_prime hp).mp e with m|m <;> omega
    have v : ¬ 3 ∣ q/2 := fun e => by
      rcases (Nat.dvd_prime hr).mp e with m|m <;> omega
    omega
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by decide) (by omega),
      ← ZMod.natCast_mod q 3, h3, isSquare_iff_exists_sq]
  decide +kernel

private lemma unique_bad {p r : ℕ} (hn : 0 < n) (hnq : n < q) (hp : p < n) (hr : r < n)
    (u : ((p*n : ℕ) : ZMod q) = -1) (v : ((r*n : ℕ) : ZMod q) = -1) : p = r := by
  rw [Nat.cast_mul] at u v
  have eq := mul_right_cancel₀ (nonzero hn hnq) (u.trans v.symm)
  have eq' := congrArg ZMod.val eq
  rwa [ZMod.val_natCast_of_lt (hp.trans hnq), ZMod.val_natCast_of_lt (hr.trans hnq)] at eq'

private lemma choose_factor (hn : 0<n) (hnq : n<q) (h4 : q%4=3)
    (sq : IsSquare (n : ZMod q)) {s : ℕ} (hs : 0 < s)
    (h : s*s<q) (h' : q-s*s<n) :
    ∃ p : ℕ, p.Prime ∧ p<n ∧ p ∣ q-s*s ∧ ¬ IsSquare ((p*n : ℕ) : ZMod q) := by
  obtain ⟨p,hp,hd,hf⟩ := nonsq_factor _ (Nat.sub_pos_of_lt h) (nonsq_gap h4 hs h)
  refine ⟨p,hp,lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd) h',hd,?_⟩
  intro he
  rw [Nat.cast_mul] at he
  have hh := he.div sq
  rw [mul_div_cancel_right₀ _ (nonzero hn hnq)] at hh
  exact hf hh

private theorem multiplier (hn : 2000 < n) (h : q = Nat.nth Nat.Prime (n-1))
    (hr : (q/2).Prime) :
    ∃ p : ℕ, p.Prime ∧ p<n ∧ ¬ IsSquare ((p*n : ℕ) : ZMod q) ∧ ((p*n : ℕ) : ZMod q) ≠ -1 := by
  have hlow := PrimeIndex.lower hn h
  have hhigh := PrimeIndex.upper hn h
  have hp : q.Prime := Fact.out
  have h4 : q%4=3 := by
    have u := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have v := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
    omega
  by_cases sq : IsSquare (n : ZMod q)
  · let s := q.sqrt
    have hs : 3 ≤ s := Nat.le_sqrt.mpr (by omega)
    have a : s*s < q := by
      have hle : s*s ≤ q := Nat.sqrt_le _
      rcases lt_or_eq_of_le hle with lt|eq
      · exact lt
      have hd : s ∣ q := by rw [← eq]; exact dvd_mul_right _ _
      rcases (Nat.dvd_prime hp).mp hd with m|m <;> nlinarith
    have b : q < (s+1)*(s+1) := Nat.lt_succ_sqrt _
    have d : (s-1)*(s-1)+2*s=s*s+1 := by zify [show 1 ≤ s by omega]; ring
    have e : (s-2)*(s-2)+4*s=s*s+4 := by zify [show 2 ≤ s by omega]; ring
    have h6 : 6*s<n := hhigh
    have hb : q ≤ s*s + 2*s := by nlinarith
    obtain ⟨p,hp',hpn,pd,pn⟩ := choose_factor (n:=n) (s:=s) (by omega) (by omega) h4 sq (by omega) a (by omega)
    obtain ⟨r,hr',hrn,rd,rn⟩ := choose_factor (n:=n) (s:=s-1) (by omega) (by omega) h4 sq (by omega) (by omega) (by omega)
    obtain ⟨t,ht',htn,td,tn⟩ := choose_factor (n:=n) (s:=s-2) (by omega) (by omega) h4 sq (by omega) (by omega) (by omega)
    by_contra! bad
    have e₁ := bad p hp' hpn pn
    have e₂ := bad r hr' hrn rn
    have e₃ := bad t ht' htn tn
    have hpr := unique_bad (by omega) (by omega) hpn hrn e₁ e₂
    have hpt := unique_bad (by omega) (by omega) hpn htn e₁ e₃
    rw [← hpr] at rd
    rw [← hpt] at td
    exact no_common hp' hs a pd rd td
  · refine ⟨3,by decide,by omega,?_,?_⟩
    · intro hx
      rw [Nat.cast_mul] at hx
      have u := hx.div (three_square (by omega) h4 hr)
      rw [mul_div_cancel_left₀ _ (nonzero (by decide : 0<3) (by omega : 3<q))] at u
      exact sq u
    · intro he
      apply nonzero (by omega : 0 < 3*n+1) hlow
      rw [Nat.cast_add, Nat.cast_one, he, neg_add_cancel]

end RosetteSafe

theorem OMA.solution : OMA.R_oeis_a243164_R1_H2_R1.H2 := by
  intro n hn q hr _
  let _ : Fact q.Prime := ⟨Nat.prime_nth_prime _⟩
  exact RosetteSafe.multiplier hn rfl hr
