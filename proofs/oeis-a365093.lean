import OMAStatements.S_oeis_a365093
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.A365093Aux
open OMA.S_oeis_a365093

/-- smallest divisor search with square-root cutoff -/
def sd : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | f + 1, n, d => if n < d * d then n else if n % d = 0 then d else sd f n (d + 1)

theorem sd_eq (n : ℕ) (hn : 2 ≤ n) : ∀ f d, 2 ≤ d → d ≤ Nat.minFac n → n < d + f →
    sd f n d = Nat.minFac n := by
  intro f
  induction f with
  | zero =>
    intro d hd hm hlt
    have := Nat.minFac_le (show 0 < n by omega)
    omega
  | succ f ih =>
    intro d hd hm hlt
    simp only [sd]
    by_cases h1 : n < d * d
    · rw [if_pos h1]
      by_contra hne
      have hnp : ¬ n.Prime := fun hp => hne (hp.minFac_eq).symm
      have := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
      have : d * d ≤ Nat.minFac n * Nat.minFac n := Nat.mul_le_mul hm hm
      rw [sq] at *
      omega
    · rw [if_neg h1]
      by_cases h2 : n % d = 0
      · rw [if_pos h2]
        have := Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero h2)
        omega
      · rw [if_neg h2]
        apply ih (d + 1) (by omega) _ (by omega)
        rcases Nat.lt_or_ge d (Nat.minFac n) with h | h
        · omega
        · have : d = Nat.minFac n := le_antisymm hm h
          exfalso; apply h2
          rw [this]; exact Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)

/-- strip factors of p -/
def vp (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | f + 1, n => if n % p = 0 then ((vp p f (n / p)).1 + 1, (vp p f (n / p)).2) else (0, n)

theorem vp_spec (p : ℕ) (hp : 2 ≤ p) : ∀ f n, 1 ≤ n → n ≤ f →
    n = p ^ (vp p f n).1 * (vp p f n).2 ∧ ¬ p ∣ (vp p f n).2 := by
  intro f
  induction f with
  | zero => intro n h1 h2; omega
  | succ f ih =>
    intro n h1 h2
    by_cases h : n % p = 0
    · simp only [vp, if_pos h]
      have hd : p ∣ n := Nat.dvd_of_mod_eq_zero h
      obtain ⟨c, hc⟩ := hd
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · subst h0; omega
        · omega
      have hdiv : n / p = c := by rw [hc]; exact Nat.mul_div_cancel_left c (by omega)
      have hcle : c ≤ f := by
        have : c < n := by rw [hc]; nlinarith
        omega
      rw [hdiv]
      obtain ⟨e1, e2⟩ := ih c hc1 hcle
      refine ⟨?_, e2⟩
      rw [pow_succ, hc]
      conv_lhs => rw [e1]
      ring
    · simp only [vp, if_neg h]
      refine ⟨by simp, fun hd => h (Nat.mod_eq_zero_of_dvd hd)⟩

noncomputable def G (q e : ℕ) : ℕ := (if q = 2 then 2 else 1 + A365092 (q - 1)) + A365092 e

theorem A_sum (n : ℕ) : A365092 n = ∑ q ∈ n.primeFactors, G q (n.factorization q) := by
  match n with
  | 0 => simp [A365092]
  | 1 => simp [A365092]
  | n + 2 =>
    rw [A365092]
    exact Finset.sum_attach (n + 2).primeFactors (fun q => G q ((n + 2).factorization q))

theorem A_mul (p e m : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hm : 1 ≤ m) (hpm : ¬ p ∣ m) :
    A365092 (p ^ e * m) = (if p = 2 then 2 else 1 + A365092 (p - 1)) + A365092 e + A365092 m := by
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hm0 : m ≠ 0 := by omega
  have hpf : (p ^ e * m).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hpe hm0, Nat.primeFactors_prime_pow (by omega) hp]
    rfl
  have hnot : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
  rw [A_sum,hpf,Finset.sum_insert hnot,A_sum m,Nat.factorization_mul hpe hm0,hp.factorization_pow]
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hpm,add_zero]
  refine congrArg (G p e + ·) (Finset.sum_congr rfl (fun q hq => ?_))
  have h : p ≠ q := fun eq => hnot (eq.symm ▸ hq)
  simp [Finsupp.single_apply,h]

/-- computable mirror -/
def g : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n < 2 then 0 else
      (if sd n n 2 = 2 then 2 else 1 + g f (sd n n 2 - 1)) +
        g f (vp (sd n n 2) n n).1 + g f (vp (sd n n 2) n n).2

theorem g_eq : ∀ f n, n ≤ f → g f n = A365092 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; simp [g, A365092]
  | succ f ih =>
    intro n hn
    simp only [g]
    by_cases h2 : n < 2
    · rw [if_pos h2]
      interval_cases n <;> simp [A365092]
    · rw [if_neg h2]
      have hn2 : 2 ≤ n := by omega
      have hsd : sd n n 2 = Nat.minFac n :=
        sd_eq n hn2 n 2 le_rfl (Nat.Prime.two_le (Nat.minFac_prime (by omega))) (by omega)
      rw [hsd]
      set p := Nat.minFac n with hpdef
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      obtain ⟨e1, e2⟩ := vp_spec p hp.two_le n n (by omega) le_rfl
      set e := (vp p n n).1
      set m := (vp p n n).2
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h => e2 (h.symm ▸ dvd_zero p))
      have he1 : 1 ≤ e := by
        by_contra! h
        rw [show e = 0 by omega,pow_zero,one_mul] at e1
        exact e2 (e1 ▸ hpn)
      have hpe : 2 ≤ p ^ e := hp.two_le.trans ((pow_one p).symm.le.trans
        (Nat.pow_le_pow_right hp.pos he1))
      have hmlt : m < n := by rw [e1]; nlinarith
      have helt : e < n := (Nat.lt_two_pow_self (n:=e)).trans_le
        ((Nat.pow_le_pow_left hp.two_le e).trans ((Nat.le_mul_of_pos_right _ hm1).trans_eq e1.symm))
      have hplt : p-1 < n := by
        have := Nat.minFac_le (show 0 < n by omega)
        omega
      rw [ih e (by omega),ih m (by omega),ih (p-1) (by omega)]
      conv_rhs => rw [e1]
      exact (A_mul p e m hp he1 hm1 e2).symm

-- Check disjoint intervals to keep the individual kernel computations small.
theorem chk (i : Fin 17) : (List.range' (130*i.val) 130).all (fun k => g k k != 28) = true := by
  fin_cases i <;> decide +kernel

theorem v47 : g 47 47 = 14 := by decide +kernel

theorem v2447 : g 2447 2447 = 28 := by decide +kernel

end OMA.A365093Aux

open OMA.S_oeis_a365093 OMA.A365093Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365093.main) := by
  intro h
  have ha : a 14 ≤ 47 :=
    Nat.sInf_le (s := {k : ℕ | 1 ≤ k ∧ A365092 k = 14})
      ⟨by decide,(g_eq 47 47 le_rfl).symm.trans v47⟩
  have hb : a 28 ≤ 2209 := (h 14 14 (by decide) (by decide)).trans (Nat.mul_le_mul ha ha)
  have he : ({k : ℕ | 1 ≤ k ∧ A365092 k = 28} : Set ℕ).Nonempty :=
    ⟨2447,by decide,(g_eq 2447 2447 le_rfl).symm.trans v2447⟩
  have hc : A365092 (a 28) = 28 := (Nat.sInf_mem he).2
  have := List.all_eq_true.mp (chk ⟨a 28/130,by omega⟩) (a 28)
    (List.mem_range'_1.mpr (by dsimp only; omega))
  rw [g_eq _ _ le_rfl,hc] at this
  contradiction
