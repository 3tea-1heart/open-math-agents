import OMAReductions.R_oeis_a246907_R1_H2_R1_H3_R1

/-!
OEIS A246907. The entire prime-square branch.
Source: https://oeis.org/A246907
Credit: @jarrettbranch (R1), @shakayami (even branch), @marksbuild
(prime-square reduction and its strict gap, PR 255367).

The Number Rosette observation used here is a two-step return. In an even
geometric sum, the odd-prime powers can be paired at the residue -1,
so the sum carries the divisor q+1. The small excess of the outer divisor
sum forces this block to be a single prime. The excess on the remaining
cofactor then returns to 2A-1 modulo p, with no room for another turn.
-/

namespace SigmaOrbit

open ArithmeticFunction Finset

private theorem includeTwo {m d : ℕ} (hm : 0 < m) (h : d ∣ m) (hd : d < m) :
    m+d ≤ sigma 1 m := by
  rw [sigma_one_apply]
  have s : ({m,d} : Finset ℕ) ⊆ m.divisors := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩
    rw [Finset.mem_singleton.mp hi]
    exact Nat.mem_divisors.mpr ⟨h,hm.ne'⟩
  simpa [Finset.sum_pair, hd.ne'] using
    Finset.sum_le_sum_of_subset (f:=fun x : ℕ => x) s

private theorem simple {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [sum_range_succ,add_comm] using (sigma_one_apply_prime_pow (i:=1) hp)

private theorem evenBlock (q : ℕ) (j : ℕ) :
    q+1 ∣ ∑ i ∈ range (2*j), q^i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ _ (2*j+1), Finset.sum_range_succ _ (2*j), add_assoc]
    refine dvd_add ih ⟨q^(2*j),?_⟩
    rw [pow_succ q (2*j)]
    ring

private theorem even_source {m : ℕ} (hm : 0 < m) (hs : 2 ∣ sigma 1 m) :
    ∃ q ∈ m.primeFactors, q+1 ∣ sigma 1 m ∧ Odd (m.factorization q) := by
  let f (p : ℕ) := ∑ i ∈ range (m.factorization p+1), p^i
  have eq : sigma 1 m = ∏ p ∈ m.primeFactors, f p := by
    simpa [f] using sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) hm.ne'
  rw [eq] at hs ⊢
  obtain ⟨q,hq,h⟩ := ((Nat.prime_iff.mp Nat.prime_two).dvd_finsetProd_iff f).mp hs
  have oq : Odd q := by
    rcases (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd' with e|o
    · subst q
      have even : 2 ∣ f 2 := h
      have g : ∀ j : ℕ, (∑ i ∈ range (j+1), (2:ℕ)^i)+1 = 2*2^j := by
        intro j
        induction j with
        | zero => decide
        | succ j ih => rw [Finset.sum_range_succ _ (j+1),add_right_comm,ih,pow_succ];ring
      have k : f 2 + 1 = 2*2^(m.factorization 2) := g _
      omega
    · exact o
  have oc : Odd (m.factorization q) := by
    have hq2 : q ≡ 1 [MOD 2] := Nat.odd_iff.mp oq
    have e : f q ≡ ∑ _i ∈ range (m.factorization q+1), (1:ℕ) [MOD 2] := by
      apply Nat.ModEq.sum
      intro i _
      simpa only [one_pow] using hq2.pow i
    simp at e
    change f q % 2 = (m.factorization q + 1) % 2 at e
    rw [Nat.odd_iff];omega
  refine ⟨q,hq,dvd_trans ?_ (Finset.dvd_prod_of_mem f hq),oc⟩
  obtain ⟨j,hj⟩ := oc
  simpa only [f,show m.factorization q+1=2*(j+1) by omega] using evenBlock q (j+1)

end SigmaOrbit

namespace SigmaOrbit
open ArithmeticFunction Finset

private theorem large_divisor {m A p d : ℕ} (ha : 2 ≤ A)
    (hm : (3*A-1)*p^2 < m) (hs : sigma 1 m = 3*A*p^2)
    (hd : d ∣ m) (lt : 1 < d) : 3*A ≤ d := by
  obtain ⟨r,he⟩ := hd
  have pos : 0 < m := by omega
  have rp : 0 < r := Nat.pos_of_mul_pos_left (he ▸ pos : 0 < d*r)
  have less : r < m := by
    calc
      r = 1*r := by simp
      _ < d*r := Nat.mul_lt_mul_of_pos_right lt rp
      _ = m := he.symm
  have hh := includeTwo pos (show r ∣ m from ⟨d,he.trans (mul_comm _ _)⟩) less
  have eq : (3*A-1)*p^2 + p^2 = 3*A*p^2 := by
    rw [←Nat.succ_mul,show (3*A-1).succ=3*A by omega]
  have lt' : r < p^2 := by omega
  by_contra! small
  have h := Nat.mul_le_mul (show d ≤ 3*A-1 by omega) lt'.le
  omega

private theorem shares {A p t : ℕ} (ha : 2 ≤ A) (hp : p.Prime)
    (d : t ∣ 3*A*p^2) (lt : 3*A < t) : p ∣ t := by
  by_contra w
  have co : t.Coprime (p^2) := (hp.coprime_iff_not_dvd.mpr w).symm.pow_right _
  exact lt.not_ge (Nat.le_of_dvd (by omega) (co.dvd_of_dvd_mul_right d))

private theorem extract {A p m : ℕ} (ha : 2 ≤ A) (hp : p.Prime)
    (op : Odd p) (hm : (3*A-1)*p^2 < m)
    (even : 2 ∣ sigma 1 m) (hs : sigma 1 m = 3*A*p^2) :
    ∃ q r : ℕ, q.Prime ∧ m = q*r ∧ q.Coprime r ∧ p ∣ q+1 ∧ p ≤ q := by
  have pos : 0 < m := by omega
  obtain ⟨q,hq,d,odd⟩ := even_source pos even
  obtain ⟨pr,dq,_⟩ := Nat.mem_primeFactors.mp hq
  have bound := large_divisor ha hm hs dq pr.one_lt
  have pq : p ∣ q+1 := shares ha hp (hs ▸ d) (by omega)
  have pl := Nat.le_of_dvd (by omega : 0<q+1) pq
  have ge : p ≤ q := by
    rcases pr.eq_two_or_odd' with e|⟨x,hx⟩
    · omega
    obtain ⟨y,hy⟩ := op
    omega
  obtain ⟨r,he⟩ := dq
  refine ⟨q,r,pr,he,pr.coprime_iff_not_dvd.mpr ?_,pq,ge⟩
  intro qr
  have sq : q^2 ∣ m := by rw [he,pow_two];exact mul_dvd_mul_left _ qr
  have tw := (pr.pow_dvd_iff_le_factorization pos.ne').mp sq
  have th : 3 ≤ m.factorization q := by obtain ⟨y,hy⟩ := odd;omega
  have h3 := Nat.le_of_dvd pos ((pr.pow_dvd_iff_le_factorization pos.ne').mpr th)
  have bigger := Nat.pow_lt_pow_right pr.one_lt (by decide : 2 < 3)
  have hh := includeTwo pos sq (bigger.trans_le h3)
  have t := Nat.pow_le_pow_left ge 2
  have eq : (3*A-1)*p^2 + p^2 = 3*A*p^2 := by
    rw [←Nat.succ_mul,show (3*A-1).succ=3*A by omega]
  omega

end SigmaOrbit

namespace SigmaOrbit
open ArithmeticFunction Finset

private theorem contradiction {A p m : ℕ} (ha : 2 ≤ A) (hp : p.Prime)
    (op : Odd p) (pg : 2*A < p)
    (shape : m = (3*A-1)*p^2 + (2*A-1)*(p+1))
    (even : 2 ∣ sigma 1 m) (hs : sigma 1 m = 3*A*p^2) : False := by
  let s := 2*A-1
  have zz : s + 1=2*A := by dsimp [s]; omega
  have sp : 0 < s := by omega
  change m = (3*A-1)*p^2 + s*(p+1) at shape
  have hm : (3*A-1)*p^2 < m :=
    shape.symm ▸ Nat.lt_add_of_pos_right (by positivity)
  have pos : 0 < m := by omega
  have rem : m ≡ s [MOD p] := by
    rw [shape, mul_add s, mul_one,←add_assoc]
    have j : p ∣ (3*A-1)*p^2 + s*p :=
      dvd_add (dvd_mul_of_dvd_right (dvd_pow (dvd_refl _) (by decide : (2:ℕ) ≠ 0)) _)
        (dvd_mul_left _ _)
    simpa using (Nat.modEq_zero_iff_dvd.mpr j).add_right s
  obtain ⟨q,r,hq,prod,copr,pq,ge⟩ := extract ha hp op hm even hs
  have factor : sigma 1 m = (q+1)*sigma 1 r := by
    rw [prod,isMultiplicative_sigma.map_mul_of_coprime copr,simple hq]
  have qr : r ∣ m := ⟨q,prod.trans (mul_comm _ _)⟩
  have hr : 1 < r := by
    have rp := Nat.pos_of_mul_pos_left (prod ▸ pos : 0<q*r)
    by_contra! rr
    have eq : m=q := by simpa [show r=1 by omega] using prod
    have s0 : m+1 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (eq.symm ▸ pq)
    have bad := ((rem.add_right 1).symm.trans s0).eq_of_lt_of_lt (by omega) hp.pos
    omega
  have br := large_divisor ha hm hs qr hr
  have sr := includeTwo (show 0<r by omega) (one_dvd r) hr
  have pr : p ∣ sigma 1 r := shares ha hp
    (show sigma 1 r ∣ 3*A*p^2 by rw [←hs,factor];exact dvd_mul_left _ _) (by omega)
  let h := sigma 1 r-r
  have eh : h+r = sigma 1 r := Nat.sub_add_cancel (by omega)
  have upper : h < p := by
    have t : m + q*h + sigma 1 r = sigma 1 m := by
      rw [factor,prod,←eh];ring
    have eq : (3*A-1)*p^2 + p^2 = 3*A*p^2 := by
      rw [←Nat.succ_mul,show (3*A-1).succ=3*A by omega]
    by_contra! bad
    have xx : p^2 ≤ q*h := by rw [pow_two];exact Nat.mul_le_mul ge bad
    omega
  have hrem : h ≡ m [MOD p] := by
    apply Nat.ModEq.add_right_cancel' r
    rw [eh,prod,←Nat.succ_mul]
    exact (Nat.modEq_zero_iff_dvd.mpr pr).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left pq r)).symm
  have ident := (hrem.trans rem).eq_of_lt_of_lt upper (by omega)
  have rp : r.Prime := by
    refine Nat.prime_def_lt'.mpr ⟨hr,?_⟩
    intro d hd lt dv
    have lower := large_divisor ha hm hs (dv.trans qr) hd
    have hh := includeTwo (show 0 < r by omega) dv lt
    omega
  rw [simple rp] at eh
  omega

end SigmaOrbit

namespace SigmaOrbit
open ArithmeticFunction Finset

private theorem twoPow (k : ℕ) : sigma 1 (2^k)+1=2*2^k := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction k with
  | zero => decide
  | succ j ih =>
    rw [Finset.sum_range_succ _ (j+1),add_right_comm,ih,pow_succ]
    ring

theorem prime_square {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (ho : Odd p) :
    sigma 1 (2^k*p^2+sigma 1 (2^k*p^2)) ≠ 3*(2^k*p^2) := by
  intro sol
  let A := 2^k
  let m := A*p^2+sigma 1 (A*p^2)
  have ha : 2 ≤ A := by simpa [A] using Nat.pow_le_pow_right (n:=2) (by decide) hk
  have shape : m=(3*A-1)*p^2 + (2*A-1)*(p+1) := by
    have cp : A.Coprime (p^2) := (ho.coprime_two_left.pow_left k).pow_right _
    have two : sigma 1 A + 1 = 2*A := twoPow k
    have sq : sigma 1 (p^2) = p^2+p+1 := by
      rw [sigma_one_apply_prime_pow hp]
      simp [Finset.sum_range_succ]
      ring
    have u : 3*A-1=A+sigma 1 A := by omega
    have v : 2*A-1=sigma 1 A := by omega
    dsimp only [m]
    rw [isMultiplicative_sigma.map_mul_of_coprime cp,sq,u,v]
    ring
  have hs : sigma 1 m = 3*A*p^2 := by rw [mul_assoc];exact sol
  have even : 2 ∣ sigma 1 m := by
    have d : 2 ∣ A := dvd_pow (dvd_refl _) (by omega : k≠0)
    rw [hs]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
  -- Derive the necessary gap here as well, so the result applies to every odd prime.
  have pg : 2*A < p := by
    by_contra bad
    have hodd := Nat.odd_iff.mp ho
    have le : p ≤ 2*A-1 := by omega
    have bound : p*p ≤ (2*A-1)*(p+1) := Nat.mul_le_mul le (Nat.le_succ p)
    have pos : 1 < m := by
      have hpow : 1 ≤ p^2 := pow_pos hp.pos _
      have hh : 2*1 ≤ A*p^2 := Nat.mul_le_mul ha hpow
      unfold m
      omega
    have hsum := includeTwo (show 0 < m by omega) (one_dvd m) pos
    rw [hs] at hsum
    have link : (3*A-1)*p^2 + p*p = 3*A*p^2 := by
      rw [← pow_two p, ← Nat.succ_mul, show (3*A-1).succ = 3*A by omega]
    rw [← link,shape] at hsum
    omega
  exact contradiction ha hp ho pg shape even hs

end SigmaOrbit

theorem OMA.solution : OMA.R_oeis_a246907_R1_H2_R1_H3_R1.H1 := by
  intro k p hk hp ho _ _ _ _
  exact SigmaOrbit.prime_square hk hp ho
