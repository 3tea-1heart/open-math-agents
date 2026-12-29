import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H1.R2 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H1
-- Credit: @SeokhunEom

/-!
On entering an odd square, separate fourth powers of primes congruent to
one modulo three from a transition with tightly restricted residues.

The point of the separation is a first-order identity modulo nine.
For a positive u without prime divisors congruent to one modulo three,
sigma(u²) is one modulo three. If also three does not divide u then
2 sigma(u²) is congruent to u²+1 modulo nine. Indeed the two deviations
from one of sigma(u²) and u² are respectively 3t and 6t, and t adds
on coprime products. On a nonsquare p u² with p one modulo three this
makes sigma minus one fix the residue modulo nine.

Consequently, in the remaining case the adjacent odd terms are both
one modulo 72 and the following term is a multiple of 36. The square
cannot be a prime power, and the square part of its predecessor has
a root at least 47. The proof also retains the local sieving conditions
from the two earlier notes on this problem.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R2

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma Nat
open OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1 (even_step_not_square odd_sigma_of_two_power successor_square_prime)

/-- Eventually the odd, odd, even transition has no fourth power of a
prime congruent to one modulo three in the two odd terms. The previous
term is tested only when the first odd term is a multiple of nine. -/
def H1 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 1 < x i) →
    (∀ i, x (i+1) + 1 = σ 1 (x i)) →
    (∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2) →
    ∃ N : ℕ, ∀ i ≥ N, Odd (x (i+1)) → Odd (x (i+2)) → Even (x (i+3)) →
      ∀ q : ℕ, q.Prime → q%3=1 →
        ¬q^4 ∣ x (i+1) ∧ ¬q^4 ∣ x (i+2) ∧ (9 ∣ x (i+1) → ¬q^4 ∣ x i)

/-- The residual pattern involves only congruences and prime divisors.
In particular both non-distinguished parts use primes inert modulo three. -/
def H2 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 1 < x i) →
    (∀ i, x (i+1) + 1 = σ 1 (x i)) →
    (∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2) →
    ∃ N : ℕ, ∀ i ≥ N, ¬ (
        x i % 72 = 1 ∧ x (i+1) % 72 = 1 ∧ 36 ∣ x (i+2) ∧
        (∀ q : ℕ, q.Prime → q ∣ x (i+1) → q%3=2) ∧
        (∀ q n : ℕ, q.Prime → x (i+1) ≠ q^n) ∧
        ∃ p u : ℕ, p.Prime ∧ p%24=1 ∧ p.Coprime u ∧ x i=p*u^2 ∧ 47 ≤ u ∧
          (∀ q : ℕ, q.Prime → q ∣ u → q%3=2) ∧
          (∀ q : ℕ, q.Prime → q ∣ u → ¬q^2 ∣ u →
            47 ≤ q ∧ q%12=11 ∧ ∀ a : ℕ, a%4=3 → ¬a ∣ q^2+q+1) ∧
          (∀ a : ℕ, a%4=3 → ¬a ∣ p+1))

lemma local_nine {p : ℕ} (hp : p.Prime) (h : p % 3 = 2) (n : ℕ) :
    ∃ t : ZMod 9, (σ 1 ((p^n)^2) : ZMod 9) = 1 + 3*t ∧
      (((p^n)^2 : ℕ) : ZMod 9) = 1 + 6*t := by
  obtain ⟨k,hk⟩ : 3 ∣ p+1 := by omega
  have he : (p : ZMod 9) = 3*k-1 := by
    have e := congrArg (Nat.cast : ℕ → ZMod 9) hk
    push_cast at e
    linear_combination e
  have nine : (9 : ZMod 9) = 0 := by decide
  rw [← pow_mul,sigma_one_apply_prime_pow hp,Nat.cast_sum]
  induction n with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨t,hs,ht⟩ := ih
    refine ⟨t-k,?_,?_⟩
    · rw [Nat.succ_mul, sum_range_succ, sum_range_succ, hs,
        pow_add p (n*2) 2, pow_succ p (n*2), Nat.cast_mul, Nat.cast_mul, ht, Nat.cast_pow, he]
      linear_combination ((k:ZMod 9)^2+6*t*k^2-2*t*k)*nine
    · rw [Nat.succ_mul, pow_add, Nat.cast_mul, ht, Nat.cast_pow, he]
      linear_combination ((k:ZMod 9)^2+6*t*k^2-4*t*k)*nine

lemma local_three (n : ℕ) :
    ∃ t : ZMod 9, (σ 1 (((3:ℕ)^n)^2) : ZMod 9) = 1 + 3*t := by
  rw [←pow_mul,sigma_one_apply_prime_pow Nat.prime_three,sum_range_succ']
  simp_rw [pow_succ']
  rw [←mul_sum,add_comm]
  refine ⟨↑(∑ j ∈ range (n*2), (3:ℕ)^j),?_⟩
  push_cast
  rfl

theorem square_part_nine {u : ℕ} (hu : u ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ u → q % 3 ≠ 1) :
    ∃ t : ZMod 9, (σ 1 (u^2) : ZMod 9) = 1 + 3*t ∧
      (¬3 ∣ u → ((u^2 : ℕ) : ZMod 9) = 1 + 6*t) := by
  induction u using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0,by simp,by simp⟩
  | prime_pow p n hp hn =>
    have r := h p hp (dvd_pow_self p hn.ne')
    by_cases d : 3 ∣ p
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d
      subst p
      obtain ⟨t,ht⟩ := local_three n
      exact ⟨t,ht,fun nd => (nd (dvd_pow_self 3 hn.ne')).elim⟩
    obtain ⟨t,ht,hs⟩ := local_nine hp (by omega) n
    exact ⟨t,ht,fun _ => hs⟩
  | coprime a b ha hb cop ia ib =>
    obtain ⟨t,ht,kt⟩ := ia (by omega) fun q hq d => h q hq (dvd_mul_of_dvd_left d _)
    obtain ⟨s,hs,ks⟩ := ib (by omega) fun q hq d => h q hq (dvd_mul_of_dvd_right d _)
    have nine : (9 : ZMod 9) = 0 := by decide
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime ((cop.pow_left _).pow_right _),
      Nat.cast_mul,ht,hs]
    refine ⟨t+s,?_,?_⟩
    · linear_combination t*s*nine
    · intro nd
      rw [Nat.cast_mul, kt (fun d => nd (dvd_mul_of_dvd_left d b)),
        ks (fun d => nd (dvd_mul_of_dvd_right d a))]
      linear_combination 4*t*s*nine

lemma one_mod_three {m : ℕ} {t : ZMod 9} (h : (m : ZMod 9) = 1+3*t) :
    m % 3 = 1 := by
  have e : m % 9 = (1+3*t.val) % 9 :=
    (ZMod.natCast_eq_natCast_iff m (1+3*t.val) 9).mp (by simp [h])
  omega

lemma support {a u : ℕ} (co : a.Coprime u) (h : ¬ 3 ∣ σ 1 (a*u^2))
    (free : ∀ q : ℕ, q.Prime → q%3 = 1 → ¬q^4 ∣ a*u^2) :
    ∀ q : ℕ, q.Prime → q ∣ u → q%3 ≠ 1 := by
  rintro q hp dv r
  obtain ⟨v,rfl⟩ := dv
  have nt : ¬ q ∣ v := by
    rintro ⟨w,rfl⟩
    exact free q hp r ⟨a*w^2,by ring⟩
  have ca := (Nat.coprime_mul_iff_right.mp co).1.symm
  have cop : (q^2).Coprime (a*v^2) :=
    (Nat.coprime_mul_iff_right.mpr ⟨ca,(hp.coprime_iff_not_dvd.mpr nt).pow_right 2⟩).pow_left 2
  apply h
  rw [show a*(q*v)^2 = q^2*(a*v^2) by ring,
    isMultiplicative_sigma.map_mul_of_coprime cop, sigma_one_apply_prime_pow hp]
  apply dvd_mul_of_dvd_left
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have c : (q : ZMod 3) = 1 := by rw [← ZMod.natCast_mod q 3,r]; rfl
  simp only [sum_range_succ,sum_range_zero,Nat.cast_add,Nat.cast_pow,c]
  decide

lemma clean_row {m : ℕ} (ns : ¬ IsSquare m)
    (row : IsSquare m ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ m = p^e * u^2)
    (h : ¬ 3 ∣ σ 1 m)
    (free : ∀ q : ℕ, q.Prime → q%3 = 1 → ¬q^4 ∣ m) :
    ∃ p u : ℕ, p.Prime ∧ p%12=1 ∧ p.Coprime u ∧ m=p*u^2 ∧
      ∀ q : ℕ, q.Prime → q ∣ u → q%3 ≠ 1 := by
  obtain ⟨p,e,u,hp,r,he,c,rfl⟩ := row.resolve_left ns
  have sm : e < 4 := by
    by_contra! le
    exact free p hp (by omega) (dvd_mul_of_dvd_left (pow_dvd_pow p le) _)
  have eq : e = 1 := by omega
  rw [eq,pow_one] at h free ⊢
  exact ⟨p,u,hp,r,c,rfl,support c h free⟩

-- Same parity argument as the private even_step_square in the parent.
theorem even_after_square {t : ℕ} (ht : 0 < t) : Even (σ 1 (t^2) - 1) := by
  have hn := (pow_pos ht 2).ne'
  have hs : ((σ 1 (t^2) : ℕ) : ZMod 2) = 1 := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, Nat.cast_prod]
    apply Finset.prod_eq_one
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases h2 : p = 2
    · subst p
      simp only [mul_one, ← sigma_one_apply_prime_pow Nat.prime_two]
      rw [← ZMod.natCast_mod _ 2]
      have h := odd_sigma_of_two_power ((t^2).factorization 2)
      have he : 2 ∣ 2 ^ ((t^2).factorization 2+1) := dvd_pow_self 2 (by omega)
      rw [show σ 1 (2^((t^2).factorization 2)) % 2 = 1 by omega]
      rfl
    · have hodd := hpr.eq_two_or_odd.resolve_left h2
      have hc : (p : ZMod 2) = 1 := by rw [← ZMod.natCast_mod p 2, hodd]; rfl
      simp [hc, Nat.factorization_pow, show (2 : ZMod 2) = 0 by decide]
  have hmod : σ 1 (t^2) % 2 = 1 := (ZMod.natCast_eq_natCast_iff (σ 1 (t^2)) 1 2).mp hs
  exact ⟨(σ 1 (t^2)) / 2, by omega⟩

theorem row_residues {m : ℕ}
    (row : IsSquare m ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ m = p^e * u^2) :
    (9 ∣ m ∨ m%3=1) ∧ (4 ∣ m ∨ m%4=1) := by
  obtain ⟨a,u,r,rfl⟩ : ∃ a u : ℕ, a%12=1 ∧ m=a*u^2 := by
    rcases row with ⟨v,rfl⟩|⟨p,e,u,_,hp,_,_,rfl⟩
    · exact ⟨1,v,rfl,by simp [pow_two]⟩
    · exact ⟨p^e,u,by rw [Nat.pow_mod,hp,one_pow]; rfl,rfl⟩
  constructor
  · by_cases d : 3 ∣ u
    · exact Or.inl (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd d 2) _)
    · right
      rw [Nat.mul_mod,Nat.pow_mod,show a%3 = 1 by omega]
      rcases (show u%3=1 ∨ u%3=2 by omega) with e|e <;> rw [e]
  · by_cases d : 2 ∣ u
    · exact Or.inl (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd d 2) _)
    · right
      rw [Nat.mul_mod,Nat.pow_mod,show a%4 = 1 by omega]
      rcases (show u%4=1 ∨ u%4=3 by omega) with e|e <;> rw [e]

lemma prime_times_square {p u : ℕ} (hp : p.Prime) (r : p%12 = 1)
    (co : p.Coprime u) (hu : u ≠ 0) (h : ∀ q : ℕ, q.Prime → q ∣ u → q%3 ≠ 1) :
    σ 1 (p*u^2) % 3 = 2 ∧ (¬3 ∣ u → σ 1 (p*u^2) % 9 = (p*u^2+1) % 9) := by
  obtain ⟨t,ht,kt⟩ := square_part_nine hu h
  have ep : σ 1 p = p+1 := by
    have a : σ 1 (p^1) = ∑ j ∈ range (1+1), p^j := sigma_one_apply_prime_pow hp
    simpa [sum_range_succ,add_comm] using a
  rw [isMultiplicative_sigma.map_mul_of_coprime (co.pow_right 2),ep]
  constructor
  · rw [Nat.mul_mod,one_mod_three ht,show (p+1)%3=2 by omega]
  · intro nd
    have he : (p:ZMod 9) = 3*↑(p/3)+1 := by
      have e := congrArg (Nat.cast : ℕ → ZMod 9) (show p = 3*(p/3)+1 by omega)
      push_cast at e
      exact e
    have nine : (9 : ZMod 9) = 0 := by decide
    apply (ZMod.natCast_eq_natCast_iff _ _ 9).mp
    rw [Nat.cast_mul, Nat.cast_add,Nat.cast_add,Nat.cast_mul, Nat.cast_one, ht,kt nd,he]
    linear_combination -t*↑(p/3)*nine

theorem clean_square {y z : ℕ} (positive : 1 < y) (odd : Odd y) (sq : IsSquare y)
    (r : y%3=1) (edge : z+1 = σ 1 y) (res : (9 ∣ z ∨ z%3=1) ∧ (4 ∣ z ∨ z%4=1))
    (free : ∀ q : ℕ, q.Prime → q%3=1 → ¬q^4 ∣ y) :
    y%72=1 ∧ 36 ∣ z ∧ ∀ q : ℕ, q.Prime → q ∣ y → q%3=2 := by
  obtain ⟨v,hv⟩ := sq
  rw [← pow_two] at hv
  subst y
  have vp : 0 < v := Nat.pos_of_ne_zero fun e => by simp [e] at positive
  have nc : ¬3 ∣ v := fun d => by
    have := d.trans (dvd_pow_self v (by decide : 2 ≠ 0))
    omega
  have h : ∀ q : ℕ, q.Prime → q ∣ v → q%3 ≠ 1 := by
    apply support (a:=1) (by simp)
    · rw [one_mul,←edge]
      omega
    · simpa using free
  obtain ⟨t,ht,kt⟩ := square_part_nine vp.ne' h
  have zs := one_mod_three ht
  have ev := (even_after_square vp).two_dvd
  have dz : 36 ∣ z := by omega
  have mid : (v^2+1) % 9 = (2*σ 1 (v^2)) % 9 := by
    apply (ZMod.natCast_eq_natCast_iff _ _ 9).mp
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,ht, kt nc]
    ring
  have eight : v^2 % 8 = 1 := by
    have o : Odd v := (Nat.odd_mul.mp (by simpa [pow_two] using odd : Odd (v*v))).1
    rw [Nat.odd_iff] at o
    rw [Nat.pow_mod]
    rcases (show v%8=1 ∨ v%8=3 ∨ v%8=5 ∨ v%8=7 by omega) with e|e|e|e <;> rw [e]
  refine ⟨by omega,dz,?_⟩
  intro q hq d
  have dv := hq.dvd_of_dvd_pow d
  have ne := h q hq dv
  have nd : ¬3 ∣ q := fun e => nc (e.trans dv)
  omega

-- uses note #2452222
lemma split_dvd {z d : ℕ} (odd : Odd d) (dv : d ∣ z^2+1) : d % 4 = 1 := by
  by_contra bad
  have r : d%4=3 := by rw [Nat.odd_iff] at odd; omega
  have h := ZMod.nonsquare_of_jacobiSym_eq_neg_one (a := -1) (b := d)
    (by rw [jacobiSym.at_neg_one odd, ZMod.χ₄_nat_three_mod_four r])
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hz
  apply h
  exact ⟨(z:ZMod d),by push_cast; linear_combination -hz⟩

lemma geom_block (p : ℕ) {m k : ℕ} (d : m ∣ k) :
    (∑ j ∈ range m, p^j) ∣ ∑ j ∈ range k, p^j := by
  obtain ⟨l,rfl⟩ := d
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ,sum_range_add]
    apply dvd_add ih
    simp_rw [pow_add]
    rw [←mul_sum]
    exact dvd_mul_left _ _

lemma geom_entry {n z p m : ℕ} (nz : n ≠ 0) (sq : σ 1 n = z^2+1)
    (pp : p.Prime) (d : m ∣ n.factorization p + 1) :
    (∑ j ∈ range m, p^j) ∣ z^2+1 := by
  have hc := (Nat.coprime_ordCompl pp nz).pow_left (n.factorization p)
  have e := (congrArg (fun x => σ 1 x) (Nat.ordProj_mul_ordCompl_eq_self n p).symm).trans
    (isMultiplicative_sigma.map_mul_of_coprime hc)
  rw [←sq,e,sigma_one_apply_prime_pow pp]
  exact (geom_block p d).trans (dvd_mul_right _ _)

lemma split_length {n z p m : ℕ} (nz : n ≠ 0) (sq : σ 1 n = z^2+1)
    (pp : p.Prime) (r : p%4=1) (o : Odd m) (d : m ∣ n.factorization p + 1) :
    m%4 = 1 := by
  have h : (p:ZMod 4)=1 := by rw [←ZMod.natCast_mod p 4,r]; rfl
  have e : (∑ j ∈ range m, p^j)%4=m%4 :=
    (ZMod.natCast_eq_natCast_iff _ _ 4).mp (by simp [h])
  have odd : Odd (∑ j ∈ range m, p^j) := by
    rw [Nat.odd_iff] at o ⊢
    omega
  rw [←e]
  exact split_dvd odd (geom_entry nz sq pp d)

-- uses note #2452224
lemma split_three {n z p : ℕ} (nz : n ≠ 0) (sq : σ 1 n = z^2+1)
    (pr : p.Prime) (ex : n.factorization p=2) :
    p^2+p+1 ∣ z^2+1 := by
  have d : 3 ∣ n.factorization p+1 := by simp [ex]
  simpa [sum_range_succ,add_assoc,add_comm,add_left_comm] using geom_entry nz sq pr d

lemma split_pair {n z p : ℕ} (nz : n ≠ 0) (sq : σ 1 n = z^2+1)
    (pr : p.Prime) (ex : n.factorization p=2) :
    (p=3 ∨ 47 ≤ p ∧ p%12=11) ∧ ∀ q : ℕ, q%4=3 → ¬q ∣ p^2+p+1 := by
  have d := split_three nz sq pr ex
  have avoid (q : ℕ) (h : q%4=3) : ¬q ∣ p^2+p+1 := by
    intro c
    have := split_dvd (show Odd q by rw [Nat.odd_iff]; omega) (c.trans d)
    omega
  refine ⟨?_,avoid⟩
  have g := avoid 7 (by decide)
  have t := avoid 3 (by decide)
  rcases pr.eq_two_or_odd with h|h
  · subst p
    exact (g (by decide)).elim
  have r : p%4≠1 := by
    intro r
    have k := split_length nz sq pr r (by decide : Odd 3) (by simp [ex])
    omega
  have hodd : Odd p := Nat.odd_iff.mpr h
  have m : p%3≠1 := by
    intro hm
    apply t
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^2) p,Nat.pow_mod,hm]
  by_cases h3 : p=3
  · exact Or.inl h3
  have k : p%3≠0 := fun k => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp
    (Nat.dvd_of_mod_eq_zero k)).symm
  have w : p%12=11 := by omega
  refine Or.inr ⟨?_,w⟩
  by_contra! lt
  have : p=11 ∨ p=23 ∨ p=35 := by omega
  rcases this with rfl|rfl|rfl
  · exact g (by decide)
  · exact g (by decide)
  · exact (by decide : ¬ Nat.Prime 35) pr

lemma only_large {p u v : ℕ} (hp : p.Prime) (co : p.Coprime u)
    (h : σ 1 (p*u^2) = v^2+1) (hu : 1 < u) (odd : Odd u) (nd : ¬3 ∣ u) :
    47 ≤ u ∧ ∀ q : ℕ, q.Prime → q ∣ u → ¬q^2 ∣ u →
      47 ≤ q ∧ q%12=11 ∧ ∀ a : ℕ, a%4=3 → ¬a ∣ q^2+q+1 := by
  have up : u ≠ 0 := by omega
  have f (q : ℕ) (hq : q.Prime) (d : q ∣ u) (s : ¬q^2 ∣ u) :
      47 ≤ q ∧ q%12=11 ∧ ∀ a : ℕ, a%4=3 → ¬a ∣ q^2+q+1 := by
    have ne : p ≠ q := fun e => hp.coprime_iff_not_dvd.mp co (e.symm ▸ d)
    have ex : u.factorization q = 1 := by
      have a := hq.factorization_pos_of_dvd up d
      have b := mt (hq.pow_dvd_iff_le_factorization up).mpr s
      omega
    have eq : (p*u^2).factorization q = 2 := by
      simp [Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 up),hp.factorization,
        ne,Nat.factorization_pow,ex]
    obtain ⟨k,t⟩ := split_pair (mul_ne_zero hp.ne_zero (pow_ne_zero 2 up)) h hq eq
    exact ⟨(k.resolve_left fun e => nd (e ▸ d)).1,(k.resolve_left fun e => nd (e ▸ d)).2,t⟩
  refine ⟨?_,f⟩
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd hu.ne'
  by_cases b : q^2 ∣ u
  · by_contra! lt
    have small := Nat.le_of_dvd (Nat.zero_lt_of_lt hu) b
    have l : q ≤ 6 := by nlinarith
    have y : q ≠ 2 := by
      intro e
      rw [e] at d
      rw [Nat.odd_iff] at odd
      omega
    have w : q ≠ 3 := fun e => nd (e ▸ d)
    have z := hq.two_le
    have r := hq.eq_two_or_odd
    have : q=5 := by omega
    subst q
    have eq : u=25 := by omega
    subst u
    have bad : 11 ∣ v^2+1 := by
      rw [←h,isMultiplicative_sigma.map_mul_of_coprime (co.pow_right 2)]
      apply dvd_mul_of_dvd_right
      rw [show (25:ℕ)^2 = 5^4 by decide, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      decide
    have := split_dvd (by decide : Odd 11) bad
    omega
  exact (f q hq d b).1.trans (Nat.le_of_dvd (by omega) d)

lemma not_one_prime {y z : ℕ} (gt : 1 < y) (edge : z+1 = σ 1 y)
    (supp : ∀ q : ℕ, q.Prime → q ∣ y → q%3=2)
    (row : IsSquare z ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ z = p^e * u^2) :
    ∀ q n : ℕ, q.Prime → y ≠ q^n := by
  rintro q (_|n) hq rfl
  · simp at gt
  have r := supp q hq (dvd_pow_self q (Nat.succ_ne_zero n))
  have t (m : ℕ) : σ 1 (q^(m+1)) = q * σ 1 (q^m) + 1 := by
    rw [sigma_one_apply_prime_pow hq,sigma_one_apply_prime_pow hq,sum_range_succ']
    simp_rw [pow_succ']
    rw [←mul_sum,pow_zero]
  rw [t, Nat.add_right_cancel_iff] at edge
  have d : q ∣ z := ⟨_,edge⟩
  have dbl : q^2 ∣ z := by
    rcases row with ⟨w,hw⟩|⟨p,e,u,hp,h,_,_,he⟩
    · rw [hw,←pow_two] at d ⊢
      exact pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow d) _
    · have ne : ¬q ∣ p^e := by
        intro k
        have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow k)
        omega
      rw [he] at d ⊢
      have du := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d).resolve_left ne)
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd du _) _
  rw [edge,pow_two,mul_dvd_mul_iff_left hq.ne_zero] at dbl
  apply hq.not_dvd_one
  cases n with
  | zero => simpa using dbl
  | succ n =>
    rw [t] at dbl
    exact (Nat.dvd_add_right (dvd_mul_right q _)).mp dbl

lemma before_square {m y p u : ℕ} (lt : m < y) (edge : y+1 = σ 1 m)
    (odd : Odd m) (r : m%3=1) (sq : IsSquare y) (ry : y%72=1)
    (hp : p.Prime) (rp : p%12=1) (co : p.Coprime u) (eq : m=p*u^2)
    (h : ∀ q : ℕ, q.Prime → q ∣ u → q%3 ≠ 1) :
    m%72=1 ∧ p%24=1 ∧ 47 ≤ u ∧
    (∀ q : ℕ, q.Prime → q ∣ u → q%3=2) ∧
    (∀ q : ℕ, q.Prime → q ∣ u → ¬q^2 ∣ u →
      47 ≤ q ∧ q%12=11 ∧ ∀ a : ℕ, a%4=3 → ¬a ∣ q^2+q+1) ∧
    (∀ a : ℕ, a%4=3 → ¬a ∣ p+1) := by
  subst m
  have ou := (Nat.odd_mul.mp (by
    simpa [pow_two] using (Nat.odd_mul.mp odd).2 : Odd (u*u))).1
  have nd : ¬3 ∣ u := by
    intro d
    have : 3 ∣ p*u^2 := dvd_mul_of_dvd_right (d.trans (dvd_pow_self u (by decide : 2 ≠ 0))) _
    omega
  have ep : σ 1 p = p+1 := by
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) hp
  have hu : 1 < u := by
    have := ou.pos
    by_contra! bad
    rw [show u=1 by omega,one_pow,mul_one] at lt edge
    omega
  have pm : p%24=1 := by
    apply successor_square_prime (mul_ne_zero hp.ne_zero (pow_ne_zero 2 ou.pos.ne')) hp rp
    · rw [Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 ou.pos.ne'),hp.factorization,
        Nat.factorization_pow,Finsupp.add_apply,Finsupp.single_apply,Finsupp.smul_apply,smul_eq_mul,
        if_pos rfl]
      exact ⟨u.factorization p,by omega⟩
    · rwa [←edge,Nat.add_sub_cancel]
  have nu := (prime_times_square hp rp co ou.pos.ne' h).2 nd
  have eight : (p*u^2)%8=1 := by
    rw [Nat.odd_iff] at ou
    rw [Nat.mul_mod,show p%8=1 by omega,Nat.pow_mod]
    rcases (show u%8=1 ∨ u%8=3 ∨ u%8=5 ∨ u%8=7 by omega) with e|e|e|e <;> rw [e]
  obtain ⟨v,hv⟩ := sq
  rw [←pow_two] at hv
  have ent : σ 1 (p*u^2) = v^2+1 := by rw [←edge,hv]
  obtain ⟨size,f⟩ := only_large hp co ent hu ou nd
  refine ⟨by omega,pm,size,?_,f,?_⟩
  · intro q hq d
    have a := h q hq d
    have ne : ¬3 ∣ q := fun b => nd (b.trans d)
    omega
  · intro a ha d
    have dv : a ∣ v^2+1 := by
      rw [←ent,isMultiplicative_sigma.map_mul_of_coprime (co.pow_right 2),ep]
      exact dvd_mul_of_dvd_left d _
    have := split_dvd (Nat.odd_iff.mpr (by omega)) dv
    omega

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1.H1 := by
  intro fourth residual x inc gt edge form
  obtain ⟨N,hN⟩ := fourth x inc gt edge form
  obtain ⟨M,hM⟩ := residual x inc gt edge form
  have nt (i : ℕ) : ¬3 ∣ σ 1 (x i) := by
    have := (row_residues (form (i+1))).1
    rw [←edge]
    omega
  have parity (i : ℕ) (sq : IsSquare (x i)) : Even (x (i+1)) := by
    obtain ⟨v,e⟩ := sq
    have p : 0 < v := Nat.pos_of_ne_zero fun d => by
      have := gt i
      simp [e,d] at this
    rw [show x (i+1)=σ 1 (x i)-1 by have := edge i; omega,e,←pow_two]
    exact even_after_square p
  have ns (i : ℕ) (o : Odd (x (i+1))) : ¬IsSquare (x i) :=
    fun s => (Nat.not_odd_iff_even.mpr (parity i s)) o
  refine ⟨max N M + 1,?_⟩
  rintro (_|i) hi _ _ _ _ odd sq
  · omega
  have ox : Odd (x (i+1)) := by
    by_contra bad
    have ev := Nat.not_odd_iff_even.mp bad
    apply even_step_not_square (Nat.zero_lt_of_lt (gt (i+1))) ev.two_dvd
    rw [←edge,Nat.add_sub_cancel]
    exact sq
  have clean := hN i (by omega) ox odd (parity (i+2) sq)
  have rx : x (i+1) % 3 = 1 := by
    rcases (row_residues (form (i+1))).1 with d|r
    · obtain ⟨a,b,pa,ra,co,eq,h⟩ := clean_row (ns i ox) (form i) (nt i)
        (fun q pr e => (clean q pr e).2.2 d)
      have bn : b ≠ 0 := fun z => by
        have := gt i
        simp [eq,z] at this
      have r := (prime_times_square pa ra co bn h).1
      rw [←eq,←edge] at r
      omega
    exact r
  obtain ⟨p,u,hp,rp,c,e,s⟩ := clean_row (ns (i+1) odd) (form (i+1)) (nt (i+1))
    (fun q pr r => (clean q pr r).1)
  have up : u ≠ 0 := fun z => by
    have := gt (i+1)
    simp [e,z] at this
  have ry := (prime_times_square hp rp c up s).1
  rw [←e,←edge] at ry
  change (x (i+2)+1)%3=2 at ry
  obtain ⟨y,d,k⟩ := clean_square (gt (i+2)) odd sq (by omega) (edge (i+2))
    (row_residues (form (i+3))) (fun q pr r => (clean q pr r).2.1)
  obtain ⟨w,t,g,l⟩ := before_square (inc (Nat.lt_succ_self (i+1))) (edge (i+1))
    ox rx sq y hp rp c e s
  exact hM (i+1) (by omega) ⟨w,y,d,k,not_one_prime (gt (i+2)) (edge (i+2)) k
    (form (i+3)),p,u,hp,t,c,e,g,l⟩

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R2
