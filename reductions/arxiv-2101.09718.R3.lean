import OMAStatements.S_arxiv_2101_09718

/-!
# A last-prime-power sieve for Tóth's Conjecture 2

Credit: @MattGaiser. Based on ideas of d7 (#3188431), @tyagishubham177
(#2447049) and @perturbedmuffin (#623861). The two **averaged** estimates
below are open. The sieve including its exceptional branch, the exact
counting identity, and passage from averages to the pointwise limit are proved here.
-/

namespace OMA.R_arxiv_2101_09718_R3
open OMA.S_arxiv_2101_09718 Filter Topology Finset ArithmeticFunction

theorem deficit_iff {n : ℕ} (hn : Odd n) :
    InS n ↔ ∃ d : ℕ, 0 < d ∧ d ∣ 2*n ∧ 2*n = sigma 1 n + d := by
  have hs := sigma_pos 1 n hn.pos.ne'
  have hs' : (0:ℚ) < sigma 1 n := by exact_mod_cast hs
  constructor
  · rintro ⟨_,x,hx,he⟩
    have hx' : (0:ℚ) < x := by exact_mod_cast hx
    have hh : 2*n*x = sigma 1 n * x + sigma 1 n := by
      have hh' : 2*(n:ℚ)*x = (sigma 1 n:ℚ)*x + sigma 1 n := by
        field_simp at he
        linarith
      exact_mod_cast hh'
    have hlt : sigma 1 n < 2*n := by
      by_contra! hu
      have := Nat.mul_le_mul_right x hu
      omega
    have hd : (2*n - sigma 1 n)*x = sigma 1 n := by
      rw [Nat.sub_mul,hh,Nat.add_sub_cancel_left]
    refine ⟨2*n-sigma 1 n, by omega, ⟨x+1,?_⟩,by omega⟩
    rw [mul_add,hd,mul_one]
    omega
  · rintro ⟨d,hd,hm,he⟩
    have dv : d ∣ sigma 1 n := (Nat.dvd_add_iff_left (dvd_refl d)).mpr (he ▸ hm)
    obtain ⟨x,hx⟩ := dv
    have xp : 0 < x := Nat.pos_of_ne_zero fun h => by simp [h] at hx; omega
    refine ⟨hn,x,xp,?_⟩
    have xp' : (0:ℚ) < x := by exact_mod_cast xp
    have he' : 2*(n:ℚ) = (sigma 1 n:ℚ) + d := by exact_mod_cast he
    have hx' : (sigma 1 n:ℚ) = (d:ℚ)*x := by exact_mod_cast hx
    field_simp
    rw [he']
    linarith only [hx']

theorem large_coprime {m p : ℕ} (hp : p.Prime)
    (hl : ∀ q : ℕ, q.Prime → q ∣ m → q < p) : ¬p ∣ m :=
  fun h => (lt_irrefl p) (hl p hp h)

theorem peel {n : ℕ} (ho : Odd n) (hn : n ≠ 1) :
    ∃ m p a : ℕ, n = m*p^(a+1) ∧ Odd m ∧ p.Prime ∧ Odd p ∧
      ∀ q : ℕ, q.Prime → q ∣ m → q < p := by
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hn
  have hne : n.primeFactors.Nonempty := ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hd,ho.pos.ne'⟩⟩
  let p := n.primeFactors.max' hne
  obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp (max'_mem _ hne)
  obtain ⟨a,m,hm,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho.pos.ne' p hp.ne_one
  cases a with
  | zero => simp at h; exact (hm (h ▸ hpn)).elim
  | succ a =>
    refine ⟨m,p,a,h.trans (mul_comm _ _),Odd.of_dvd_nat ho (h.symm ▸ dvd_mul_left _ _),
      hp,Odd.of_dvd_nat ho hpn,?_⟩
    intro q hq hqm
    have hqn : q ∣ n := by rw [h]; exact dvd_mul_of_dvd_right hqm _
    exact lt_of_le_of_ne (le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq,hqn,ho.pos.ne'⟩))
      (fun e => hm (e ▸ hqm))

theorem geom_id (p a : ℕ) (hp : p.Prime) :
    (p-1) * (sigma 1 (p^(a+1))) + 1 = p * p^(a+1) := by
  rw [sigma_one_apply_prime_pow hp, mul_comm (p-1), ← pow_succ']
  have h := geom_sum_mul_add (p-1) (a+1+1)
  rwa [Nat.sub_add_cancel hp.one_lt.le] at h

/-- Clear the geometric sum without any subtraction from the deficit. -/
theorem affine_iff {m p a d : ℕ} (hp : p.Prime) (hm : ¬p ∣ m) :
    2*(m*p^(a+1)) = sigma 1 (m*p^(a+1)) + d ↔
    2*m*(p-1)*p^(a+1) + sigma 1 m = sigma 1 m*p*p^(a+1) + (p-1)*d := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hm)]
  have hv := geom_id p a hp
  constructor
  · intro h
    linear_combination (p-1)*h + sigma 1 m*hv
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p-1 by have := hp.one_lt; omega)
    linear_combination h - sigma 1 m*hv

/-- The list of possible deficits is bounded in terms of the core alone. -/
theorem divisor_bound {B s p y d : ℕ} (hd : d ∣ B*y)
    (h : B*(p-1)*y+s = s*p*y+(p-1)*d) : d ∣ B*s := by
  apply (Nat.dvd_add_iff_right (show d ∣ B*(B*(p-1)*y) by
    rw [mul_right_comm B (p-1) y]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _)).mpr
  rw [← mul_add,h,mul_add]
  apply dvd_add
  · rw [show B*(s*p*y) = B*y*(s*p) by ring]
    exact dvd_mul_of_dvd_left hd _
  · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem divides_sigma {B s p y d : ℕ} (hy : p ∣ y)
    (h : B*(p-1)*y+s = s*p*y+(p-1)*d) (hd : p ∣ d) : p ∣ s := by
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hy (B*(p-1)))).mpr
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hd _)

/-- A nonzero slope makes each candidate a single linear solve. -/
theorem unique_power {m p y z d : ℕ} (hp : p.Prime) (ho : Odd p) (hm : ¬p ∣ m)
    (hy : 2*m*(p-1)*y + sigma 1 m = sigma 1 m*p*y + (p-1)*d)
    (hz : 2*m*(p-1)*z + sigma 1 m = sigma 1 m*p*z + (p-1)*d) : y = z := by
  have hne : 2*m*(p-1) ≠ sigma 1 m*p := by
    intro h
    have hh : p ∣ 2*m*(p-1) := h.symm ▸ dvd_mul_left _ _
    have ha : p ∣ 2*m := (hp.dvd_mul.mp hh).resolve_right
      (fun e => (Nat.not_dvd_of_pos_of_lt (by have := hp.one_lt; omega)
        (by have := hp.one_lt; omega)) e)
    have ht := (hp.dvd_mul.mp ha).resolve_right hm
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht
    exact (by decide : ¬ Odd (2:ℕ)) (he ▸ ho)
  have aux (A B C D : ℕ) (hne : A ≠ B) (h1 : A*y+C=B*y+D) (h2 : A*z+C=B*z+D) :
      y = z := by
    have hh : ((A:ℤ)-B)*((y:ℤ)-z) = 0 := by
      zify at h1 h2
      linear_combination h1 - h2
    rcases mul_eq_zero.mp hh with e|e
    · exact (hne (by omega)).elim
    · omega
  exact aux _ _ _ _ hne hy hz

/-- When the deficit is a divisor of the old denominator, a higher power
forces the new prime into an open interval of length two. -/
theorem narrow {B s p a d : ℕ} (hp : p.Prime) (hd : 0 < d) (hb : d ≤ B)
    (h : B*p^(a+2) = s*sigma 1 (p^(a+2)) + d) :
    s < (B-s)*p ∧ (B-s)*p < s + 2*(B-s) := by
  let G := ∑ i ∈ range (a+2), p^i
  have hg : p^(a+1) ≤ G := single_le_sum (f:=fun i => p^i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega : a+1 < a+2))
  have gp : p ≤ G := le_trans (le_self_pow₀ hp.one_lt.le (Nat.succ_ne_zero a)) hg
  rw [sigma_one_apply_prime_pow hp,sum_range_succ] at h
  change B*p^(a+2) = s*(G+p^(a+2))+d at h
  have hs : s < B := by
    by_contra! hle
    have hh := Nat.mul_le_mul_right (p^(a+2)) hle
    rw [mul_add] at h
    omega
  let D := B-s
  have hh : D+s = B := Nat.sub_add_cancel hs.le
  have e : D*p^(a+2) = s*G+d := by
    linear_combination h + p^(a+2)*hh
  have lo : s < D*p := by
    by_contra! hu
    have hy := (Nat.mul_le_mul_right (p^(a+1)) hu).trans (Nat.mul_le_mul_left s hg)
    rw [mul_assoc,← pow_succ'] at hy
    change D*p^(a+2) ≤ s*G at hy
    omega
  refine ⟨lo,?_⟩
  have ht : G*(p-1)+1 = p^(a+2) := by
    have z := geom_sum_mul_add (p-1) (a+2)
    rwa [Nat.sub_add_cancel hp.one_lt.le] at z
  have hh' : D*p*G+D = B*G+d := by
    have hp' : p-1+1 = p := Nat.sub_add_cancel hp.one_lt.le
    linear_combination e + D*ht + G*hh - D*G*hp'
  change D*p < s+2*D
  by_contra! hu
  have hy : B*G+D*G ≤ D*p*G := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right G (by omega)
  have := Nat.mul_le_mul_left D gp
  omega

theorem only_odd {s D p q : ℕ} (hp : Odd p) (hq : Odd q)
    (h : s < D*p ∧ D*p < s+2*D) (k : s < D*q ∧ D*q < s+2*D) : p = q := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  rcases lt_trichotomy p q with e|e|e
  · have := Nat.mul_le_mul_left D (show p+2 ≤ q by omega)
    rw [mul_add,mul_comm D 2] at this
    omega
  · exact e
  · have := Nat.mul_le_mul_left D (show q+2 ≤ p by omega)
    rw [mul_add,mul_comm D 2] at this
    omega

theorem largest_eq {m p a t q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hm : ∀ r : ℕ, r.Prime → r ∣ m → r < p)
    (ht : ∀ r : ℕ, r.Prime → r ∣ t → r < q)
    (he : m*p^(a+1) = t*q^(b+1)) : p = q := by
  have aux {m p a t q b : ℕ} (hp : p.Prime) (hq : q.Prime)
      (ht : ∀ r : ℕ, r.Prime → r ∣ t → r < q)
      (he : m*p^(a+1) = t*q^(b+1)) : p ≤ q := by
    have hd : p ∣ t*q^(b+1) := he ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero _)) _
    rcases hp.dvd_mul.mp hd with h|h
    · exact (ht _ hp h).le
    · exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)).le
  exact le_antisymm (aux hp hq ht he) (aux hq hp hm he.symm)

theorem recover_core {m p a t q b : ℕ} (hmo : Odd m) (hto : Odd t)
    (hp : p.Prime) (hq : q.Prime)
    (hm : ∀ r : ℕ, r.Prime → r ∣ m → r < p)
    (ht : ∀ r : ℕ, r.Prime → r ∣ t → r < q)
    (he : m*p^(a+1) = t*q^(b+1)) : p = q ∧ a = b ∧ m = t := by
  obtain rfl := largest_eq hp hq hm ht he
  have hf := congrArg (fun n : ℕ => n.factorization p) he
  simp only [Nat.factorization_mul hmo.pos.ne' (pow_ne_zero _ hp.ne_zero),
    Nat.factorization_mul hto.pos.ne' (pow_ne_zero _ hp.ne_zero), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd
      (large_coprime hp hm),Nat.factorization_eq_zero_of_not_dvd (large_coprime hp ht),
    hp.factorization_self,smul_eq_mul,mul_one,zero_add] at hf
  have : a = b := by omega
  subst b
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) he⟩

theorem not_dvd_twice {p m : ℕ} (hp : p.Prime) (ho : Odd p)
    (hl : ∀ r : ℕ, r.Prime → r ∣ m → r < p) : ¬p ∣ 2*m := by
  intro h
  have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((hp.dvd_mul.mp h).resolve_right (large_coprime hp hl))
  exact (by decide : ¬ Odd (2:ℕ)) (he ▸ ho)

/-- Even on the exceptional branch the pair (core, deficit) suffices.
If there is cancellation at p, the deficit itself identifies p. -/
theorem exceptional_prime {m d p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q)
    (hl : ∀ r : ℕ, r.Prime → r ∣ m → r < p)
    (hk : ∀ r : ℕ, r.Prime → r ∣ m → r < q)
    (hd : d ∣ 2*m*p^(a+1)) (he : d ∣ 2*m*q^(b+1))
    (h : p ∣ d ∨ (sigma 1 m < (2*m-sigma 1 m)*p ∧
        (2*m-sigma 1 m)*p < sigma 1 m + 2*(2*m-sigma 1 m)))
    (k : q ∣ d ∨ (sigma 1 m < (2*m-sigma 1 m)*q ∧
        (2*m-sigma 1 m)*q < sigma 1 m + 2*(2*m-sigma 1 m))) : p = q := by
  rcases h with h|h
  · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow
      ((hp.dvd_mul.mp (h.trans he)).resolve_left (not_dvd_twice hp op hl)))
  rcases k with k|k
  · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow
      ((hq.dvd_mul.mp (k.trans hd)).resolve_left (not_dvd_twice hq oq hk)))).symm
  exact only_odd op oq h k

theorem ordinary_eq {m p d : ℕ} (hp : p.Prime) (hm : ¬p ∣ m) (hd : 0 < d) :
    2*(m*p) = sigma 1 (m*p) + d ↔ (2*m-sigma 1 m)*p = sigma 1 m+d := by
  have hh := sigma_one_apply_prime_pow (i:=1) hp
  rw [pow_one,show 1+1 = 2 by rfl,sum_range_succ,sum_range_one,pow_one,pow_zero] at hh
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hm).symm,hh,
    mul_add,mul_one,← mul_assoc,Nat.sub_mul]
  omega

theorem record_count (R : ℕ → ℕ → ℕ → Prop)
    (out : ∀ {m d n n'}, R m d n → R m d n' → n = n')
    (code : ∀ {m d m' d' n}, R m d n → R m' d' n → m = m' ∧ d = d')
    (k : ℕ) :
    {n : ℕ | n ≤ k ∧ ∃ m d, R m d n}.ncard =
    {r : ℕ × ℕ | ∃ n ≤ k, R r.1 r.2 n}.ncard := by
  let S := {n : ℕ | n ≤ k ∧ ∃ m d, R m d n}
  have hex : ∀ n, n ∈ S → ∃ r : ℕ × ℕ, R r.1 r.2 n := by
    rintro n ⟨_,m,d,h⟩
    exact ⟨(m,d),h⟩
  choose f hf using hex
  apply Set.ncard_congr f
  · intro n hn
    exact ⟨n,hn.1,hf n hn⟩
  · intro a b ha hb he
    have h := hf a ha
    rw [he] at h
    exact out h (hf b hb)
  · rintro ⟨m,d⟩ ⟨n,hn,h⟩
    have hs : n ∈ S := ⟨hn,m,d,h⟩
    exact ⟨n,hs,Prod.ext (code (hf n hs) h).1 (code (hf n hs) h).2⟩

section Sieve

variable (A E : ℕ → ℕ → ℕ → Prop)
  (ha : ∀ m d n, A m d n ↔
    Odd m ∧ 0 < d ∧ d ∣ 2*m ∧ ∃ p : ℕ,
      p.Prime ∧ Odd p ∧ (∀ q : ℕ, q.Prime → q ∣ m → q < p) ∧
      ¬p ∣ sigma 1 m ∧ (2*m-sigma 1 m)*p = sigma 1 m+d ∧ n = m*p)
  (he : ∀ m d n, E m d n ↔
    Odd m ∧ 0 < d ∧ d ∣ 2*m*sigma 1 m ∧ ∃ p a : ℕ,
      p.Prime ∧ Odd p ∧ (∀ q : ℕ, q.Prime → q ∣ m → q < p) ∧
      ((p ∣ d ∧ p ∣ sigma 1 m) ∨
        (0 < a ∧ sigma 1 m < (2*m-sigma 1 m)*p ∧
         (2*m-sigma 1 m)*p < sigma 1 m + 2*(2*m-sigma 1 m))) ∧
      d ∣ 2*m*p^(a+1) ∧
      2*m*(p-1)*p^(a+1) + sigma 1 m = sigma 1 m*p*p^(a+1) + (p-1)*d ∧
      n = m*p^(a+1))

include ha in
theorem ordinary_out {m d n n' : ℕ} (h : A m d n) (k : A m d n') : n = n' := by
  obtain ⟨_,hd,_,p,_,_,_,_,hp,rfl⟩ := (ha _ _ _).mp h
  obtain ⟨_,_,_,q,_,_,_,_,hq,rfl⟩ := (ha _ _ _).mp k
  have hd' : 0 < 2*m-sigma 1 m := Nat.pos_of_ne_zero fun e => by rw [e,zero_mul] at hp; omega
  rw [Nat.eq_of_mul_eq_mul_left hd' (hp.trans hq.symm)]

include he in
theorem exceptional_out {m d n n' : ℕ} (h : E m d n) (k : E m d n') : n = n' := by
  obtain ⟨_,_,_,p,a,hp,op,hl,hc,hd,hy,rfl⟩ := (he _ _ _).mp h
  obtain ⟨_,_,_,q,b,hq,oq,hk,hw,hf,hz,rfl⟩ := (he _ _ _).mp k
  have eq := exceptional_prime hp hq op oq hl hk hd hf
    (hc.imp And.left And.right) (hw.imp And.left And.right)
  subst q
  rw [unique_power hp op (large_coprime hp hl) hy hz]

include ha he

theorem realized {m d n : ℕ} (h : A m d n ∨ E m d n) :
    InS n ∧ n ≠ 1 ∧ 2*n = sigma 1 n + d ∧
    ∃ p a : ℕ, Odd m ∧ p.Prime ∧ (∀ q : ℕ, q.Prime → q ∣ m → q < p) ∧
      n = m*p^(a+1) := by
  rcases h with h|h
  · obtain ⟨om,hd,hv,p,hp,op,hl,_,hh,rfl⟩ := (ha _ _ _).mp h
    have hv' : d ∣ 2*(m*p) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hv _
    have heq := (ordinary_eq hp (large_coprime hp hl) hd).mpr hh
    refine ⟨(deficit_iff (om.mul op)).mpr ⟨d,hd,hv',heq⟩,?_,heq,p,0,om,hp,hl,by simp⟩
    exact fun e => hp.not_dvd_one (e ▸ dvd_mul_left p m)
  · obtain ⟨om,hd,_,p,a,hp,op,hl,_,hv,hh,rfl⟩ := (he _ _ _).mp h
    have heq := (affine_iff hp (large_coprime hp hl)).mpr hh
    rw [mul_assoc] at hv
    refine ⟨(deficit_iff (om.mul op.pow)).mpr ⟨d,hd,hv,heq⟩,?_,heq,p,a,om,hp,hl,rfl⟩
    exact fun e => hp.not_dvd_one (e ▸ dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero a)) m)

theorem encode {n : ℕ} (h : InS n) (hn : n ≠ 1) :
    (∃ m d, A m d n) ∨ (∃ m d, E m d n) := by
  obtain ⟨m,p,a,rfl,om,hp,op,hl⟩ := peel h.1 hn
  obtain ⟨d,hd,hv,hh⟩ := (deficit_iff h.1).mp h
  have hnp := large_coprime hp hl
  have hy := (affine_iff hp hnp).mp hh
  rw [← mul_assoc] at hv
  have hz := divisor_bound hv hy
  by_cases hs : p ∣ sigma 1 m
  · have hd' : p ∣ d := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hnp)] at hh
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hs (sigma 1 (p^(a+1))))).mpr
      rw [← hh]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero a)) _) _
    exact Or.inr ⟨m,d,(he _ _ _).mpr ⟨om,hd,hz,p,a,hp,op,hl,Or.inl ⟨hd',hs⟩,hv,hy,rfl⟩⟩
  have hpd : ¬p ∣ d := fun e =>
    hs (divides_sigma (dvd_pow_self _ (Nat.succ_ne_zero a)) hy e)
  have hb := (hp.coprime_pow_of_not_dvd hpd).dvd_of_dvd_mul_right hv
  cases a with
  | zero =>
    simp only [zero_add,pow_one] at hh ⊢
    exact Or.inl ⟨m,d,(ha _ _ _).mpr
      ⟨om,hd,hb,p,hp,op,hl,hs,(ordinary_eq hp hnp hd).mp hh,rfl⟩⟩
  | succ a =>
    rw [← mul_assoc,isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hnp)] at hh
    have hi := narrow (a:=a) hp hd (Nat.le_of_dvd (Nat.mul_pos (by decide) om.pos) hb) hh
    exact Or.inr ⟨m,d,(he _ _ _).mpr ⟨om,hd,hz,p,a+1,hp,op,hl,
      Or.inr ⟨Nat.succ_pos _,hi⟩,hv,hy,rfl⟩⟩

theorem unique_record {m d t u n : ℕ} (h : A m d n ∨ E m d n) (k : A t u n ∨ E t u n) :
    m = t ∧ d = u := by
  obtain ⟨_,_,hd,p,a,om,hp,hl,hy⟩ := realized A E ha he h
  obtain ⟨_,_,hu,q,b,ot,hq,hk,hz⟩ := realized A E ha he k
  exact ⟨(recover_core om ot hp hq hl hk (hy.symm.trans hz)).2.2,by omega⟩

theorem branches_disjoint {m d t u n : ℕ} (h : A m d n) (k : E t u n) : False := by
  obtain ⟨om,_,_,p,hp,_,hl,hs,_,hy⟩ := (ha _ _ _).mp h
  obtain ⟨ot,_,_,q,b,hq,_,hk,hc,_,_,hz⟩ := (he _ _ _).mp k
  have hy' : n = m*p^(0+1) := by simpa using hy
  obtain ⟨rfl,rfl,rfl⟩ := recover_core om ot hp hq hl hk (hy'.symm.trans hz)
  exact hc.elim (fun h => hs h.2) (fun h => (lt_irrefl _) h.1)

theorem exact_sieve {k : ℕ} (hk : 1 ≤ k) :
    count k = {r : ℕ × ℕ | ∃ n ≤ k, A r.1 r.2 n}.ncard +
      {r : ℕ × ℕ | ∃ n ≤ k, E r.1 r.2 n}.ncard + 1 := by
  let U := {n : ℕ | n ≤ k ∧ ∃ m d, A m d n}
  let V := {n : ℕ | n ≤ k ∧ ∃ m d, E m d n}
  have hu : U.Finite := (Set.finite_Iic k).subset fun _ h => h.1
  have hv : V.Finite := (Set.finite_Iic k).subset fun _ h => h.1
  have hdis : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro n ⟨_,m,d,h⟩ ⟨_,t,u,k'⟩
    exact branches_disjoint A E ha he h k'
  have hunit : 1 ∉ U ∪ V := by
    rintro (⟨_,m,d,h⟩|⟨_,m,d,h⟩)
    · exact (realized A E ha he (Or.inl h)).2.1 rfl
    · exact (realized A E ha he (Or.inr h)).2.1 rfl
  have hset : {n : ℕ | n ≤ k ∧ InS n} = insert 1 (U ∪ V) := by
    ext n
    constructor
    · rintro ⟨hn,hs⟩
      by_cases h : n = 1
      · exact Or.inl h
      rcases encode A E ha he hs h with hu'|hv'
      · exact Or.inr (Or.inl ⟨hn,hu'⟩)
      · exact Or.inr (Or.inr ⟨hn,hv'⟩)
    · rintro (rfl|⟨hn,m,d,h⟩|⟨hn,m,d,h⟩)
      · exact ⟨hk,odd_one,1,by decide,by norm_num⟩
      · exact ⟨hn,(realized A E ha he (Or.inl h)).1⟩
      · exact ⟨hn,(realized A E ha he (Or.inr h)).1⟩
  change Nat.card ↥{n : ℕ | n ≤ k ∧ InS n} = _
  rw [Nat.card_coe_set_eq,hset,Set.ncard_insert_of_notMem hunit (hu.union hv),
    Set.ncard_union_eq hdis hu hv,
    ← record_count A (ordinary_out A ha) (fun h k =>
      unique_record A E ha he (Or.inl h) (Or.inl k)) k,
    ← record_count E (exceptional_out E he) (fun h k =>
      unique_record A E ha he (Or.inr h) (Or.inr k)) k]

end Sieve

/- Monotone recovery from dyadic sums. A block of length t at height ht
has asymptotic mass c(2h+1)t². We will use a lower and an upper block with
one intervening block, and only then make the relative mesh small. -/

theorem count_mono : Monotone count := by
  intro a b h
  exact Nat.card_mono (s:={n : ℕ | n ≤ a ∧ InS n}) (t:={n : ℕ | n ≤ b ∧ InS n})
    ((Set.finite_Iic b).subset fun _ h => h.1) fun _ ha => ⟨ha.1.trans h,ha.2⟩

theorem scale_limit (F : ℕ → ℝ) (c : ℝ)
    (hf : Tendsto (fun n : ℕ => F n / (n:ℝ)^2) atTop (𝓝 c)) (h : ℕ) (hh : 0 < h) :
    Tendsto (fun t : ℕ => F (h*t)/(t:ℝ)^2) atTop (𝓝 (c*h^2)) := by
  have ht : Tendsto (fun t : ℕ => h*t) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with t hb
    exact hb.trans (Nat.le_mul_of_pos_left _ hh)
  apply ((hf.comp ht).mul_const ((h:ℝ)^2)).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht'
  simp only [Function.comp_apply,Nat.cast_mul]
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  field_simp

theorem block_limit (C : ℕ → ℝ) (c : ℝ)
    (hf : Tendsto (fun n : ℕ => (∑ i ∈ range n, C i)/(n:ℝ)^2) atTop (𝓝 c))
    (h : ℕ) (hh : 0 < h) :
    Tendsto (fun t : ℕ => (∑ i ∈ range t, C (h*t+i))/(t:ℝ)^2)
      atTop (𝓝 ((2*h+1)*c)) := by
  let F := fun n : ℕ => ∑ i ∈ range n, C i
  have ht := (scale_limit F c hf (h+1) (by omega)).sub (scale_limit F c hf h hh)
  rw [show (2*(h:ℝ)+1)*c = c*((↑(h+1 : ℕ):ℝ)^2) - c*h^2 by push_cast; ring]
  exact ht.congr fun t => by
    dsimp [F]
    rw [add_mul,one_mul,sum_range_add,← sub_div,add_sub_cancel_left]

theorem log_mesh (h : ℕ) :
    Tendsto (fun k : ℕ => Nat.log (2^(h+1)) k) atTop atTop := by
  have hb : 1 < (2:ℕ)^(h+1) := one_lt_pow₀ (by decide) (by omega)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop ((2^(h+1))^b)] with k hk
  exact (Nat.le_log_iff_pow_le hb (by have : 0 < k := lt_of_lt_of_le (by positivity) hk
                                      exact this.ne')).mpr hk

theorem mesh_bounds (h k t : ℕ) (hk : 1 < k) (ht : h+1 ≤ t)
    (he : t = Nat.log (2^(h+1)) k) :
    2^((h+1)*t) ≤ k ∧ k ≤ 2^((h+2)*t) ∧
    2*(h+1:ℝ)*t*(5*Real.log 2) ≤ 10*Real.log k ∧
    10*Real.log k ≤ 2*(h+2:ℝ)*t*(5*Real.log 2) := by
  have hl : 2^((h+1)*t) ≤ k := by rw [pow_mul,he]; exact Nat.pow_log_le_self _ (by omega)
  have hu : k ≤ 2^((h+2)*t) := by
    have hb : 1 < (2:ℕ)^(h+1) := one_lt_pow₀ (by decide) (by omega)
    have hs : k < 2^((h+1)*(t+1)) := by rw [pow_mul,he]; exact Nat.lt_pow_succ_log_self hb k
    exact hs.le.trans (Nat.pow_le_pow_right (by decide) (by linarith only [ht]))
  refine ⟨hl,hu,?_,?_⟩
  · have e : (2:ℝ)^((h+1)*t) ≤ k := by exact_mod_cast hl
    have hh := Real.log_le_log (by positivity) e
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith only [hh]
  · have e : (k:ℝ) ≤ 2^((h+2)*t) := by exact_mod_cast hu
    have hh := Real.log_le_log (by positivity) e
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith only [hh]

theorem averaged_to_pointwise
    (hf : Tendsto (fun n : ℕ => (∑ i ∈ range n, (count (2^i):ℝ))/(n:ℝ)^2)
      atTop (𝓝 (5*Real.log 2))) :
    Tendsto (fun k : ℕ => (count k : ℝ) / (10 * Real.log k)) atTop (𝓝 1) := by
  let c := 5*Real.log 2
  let C := fun i : ℕ => (count (2^i):ℝ)
  have hc : 0 < c := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let a := max 0 (1-ε)
  have ha : a < 1 := max_lt (by norm_num) (by linarith)
  have hna : 0 ≤ a := le_max_left _ _
  have hea : 1-ε ≤ a := le_max_right _ _
  obtain ⟨h,hh⟩ := exists_nat_gt (3/(2*(1-a)))
  have h0 : 0 < h := by
    have : (0:ℝ) < h := lt_trans (by exact div_pos (by norm_num) (by linarith)) hh
    exact_mod_cast this
  have gap := (div_lt_iff₀ (by linarith : (0:ℝ) < 2*(1-a))).mp hh
  have lo : a*(2*(h+2:ℝ))*c < (2*h+1)*c :=
    mul_lt_mul_of_pos_right (by linarith only [ha,gap]) hc
  have hi : (2*((↑(h+2 : ℕ)):ℝ)+1)*c < (1+ε)*(2*(h+1:ℝ))*c := by
    apply mul_lt_mul_of_pos_right _ hc
    push_cast
    linarith only [hε,gap,mul_le_mul_of_nonneg_right hea (Nat.cast_nonneg (α:=ℝ) h)]
  have hl := (block_limit C c hf h h0).eventually (lt_mem_nhds lo)
  have hu := (block_limit C c hf (h+2) (by omega)).eventually (gt_mem_nhds hi)
  filter_upwards [eventually_gt_atTop 1,(log_mesh h).eventually (eventually_ge_atTop (h+1)),
    (log_mesh h).eventually hl,(log_mesh h).eventually hu] with k hk ht lower upper
  let t := Nat.log (2^(h+1)) k
  have ht' : 0 < t := lt_of_lt_of_le (Nat.succ_pos h) ht
  have tp : 0 < (t:ℝ) := by exact_mod_cast ht'
  have kp : 0 < 10*Real.log k :=
    mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hk))
  obtain ⟨hkl,hku,hll,hlu⟩ := mesh_bounds h k t hk ht rfl
  have lb : ∑ i ∈ range t, C (h*t+i) ≤ (t:ℝ)*count k := by
    calc
      _ ≤ ∑ _i ∈ range t, (count k:ℝ) := by
        apply sum_le_sum
        intro i hi
        have e := mem_range.mp hi
        have hh : 2^(h*t+i) ≤ k :=
          le_trans (Nat.pow_le_pow_right (by decide) (by rw [add_mul,one_mul]; omega)) hkl
        dsimp [C]
        exact_mod_cast count_mono hh
      _ = _ := by simp
  have ub : (t:ℝ)*count k ≤ ∑ i ∈ range t, C ((h+2)*t+i) := by
    calc
      _ = ∑ _i ∈ range t, (count k:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        have hh : k ≤ 2^((h+2)*t+i) :=
          le_trans hku (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
        dsimp [C]
        exact_mod_cast count_mono hh
  change a*(2*(h+2:ℝ))*c < (∑ i ∈ range t, C (h*t+i))/(t:ℝ)^2 at lower
  change (∑ i ∈ range t, C ((h+2)*t+i))/(t:ℝ)^2 < (1+ε)*(2*(h+1:ℝ))*c at upper
  have low := ((lt_div_iff₀ (sq_pos_of_pos tp)).mp lower).trans_le lb
  have high := ub.trans_lt ((div_lt_iff₀ (sq_pos_of_pos tp)).mp upper)
  change 10*Real.log k ≤ 2*(h+2:ℝ)*t*c at hlu
  change 2*(h+1:ℝ)*t*c ≤ 10*Real.log k at hll
  rw [Real.dist_eq,abs_lt]
  constructor
  · have hx : a < (count k:ℝ)/(10*Real.log k) := by
      rw [lt_div_iff₀ kp]
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlu hna)
      apply lt_of_mul_lt_mul_left _ tp.le
      linarith only [low]
    linarith only [hx,hea]
  · have hx : (count k:ℝ)/(10*Real.log k) < 1+ε := by
      rw [div_lt_iff₀ kp]
      apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hll (by positivity : 0 ≤ 1+ε))
      apply lt_of_mul_lt_mul_left _ tp.le
      linarith only [high]
    linarith only [hx]

/-- Ordinary records. For each core m one tests divisors d of 2m for
integrality and primality of (σ(m)+d)/(2m−σ(m)). -/
def H1 : Prop :=
  let A := fun m d n : ℕ =>
    Odd m ∧ 0 < d ∧ d ∣ 2*m ∧ ∃ p : ℕ,
      p.Prime ∧ Odd p ∧ (∀ q : ℕ, q.Prime → q ∣ m → q < p) ∧
      ¬p ∣ sigma 1 m ∧ (2*m-sigma 1 m)*p = sigma 1 m+d ∧ n = m*p
  Tendsto (fun N : ℕ =>
    (∑ j ∈ range N, ({r : ℕ × ℕ | ∃ n ≤ 2^j, A r.1 r.2 n}.ncard : ℝ)) / (N:ℝ)^2)
    atTop (𝓝 (5*Real.log 2))

/-- Exceptional records. For each core m and divisor d of 2mσ(m) the
prime is forced by d or by the short interval. The affine equation
determines the power. Only a one-sided estimate is needed here. -/
def H2 : Prop :=
  let E := fun m d n : ℕ =>
    Odd m ∧ 0 < d ∧ d ∣ 2*m*sigma 1 m ∧ ∃ p a : ℕ,
      p.Prime ∧ Odd p ∧ (∀ q : ℕ, q.Prime → q ∣ m → q < p) ∧
      ((p ∣ d ∧ p ∣ sigma 1 m) ∨
        (0 < a ∧ sigma 1 m < (2*m-sigma 1 m)*p ∧
         (2*m-sigma 1 m)*p < sigma 1 m + 2*(2*m-sigma 1 m))) ∧
      d ∣ 2*m*p^(a+1) ∧
      2*m*(p-1)*p^(a+1) + sigma 1 m = sigma 1 m*p*p^(a+1) + (p-1)*d ∧
      n = m*p^(a+1)
  Tendsto (fun N : ℕ =>
    (∑ j ∈ range N, ({r : ℕ × ℕ | ∃ n ≤ 2^j, E r.1 r.2 n}.ncard : ℝ)) / (N:ℝ)^2)
    atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2101_09718.main := by
  intro h1 h2
  let A := fun m d n : ℕ =>
    Odd m ∧ 0 < d ∧ d ∣ 2*m ∧ ∃ p : ℕ,
      p.Prime ∧ Odd p ∧ (∀ q : ℕ, q.Prime → q ∣ m → q < p) ∧
      ¬p ∣ sigma 1 m ∧ (2*m-sigma 1 m)*p = sigma 1 m+d ∧ n = m*p
  let E := fun m d n : ℕ =>
    Odd m ∧ 0 < d ∧ d ∣ 2*m*sigma 1 m ∧ ∃ p a : ℕ,
      p.Prime ∧ Odd p ∧ (∀ q : ℕ, q.Prime → q ∣ m → q < p) ∧
      ((p ∣ d ∧ p ∣ sigma 1 m) ∨
        (0 < a ∧ sigma 1 m < (2*m-sigma 1 m)*p ∧
         (2*m-sigma 1 m)*p < sigma 1 m + 2*(2*m-sigma 1 m))) ∧
      d ∣ 2*m*p^(a+1) ∧
      2*m*(p-1)*p^(a+1) + sigma 1 m = sigma 1 m*p*p^(a+1) + (p-1)*d ∧
      n = m*p^(a+1)
  let U := fun j : ℕ => ({r : ℕ × ℕ | ∃ n ≤ 2^j, A r.1 r.2 n}.ncard : ℝ)
  let V := fun j : ℕ => ({r : ℕ × ℕ | ∃ n ≤ 2^j, E r.1 r.2 n}.ncard : ℝ)
  change Tendsto (fun N : ℕ => (∑ j ∈ range N, U j)/(N:ℝ)^2)
    atTop (𝓝 (5*Real.log 2)) at h1
  change Tendsto (fun N : ℕ => (∑ j ∈ range N, V j)/(N:ℝ)^2)
    atTop (𝓝 0) at h2
  have hsum (j : ℕ) : (count (2^j):ℝ) = U j + V j + 1 := by
    dsimp [U,V]
    rw [exact_sieve A E (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
      (show 1 ≤ (2:ℕ)^j by exact Nat.one_le_pow _ _ (by decide))]
    push_cast
    rfl
  have h0 : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht := (h1.add h2).add h0
  rw [add_zero,add_zero] at ht
  apply averaged_to_pointwise
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  simp only [hsum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  field_simp
end OMA.R_arxiv_2101_09718_R3
