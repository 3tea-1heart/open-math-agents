import OMAReductions.R_oeis_a241927_R2

-- Reduction oeis-a241927.R2.H1.R1 of step oeis-a241927.R2.H1
-- Source: https://oeis.org/A241927 (V. Shevelev), A050376.
-- Credit: @QYshen-0521 for #225854 and the FD prime dichotomy.
-- Credit: @kumagi for progression sieves and multiplicities in #388106, #390776 and #390816.
-- Credit: @green1052 for the shifted union method in #222656.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a230219.R1.H1.lean

namespace OMA.R_oeis_a241927_R2_H1_R1
open OMA.S_oeis_a241927
open Finset
open scoped Classical

lemma cases_fd {a : ℕ} (h : IsFermiDiracPrime a) :
    a.Prime ∨ ∃ u : ℕ, IsFermiDiracPrime u ∧ a=u^2 := by
  obtain ⟨p,k,hp,rfl⟩ := h
  cases k with
  | zero => exact Or.inl (by simpa)
  | succ k => exact Or.inr ⟨p^(2^k),⟨p,k,hp,rfl⟩,by rw [pow_succ 2 k,pow_mul]⟩

lemma square_cases (a : ℕ) :
    (a%2=0 ∧ (a^2%8=0 ∨ a^2%8=4)) ∨ (a%2=1 ∧ a^2%8=1) := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt a (by decide : 0 < 8)
  rw [show a%2=(a%8)%2 by omega]
  interval_cases a%8 <;> decide


set_option maxHeartbeats 2000000 in
/- All sufficiently large numbers in this progression really are
in the scope of the parent hypothesis. -/
theorem guard (n : ℕ) (hn : 100 < n) (h8 : n%8=0) (h3 : n%3=1)
    (h5 : n%5=1) (h23 : n%23=9) (h7 : n%7=3) : ¬ (∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t) := by
  rintro ⟨k,t,ht,he⟩
  have step (j : ℕ) : 3^(2^(j+1))%8=1 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ 2 (j+1),pow_mul,Nat.pow_mod,ih]
  have hp : t.Prime := by
    rcases cases_fd ht with hp|⟨u,_,hu⟩
    · exact hp
    clear h3 h5 h23 h7
    have := square_cases u
    cases k with
    | zero => norm_num at he; omega
    | succ k => have := step k; omega
  clear h8
  match k with
  | 0 =>
    clear h3 h5 h23
    norm_num at he
    exact (Nat.prime_def_lt'.mp hp).2 7 (by decide) (by omega) (by omega)
  | 1 =>
    clear h3 h5 h7
    norm_num at he
    exact (Nat.prime_def_lt'.mp hp).2 23 (by decide) (by omega) (by omega)
  | j+2 =>
    clear h7 h23
    have hm (i : ℕ) : 3^(2^(i+2))%5=1 := by
      induction i with
      | zero => decide
      | succ i ih =>
        rw [pow_succ 2 (i+2),pow_mul,Nat.pow_mod,ih]
    have := hm j
    have hd : 5 ∣ t := by omega
    have hte := (Nat.dvd_prime hp).mp hd
    have h3d : 3 ∣ 3^(2^(j+2)) := dvd_pow_self _ (by positivity)
    omega


lemma wheel {m : ℕ} (hm : 23 ≤ m) (k : ℕ) :
    367080 ∣ 4*k*primorial m := by
  have h : 91770 ∣ primorial m :=
    dvd_trans (show 91770 ∣ primorial 23 by decide +kernel) (primorial_dvd_primorial hm)
  obtain ⟨a,ha⟩ := h
  exact ⟨k*a,by rw [ha]; ring⟩

/-- A prime in the interval around c would put a small divisor into
the complementary summand. The central three positions are composite. -/
lemma clear_interval (n c M p q : ℕ) (hc : 100 < c) (hcn : c ≤ n)
    (hw : 367080 ∣ c+704) (hm : primorial M ∣ n-c)
    (hp : p.Prime) (hq : q.Prime) (he : n=p+q) (hl : M < q)
    (left : c ≤ p+M) : c+M < p := by
  by_contra! right
  have kill (d : ℕ) (hd : 2 ≤ d) (hdm : d ≤ M) (eq : q+d=n-c ∨ q=(n-c)+d) :
      False := by
    obtain ⟨a,ha,had⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have hle := (Nat.le_of_dvd (by omega) had).trans hdm
    have hdv := (ha.dvd_primorial_iff.mpr hle).trans hm
    apply (Nat.prime_def_lt'.mp hq).2 a ha.two_le (by omega)
    rcases eq with h|h
    · rw [← h] at hdv
      exact (Nat.dvd_add_iff_left had).mpr hdv
    rw [h]
    exact dvd_add hdv had
  by_cases h : p+2 ≤ c
  · exact kill (c-p) (by omega) (by omega) (Or.inr (by omega))
  by_cases h' : c+2 ≤ p
  · exact kill (p-c) (by omega) (by omega) (Or.inl (by omega))
  rcases (show p=c-1 ∨ p=c ∨ p=c+1 by omega) with h|h|h
  · exact (Nat.prime_def_lt'.mp hp).2 3 (by decide) (by omega) (by omega)
  · exact (Nat.prime_def_lt'.mp hp).2 2 (by decide) (by omega) (by omega)
  · exact (Nat.prime_def_lt'.mp hp).2 19 (by decide) (by omega) (by omega)

/-- Two adjoining intervals. Their centers are 4 times the inner
primorial apart, so the second interval starts at the end of the first. -/
theorem obstruction (x k : ℕ) (hk : 1 ≤ k) :
    let r := 704+367080*x
    let m := 4*primorial r-r
    let n := m+4*k*primorial m
    4 ≤ n ∧ n%6=4 ∧ ¬ (∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t) ∧
      ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n=p+q → 2*m+2*r < p := by
  intro r m n
  have hr : 704 ≤ r := by unfold r; omega
  have he : m+r = 4*primorial r := Nat.sub_add_cancel (by have := le_primorial_self (n:=r); omega)
  have hm : 3*r ≤ m := by have := le_primorial_self (n:=r); omega
  have hn : n-m=4*k*primorial m := by unfold n; omega
  have hmn : 5*m ≤ n := by
    have hx : 4*m ≤ 4*k*primorial m := Nat.mul_le_mul (by omega) le_primorial_self
    unfold n
    omega
  have hw : 367080 ∣ m+r := by
    rw [he]
    simpa using wheel (m:=r) (by omega) 1
  have hrw : 367080 ∣ r-704 := by unfold r; simp
  have hmw : 367080 ∣ m+704 := by omega
  have hnw : 367080 ∣ n+704 := by
    have := wheel (m:=m) (by omega) k
    omega
  refine ⟨by omega,by omega,guard n (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega),?_⟩
  intro p q hp hq h
  by_contra! hle
  have hd : primorial m ∣ n-m := by rw [hn]; apply dvd_mul_left
  have left := clear_interval n m m p q (by omega) (by omega) hmw hd hp hq h (by omega) (by omega)
  have h2 : primorial r ∣ n-(2*m+r) := by
    rw [show n-(2*m+r) = (n-m)-(m+r) by omega,he]
    exact Nat.dvd_sub ((primorial_dvd_primorial (by omega : r ≤ m)).trans hd)
      (dvd_mul_left _ _)
  have h3 := clear_interval n (2*m+r) r p q (by omega) (by omega) (by omega)
    h2 hp hq h (by omega) (by omega)
  omega

lemma log_bound (m n : ℕ) (hn : 0 < n) (h : n < 8*primorial m) :
    n.log2 ≤ 2*m+2 := by
  have hh : n < 2^(2*m+3) := by
    rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
    have := primorial_le_four_pow m
    norm_num
    omega
  exact Nat.le_of_lt_succ ((Nat.log2_lt hn.ne').mpr hh)

/-- There are arbitrarily late inputs outside the excluded shifts for
which every Goldbach pair has both primes above log₂ n + log₂ log₂ n
(with integer logarithms). Existence of a pair is not assumed. -/
theorem logarithmic (B : ℕ) :
    ∃ n > B, 4 ≤ n ∧ n%6=4 ∧ ¬ (∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t) ∧
      ∀ p q : ℕ, p.Prime → q.Prime → n=p+q → n.log2+n.log2.log2 < min p q := by
  let r := 704+367080*B
  let m := 4*primorial r-r
  let n := m+4*1*primorial m
  obtain ⟨hn,h6,hs,hp⟩ := obstruction B 1 le_rfl
  change n%6=4 at h6
  change ∀ p q : ℕ, p.Prime → q.Prime → n=p+q → 2*m+2*r < p at hp
  have hr : 704+B ≤ r := by unfold r; omega
  have he : m+r = 4*primorial r := Nat.sub_add_cancel (by have := le_primorial_self (n:=r); omega)
  have hm : 3*r ≤ m := by have := le_primorial_self (n:=r); omega
  have hnm : 5*m ≤ n ∧ n < 8*primorial m := by
    have := le_primorial_self (n:=m)
    unfold n
    omega
  have hlog := log_bound m n (by omega) hnm.2
  have hlog' : n.log2.log2 ≤ 2*r+2 := by
    by_cases hz : n.log2=0
    · rw [hz]; simp
    exact log_bound r _ (by omega) (by omega)
  have hdiv : 6 ∣ 2*m+2*r := by
    have := wheel (m:=r) (by omega) 1
    simp only [mul_one] at this
    omega
  refine ⟨n,by omega,hn,h6,hs,?_⟩
  intro p q hpr hqr heq
  have h1 := hp p q hpr hqr heq
  have h2 := hp q p hqr hpr (by omega)
  have h3 := (Nat.prime_def_lt'.mp hpr).2 3 (by decide) (by omega)
  have h4 := (Nat.prime_def_lt'.mp hqr).2 3 (by decide) (by omega)
  have h5 := (Nat.prime_def_lt'.mp hpr).2 2 (by decide) (by omega)
  have h7 := (Nat.prime_def_lt'.mp hqr).2 2 (by decide) (by omega)
  have step (x y z : ℕ) (hx : ¬2 ∣ x) (hx' : ¬3 ∣ x) (hy : ¬3 ∣ y)
      (hs : (x+y)%6=4) (hd : 6 ∣ z) (hl : z < x) : z+5 ≤ x := by
    have hx2 : x%2=1 := by omega
    have hx3 : x%3=2 := by omega
    omega
  have hp' := step p q _ h5 h3 h4 (by rwa [← heq]) hdiv h1
  have hq' := step q p _ h7 h4 h3 (by rwa [Nat.add_comm,← heq]) hdiv h2
  omega


/-- Every even target residue is a sum of two units. Lift each unit
independently by Dirichlet's theorem to make both primes large. -/
lemma two_units (N a B : ℕ) (hn : N ≠ 0) (ha : 2 ∣ a) :
    ∃ p q : ℕ, B < p ∧ B < q ∧ p.Prime ∧ q.Prime ∧ p+q ≡ a [MOD N] := by
  let S := N.primeFactors
  let R (d : ℕ) := if a%d=1 then 2 else 1
  have pair : Set.Pairwise (↑S : Set ℕ) (fun d e => d.Coprime e) := by
    intro d hd e he hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hd)
      (Nat.prime_of_mem_primeFactors he)).mpr hne
  have nz : ∀ d ∈ S, d ≠ 0 := fun _ hd => (Nat.prime_of_mem_primeFactors hd).ne_zero
  let z := Nat.chineseRemainderOfFinset R id S nz pair
  have avoid (d : ℕ) (hd : d.Prime) (hdn : d ∣ N) :
      ¬ d ∣ z.val ∧ ¬ z.val ≡ a [MOD d] := by
    have h : z.val ≡ R d [MOD d] := z.property d (Nat.mem_primeFactors.mpr ⟨hd,hdn,hn⟩)
    change z.val%d = R d %d at h
    rw [Nat.dvd_iff_mod_eq_zero]
    change _ ∧ ¬ z.val%d=a%d
    rw [h]
    unfold R
    have := hd.two_le
    split
    next he =>
      have hg : 2 < d := by
        by_contra! h'
        have : d=2 := by omega
        subst d
        omega
      rw [Nat.mod_eq_of_lt hg]
      omega
    next he =>
      rw [Nat.mod_eq_of_lt hd.one_lt]
      omega
  have hc : z.val.Coprime N := by
    apply Nat.coprime_of_dvd'
    exact fun d hd h1 h2 => ((avoid d hd h2).1 h1).elim
  obtain ⟨p,hp,hpr,hp'⟩ := Nat.forall_exists_prime_gt_and_modEq B hn hc
  let v := a+p*N-p
  have hv : p+v ≡ a [MOD N] := by
    have hle : p ≤ p*N := Nat.le_mul_of_pos_right p (by omega)
    rw [show p+v=a+p*N by unfold v; omega]
    exact Nat.modEq_of_dvd (by simp : (N : ℤ) ∣ (a : ℤ) - ↑(a+p*N : ℕ))
  have hvc : v.Coprime N := by
    apply Nat.coprime_of_dvd'
    intro d hd hdv hdn
    have hq : p ≡ a [MOD d] := by
      have hz := Nat.modEq_zero_iff_dvd.mpr hdv
      exact (show p ≡ p+v [MOD d] by simpa using hz.symm.add_left p).trans (hv.of_dvd hdn)
    exact ((avoid d hd hdn).2 ((hp'.of_dvd hdn).symm.trans hq)).elim
  obtain ⟨q,hq,hqr,hq'⟩ := Nat.forall_exists_prime_gt_and_modEq B hn hvc
  exact ⟨p,q,hp,hq,hpr,hqr,(hq'.add_left p).trans hv⟩

/-- For any fixed bound we can additionally guarantee that a pair
exists, so the lower bound on its smaller prime is nonvacuous. -/
theorem unbounded (B : ℕ) :
    ∃ n > B, 4 ≤ n ∧ n%6=4 ∧ ¬ (∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t) ∧ (∃ p q : ℕ, p.Prime ∧ p%3=2 ∧ q.Prime ∧ q%3=2 ∧ n=p+q) ∧
      ∀ p q : ℕ, p.Prime → q.Prime → n=p+q → B < min p q := by
  let r := 704+367080*B
  let m := 4*primorial r-r
  have hr : B+704 ≤ r := by unfold r; omega
  have hm : 3*r ≤ m := by unfold m; have := le_primorial_self (n:=r); omega
  obtain ⟨p,q,hp,hq,hpr,hqr,h⟩ := two_units (4*primorial m) m m
    (by have := primorial_pos m; omega) (by unfold m r; omega)
  have hd := (Nat.modEq_iff_dvd' (by omega : m ≤ p+q)).mp h.symm
  obtain ⟨k,hk⟩ := hd
  have hk' : 1 ≤ k := by by_contra! h; rw [show k=0 by omega,mul_zero] at hk; omega
  have he : m+4*k*primorial m = p+q := by
    rw [show 4*k*primorial m=4*primorial m*k by ring]
    omega
  obtain ⟨h4,h6,hs,hw⟩ := obstruction B k hk'
  change (m+4*k*primorial m)%6=4 at h6
  have hl := (Nat.prime_def_lt'.mp hpr).2 3 (by decide) (by omega)
  have hu := (Nat.prime_def_lt'.mp hqr).2 3 (by decide) (by omega)
  refine ⟨m+4*k*primorial m,by omega,h4,h6,hs,⟨p,q,hpr,by omega,hqr,by omega,he⟩,?_⟩
  intro u v hu hv huv
  have h1 : 2*m+2*r < u := hw u v hu hv huv
  have h2 : 2*m+2*r < v := hw v u hv hu ((Nat.add_comm v u).symm ▸ huv)
  omega

lemma extract (M i : ℕ) (L : List ℕ)
    (h : (L.foldr (fun b v => (M <<< b) ||| v) 0).testBit i = true) :
    ∃ b ∈ L, b ≤ i ∧ M.testBit (i-b) = true := by
  induction L with
  | nil => simp at h
  | cons b Bs ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨b, by simp, h.1, h.2⟩
    obtain ⟨c,hc,h1,h2⟩ := ih h
    exact ⟨c,by simp [hc],h1,h2⟩

lemma larger_prime (p B : ℕ) (hp : B < p) (hb : 1 < B)
    (h : decide (p ≤ B^2 ∧ p.gcd (Nat.factorial B) = 1) = true) : p.Prime := by
  obtain ⟨hu,hc⟩ := of_decide_eq_true h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have ht := Nat.minFac_prime (show p ≠ 1 by omega)
  have hle : p.minFac ≤ B := by nlinarith
  exact ht.ne_one (Nat.eq_one_of_dvd_coprimes (Nat.coprime_iff_gcd_eq_one.mpr hc)
    (Nat.minFac_dvd _) (Nat.dvd_factorial ht.pos hle))

lemma check_prime (p : ℕ) :
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 2510 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 2510^2 ∧ a.gcd (Nat.factorial 2510) = 1)
    check p = true → p.Prime := by
  intro check ht
  unfold check at ht
  split at ht
  · exact of_decide_eq_true ht
  split at ht
  · exact larger_prime p 60 (by omega) (by decide) ht
  exact larger_prime p 2510 (by omega) (by decide) ht

lemma stride_bit (b k u : ℕ) (hu : u < 2^k) :
    (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (b*2^j))) k).testBit (b*u) = true := by
  induction k generalizing u with
  | zero =>
    have : u=0 := by simpa using hu
    simp [this]
  | succ k ih =>
    dsimp only
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases h : u < 2^k
    · exact Or.inl (ih u h)
    right
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,← Nat.mul_sub]
    rw [pow_succ] at hu
    exact ⟨Nat.mul_le_mul_left _ (by omega),ih _ (by omega)⟩

lemma or_bit {D : List ℕ} (mask : ℕ → ℕ) {i p : ℕ} (hp : p ∈ D)
    (h : (mask p).testBit i = true) :
    (D.foldr (fun p v => mask p ||| v) 0).testBit i = true := by
  induction D with
  | nil => simp at hp
  | cons a D ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl h
    exact Or.inr (ih hp)
/-- A least prime factor of a composite value must lie in D. The
product test checks this for all small factors at once. Divisibility
by a prime passes from the sixth power to the product, and all its
listed factors are themselves certified prime. -/
lemma surviving_prime (D : List ℕ) (i : ℕ) (hi : i < 1048576) (hip : 0 < i)
    (start : ℕ → ℕ) :
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
    let C := D.foldr (fun p v => mask p ||| v) 0
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 2510 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 2510^2 ∧ a.gcd (Nat.factorial 2510) = 1)
    ((List.range 2511).all (fun i =>
      decide (i ≤ 1 ∨ i%2=0 ∨ i%3=0 ∨ i ∣ D.prod^6)) = true ∧
    D.all (fun p => check p && decide (0 < start p ∧ start p < p ∧ p ∣ 6*start p-1)) = true) →
    C.testBit i = false → (6*i-1).Prime := by
  intro mask C check hD hC
  by_contra hn
  let d := (6*i-1).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd' : d ∣ 6*i-1 := Nat.minFac_dvd _
  have hs : d^2 ≤ 6*i-1 := Nat.minFac_sq_le_self (by omega) hn
  have hub : d < 2511 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  have ho : d%2 ≠ 0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans hd'
    omega
  have ht : d%3 ≠ 0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans hd'
    omega
  have hc := of_decide_eq_true (List.all_eq_true.mp hD.1 d (List.mem_range.mpr hub))
  have hne := hd.two_le
  have hdD : d ∣ D.prod := hd.dvd_of_dvd_pow
    (((hc.resolve_left (Nat.not_le.mpr hne)).resolve_left ho).resolve_left ht)
  obtain ⟨p,hp,hpd⟩ := (Nat.prime_iff.mp hd).dvd_prod_iff.mp hdD
  have ha := List.all_eq_true.mp hD.2 p hp
  rw [Bool.and_eq_true,decide_eq_true_eq] at ha
  have heq : d=p := ((Nat.dvd_prime (check_prime p ha.1)).mp hpd).resolve_left hd.ne_one
  have hpd' : p ∣ d := dvd_of_eq heq.symm
  have hodd : p%2 = 1 := by omega
  have hthree : p%3 ≠ 0 := by omega
  obtain ⟨hpos,hsmall,hstart⟩ := ha.2
  have he : 6*i-1 ≡ 6*start p-1 [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr (hpd'.trans hd')).trans
      (Nat.modEq_zero_iff_dvd.mpr hstart).symm
  have hwpos : 1 ≤ 6 := by omega
  have he' : 6*i ≡ 6*start p [MOD p] := by
    have hh := he.add_right 1
    rwa [Nat.sub_add_cancel (Nat.mul_pos hwpos hip),
      Nat.sub_add_cancel (Nat.mul_pos hwpos hpos)] at hh
  have hcop : p.Coprime (2*3) := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd),
     (Nat.prime_three.coprime_iff_not_dvd.mpr
       (fun h => hthree (Nat.mod_eq_zero_of_dvd h))).symm⟩
  have hm : i ≡ start p [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one he'
  have he' : i%p=start p := Eq.trans hm (Nat.mod_eq_of_lt hsmall)
  have hv := Nat.div_add_mod i p
  rw [he'] at hv
  have hlim : i/p < 2^(Nat.log2 (1048576/p)+1) :=
    lt_of_le_of_lt (Nat.div_le_div_right hi.le) Nat.lt_log2_self
  have hh : (mask p).testBit i = true := by
    unfold mask
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by omega,?_⟩
    rw [show i-start p=p*(i/p) by omega]
    exact stride_bit _ _ _ hlim
  exact Bool.false_ne_true (hC.symm.trans (or_bit mask hp hh))

lemma from_list (L : List ℕ) (i : ℕ)
    (h : (L.foldr (fun b v => ((1:ℕ) <<< b) ||| v) 0).testBit i = true) :
    i ∈ L := by
  obtain ⟨a,ha,hle,hb⟩ := extract 1 i L h
  rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at hb
  rwa [show i=a by omega]


lemma levels (M : ℕ → ℕ) (t : ℕ) (L : List ℕ) :
    let T := L.foldr (fun p (v : ℕ × ℕ × ℕ × ℕ) =>
      let t := M p
      (t ||| v.1,(t &&& v.1) ||| v.2.1,(t &&& v.2.1) ||| v.2.2.1,
        (t &&& v.2.2.1) ||| v.2.2.2)) (0,0,0,0)
    let k := (L.filter fun p => (M p).testBit t).length
    (T.1.testBit t = true ↔ 1 ≤ k) ∧
    (T.2.1.testBit t = true ↔ 2 ≤ k) ∧
    (T.2.2.1.testBit t = true ↔ 3 ≤ k) ∧
    (T.2.2.2.testBit t = true ↔ 4 ≤ k) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    dsimp only at ih
    obtain ⟨h1,h2,h3,h4⟩ := ih
    simp only [List.foldr_cons,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,
      Bool.and_eq_true,List.filter_cons]
    cases hx : (M p).testBit t with
    | false =>
      simp only [Bool.false_eq_true,if_false,false_or,false_and]
      exact ⟨h1,h2,h3,h4⟩
    | true =>
      simp only [if_true,List.length_cons,eq_self,true_or,true_and,true_iff,h1,h2,h3,h4]
      omega

/- Shift the prime mask for q = 6i−1 by floor(p/6), discarding
indices with q < p before shifting. Each unordered pair counts once. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 32000000 in
theorem certificate :
    ∃ A B D : List ℕ,
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 2510 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 2510^2 ∧ a.gcd (Nat.factorial 2510) = 1)
    let start := fun p : ℕ => ((6-p%6)*p+1)/6
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
    let C := D.foldr (fun p v => mask p ||| v) 0
    let orL := fun (A : List ℕ) (M : ℕ) => A.foldr (fun b v => (M <<< b) ||| v) 0
    let J := ((2^1048575-1) <<< 1 : ℕ)
    let Z := orL B 1 ||| (J ^^^ (C &&& J))
    let E : List ℕ := [1,2,3,4,5,6,7,8,854698,1034378,377230,597522]
    A.Nodup ∧ A.all (fun p => check p && decide (p%6=5)) = true ∧
    B.all (fun b => decide (0 < b) && check (6*b-1)) = true ∧
    ((List.range 2511).all (fun i =>
      decide (i ≤ 1 ∨ i%2=0 ∨ i%3=0 ∨ i ∣ D.prod^6)) = true ∧
    D.all (fun p => check p && decide (0 < start p ∧ start p < p ∧ p ∣ 6*start p-1)) = true) ∧
    ∀ z ∈ ([(1,557),(2,659),(3,977),(4,983)] : List (ℕ × ℕ)),
    let k := z.1
    let b := z.2
    let L := A.filter (fun p => decide (p ≤ b))
    let M := fun p : ℕ => (Z >>> ((p+1)/6)) <<< (p/6+(p+1)/6)
    let T := L.foldr (fun p (v : ℕ × ℕ × ℕ × ℕ) =>
      let t := M p
      (t ||| v.1,(t &&& v.1) ||| v.2.1,(t &&& v.2.1) ||| v.2.2.1,
        (t &&& v.2.2.1) ||| v.2.2.2)) (0,0,0,0)
    let S := (if k=1 then T.1 else if k=2 then T.2.1 else
      if k=3 then T.2.2.1 else T.2.2.2) ||| orL E 1
    J &&& S = J := by
  refine ⟨([
    [5,11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,191,197,227],
    [233,239,251,257,263,269,281,293,311,317,347,353,359,383,389,401,419,431,443,449,461,467,479,491],
    [503,509,521,557,563,569,587,593,599,617,641,647,653,659,677,683,701,719,743,761,773,797,809,821],
    [827,839,857,863,881,887,911,929,941,947,953,971,977,983]] : List (List ℕ)).flatten,
    ([
    [1,2,3,4,5,7,8,9,10,12,14,15,17,18,19,22,23,25,28,29,30,32,33,38],
    [39,40,42,43,44,45,47,49,52,53,58,59,60,64,65,67,70,72,74,75,77,78,80,82],
    [84,85,87,93,94,95,98,99,100,103,107,108,109,110,113,114,117,120,124,127,129,133,135,137],
    [138,140,143,144,147,148,152,155,157,158,159,162,163,164,169,170,172,175,177,182,183,184,185,192],
    [194,197,198,199,203,204,205,210,213,214,215,217,218,220,227,228,229,235,238,239,240,242,247,248],
    [249,250,252,254,259,260,262,264,267,268,269,270,273,278,283,285,287,289,298,302,304,308,312,313],
    [315,317,318,319,322,325,329,330,333,334,338,340,344,345,347,348,350,352,355,357,359,368,369,373],
    [374,378,379,383,385,389,390,392,393,397,399,400,402,403,404,407,408,410,413]] : List (List ℕ)).flatten,
    ([
    [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101],
    [103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229],
    [233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373],
    [379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521],
    [523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673],
    [677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839],
    [853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013],
    [1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181],
    [1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361],
    [1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531],
    [1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699],
    [1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889],
    [1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083],
    [2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273],
    [2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441],
    [2447,2459,2467,2473,2477,2503]] : List (List ℕ)).flatten,?_⟩
  decide +kernel



set_option maxRecDepth 24000 in
lemma exceptions (t : ℕ) (ht : t ∈ ([1,2,3,4,5,6,7,8,854698,1034378,377230,597522] : List ℕ)) :
    ∃ k u : ℕ, IsFermiDiracPrime u ∧ 6*t+4=3^(2^k)+u := by
  let check := fun a : ℕ =>
    if a ≤ 60 then decide a.Prime
    else if a ≤ 2510 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
    else decide (a ≤ 2510^2 ∧ a.gcd (Nat.factorial 2510) = 1)
  have H : ∀ i ∈ ([1,2,3,4,5,6,7,8,854698,1034378,377230,597522] : List ℕ),
      ∃ z ∈ ([(0,7,0),(0,13,0),(0,19,0),(0,5,1),(0,31,0),(0,37,0),(0,43,0),(0,7,1),(3,5121631,0),(2,6206191,0),(0,2263381,0),(0,3585133,0)] : List (ℕ × ℕ × ℕ)),
        check z.2.1 = true ∧ 6*i+4=3^(2^z.1)+z.2.1^(2^z.2.2) := by
    unfold check
    decide +kernel
  obtain ⟨z,_,hc,he⟩ := H t ht
  exact ⟨_,_,⟨_,_,check_prime _ hc,rfl⟩,he⟩


theorem cover (t k b : ℕ) (ht : 0 < t) (hu : t < 1048576)
    (he : ¬ ∃ j u : ℕ, IsFermiDiracPrime u ∧ 6*t+4=3^(2^j)+u)
    (hk : (k,b) ∈ ([(1,557),(2,659),(3,977),(4,983)] : List (ℕ × ℕ))) : k ≤ ((range (b+1)).filter fun p : ℕ => p.Prime ∧ p%6=5 ∧
      2*p ≤ 6*t+4 ∧ Nat.Prime (6*t+4-p)).card := by
  obtain ⟨A,B,D,h⟩ := certificate
  let start := fun p : ℕ => ((6-p%6)*p+1)/6
  let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
    (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
  let C := D.foldr (fun p v => mask p ||| v) 0
  let orL := fun (A : List ℕ) (M : ℕ) => A.foldr (fun b v => (M <<< b) ||| v) 0
  let J := ((2^1048575-1) <<< 1 : ℕ)
  let Z := orL B 1 ||| (J ^^^ (C &&& J))
  let E : List ℕ := [1,2,3,4,5,6,7,8,854698,1034378,377230,597522]
  let L := A.filter (fun p => decide (p ≤ b))
  let M := fun p : ℕ => (Z >>> ((p+1)/6)) <<< (p/6+(p+1)/6)
  let T := L.foldr (fun p (v : ℕ × ℕ × ℕ × ℕ) =>
    let t := M p
    (t ||| v.1,(t &&& v.1) ||| v.2.1,(t &&& v.2.1) ||| v.2.2.1,
      (t &&& v.2.2.1) ||| v.2.2.2)) (0,0,0,0)
  let S := (if k=1 then T.1 else if k=2 then T.2.1 else
    if k=3 then T.2.2.1 else T.2.2.2) ||| orL E 1
  obtain ⟨hnd,ha,hb,hd,hdata⟩ := h
  have hs : J &&& S = J := hdata _ hk
  have hi : J.testBit t = true := by
    unfold J
    rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq]
    omega
  have hh := congrArg (fun w : ℕ => w.testBit t) hs
  change (J &&& S).testBit t = J.testBit t at hh
  unfold S at hh
  rw [Nat.testBit_and,hi,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at hh
  have hc := hh.resolve_right (fun h => he (exceptions _ (from_list E t h)))
  let R := L.filter (fun p => (M p).testBit t)
  have hr : k ≤ R.length := by
    obtain ⟨h1,h2,h3,h4⟩ := levels M t L
    have bnd : ∀ z ∈ ([(1,557),(2,659),(3,977),(4,983)] : List (ℕ × ℕ)), 1 ≤ z.1 ∧ z.1 ≤ 4 := by decide
    have hlim : 1 ≤ k ∧ k ≤ 4 := bnd _ hk
    split_ifs at hc
    · rw [show k=1 by omega]; exact h1.mp hc
    · rw [show k=2 by omega]; exact h2.mp hc
    · rw [show k=3 by omega]; exact h3.mp hc
    · rw [show k=4 by omega]; exact h4.mp hc
  rw [← List.toFinset_card_of_nodup (show R.Nodup from (hnd.filter _).filter _)] at hr
  refine hr.trans (card_le_card ?_)
  intro p hp
  obtain ⟨hm,hp'⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
  obtain ⟨hm,hle⟩ := List.mem_filter.mp hm
  have hbnd := of_decide_eq_true hle
  have hh' := List.all_eq_true.mp ha p hm
  rw [Bool.and_eq_true,decide_eq_true_eq] at hh'
  have hp5 := hh'.2
  unfold M at hp'
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight] at hp'
  let i := t-p/6
  have hb' : Z.testBit i = true := by
    rw [show i = t-(p/6+(p+1)/6)+(p+1)/6 by unfold i; omega]
    rw [Nat.add_comm]; exact hp'.2
  have hi' : i < 1048576 := by unfold i; omega
  have hgood : 0 < i ∧ (6*i-1).Prime := by
    unfold Z at hb'
    rw [Nat.testBit_or,Bool.or_eq_true] at hb'
    rcases hb' with hb'|hb'
    · have hx := List.all_eq_true.mp hb _ (from_list B i hb')
      rw [Bool.and_eq_true,decide_eq_true_eq] at hx
      exact ⟨hx.1,check_prime _ hx.2⟩
    rw [Nat.testBit_xor,Nat.testBit_and] at hb'
    have hg := (by decide : ∀ u v : Bool, (u ^^ (v && u)) = true →
      u=true ∧ v=false) _ _ hb'
    have hj := hg.1
    unfold J at hj
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hj
    exact ⟨hj.1,surviving_prime D i hi' hj.1 start hd hg.2⟩
  obtain ⟨hi0,hpr⟩ := hgood
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),check_prime _ hh'.1,hp5,?_,?_⟩
  · unfold i at *; omega
  rwa [show 6*t+4-p=6*i-1 by unfold i; omega]


/- Certify both parts of each obstruction: the input survives every
excluded shift, and fewer than k unordered pairs start below b. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem sharp (k b n : ℕ) (h : (k,b,n) ∈ ([(1,557,5526076),(2,659,5370766),(3,977,4358656),(4,983,4358656)] : List (ℕ × ℕ × ℕ))) :
    10 ≤ n ∧ n < 6291460 ∧ n%6=4 ∧ ¬ (∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t) ∧
    ((range b).filter fun p : ℕ => p.Prime ∧ p%6=5 ∧ 2*p ≤ n ∧ Nat.Prime (n-p)).card < k := by
  let ok := fun p : ℕ =>
    if p ≤ 60 then decide p.Prime
    else if p ≤ 2510 then decide (p.gcd (Nat.factorial 60) = 1)
    else decide (p.gcd (Nat.factorial 2510) = 1)
  have nec (p : ℕ) (hp : p.Prime) : ok p = true := by
    unfold ok
    split
    · exact decide_eq_true hp
    split <;> exact decide_eq_true (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one

  let L (b n : ℕ) := (List.range b).filter fun p =>
    decide (p%6=5) && ok p && ok (n-p)
  have data : ∀ z ∈ ([(1,557,5526076),(2,659,5370766),(3,977,4358656),(4,983,4358656)] : List (ℕ × ℕ × ℕ)),
      let n := z.2.2
      10 ≤ n ∧ n < 6291460 ∧ n%6=4 ∧
      (∀ j ∈ List.range 4, ok (n-3^(2^j)) ≠ true ∧
        ∃ u ∈ ([2086,2087,2316,2317,2349,2350] : List ℕ),
          u^2 < n-3^(2^j) ∧ n-3^(2^j) < (u+1)^2) ∧
      (L z.2.1 n).length < z.1 := by
    unfold L ok
    decide +kernel
  obtain ⟨hl,hu,h6,hj,hs⟩ := data _ h
  change n < 6291460 at hu
  refine ⟨hl,hu,h6,?_,?_⟩
  · rintro ⟨j,t,ht,he⟩
    have hlt : j < 4 := by
      by_contra! hge
      have hv : 3^(2^4) ≤ (3:ℕ)^(2^j) := Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by decide) hge)
      norm_num at hv
      omega
    obtain ⟨hnot,u,_,lo,hi⟩ := hj j (List.mem_range.mpr hlt)
    change ok (n-3^(2^j)) ≠ true at hnot
    change u^2 < n-3^(2^j) at lo
    change n-3^(2^j) < (u+1)^2 at hi
    rw [show n-3^(2^j)=t by omega] at hnot lo hi
    rcases cases_fd ht with hpr|⟨v,_,hev⟩
    · exact hnot (nec _ hpr)
    by_cases h : v ≤ u
    · have := Nat.pow_le_pow_left h 2
      omega
    have := Nat.pow_le_pow_left (show u+1 ≤ v by omega) 2
    omega
  · refine lt_of_le_of_lt ((card_le_card ?_).trans (L b n).toFinset_card_le) hs
    intro p hp
    obtain ⟨hp,ha,hr,_,hb⟩ := mem_filter.mp hp
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hp),
      by simp [hr,nec _ ha,nec _ hb]⟩)


theorem optimal (k b C : ℕ) (hk : (k,b) ∈ ([(1,557),(2,659),(3,977),(4,983)] : List (ℕ × ℕ))) :
    (∀ n : ℕ, 10 ≤ n → n < 6291460 → n%6=4 → ¬ (∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t) →
      k ≤ ((range (C+1)).filter fun p : ℕ => p.Prime ∧ p%6=5 ∧
      2*p ≤ n ∧ Nat.Prime (n-p)).card) ↔ b ≤ C := by
  constructor
  · intro h
    have data : ∀ z ∈ ([(1,557),(2,659),(3,977),(4,983)] : List (ℕ × ℕ)), ∃ n ∈ ([5526076,5370766,4358656] : List ℕ),
        (z.1,z.2,n) ∈ ([(1,557,5526076),(2,659,5370766),(3,977,4358656),(4,983,4358656)] : List (ℕ × ℕ × ℕ)) := by decide
    obtain ⟨n,_,hn⟩ := data _ hk
    obtain ⟨hl,hu,h6,hs,hlt⟩ := sharp k b n hn
    by_contra! hsmall
    apply (not_le.mpr hlt)
    refine (h n hl hu h6 hs).trans (card_le_card ?_)
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    have := mem_range.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp'⟩
  intro h n hl hu h6 hs
  let t := n/6
  have he : 6*t+4=n := by unfold t; omega
  have hc := cover t k b (by omega) (by omega) (by rwa [he]) hk
  rw [he] at hc
  refine hc.trans (card_le_card ?_)
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  have := mem_range.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp'⟩

lemma sq3 (a : ℕ) : a^2%3=0 ∨ a^2%3=1 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt a (by decide : 0 < 3)
  interval_cases a%3 <;> decide


/-- A lower bound at a selectable sieve depth. Count surviving
unordered splits of n after excluding small proper divisors. -/
def H1 : Prop :=
  ∀ n : ℕ, 6291460 ≤ n → n%6=4 → ¬ (∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t) →
    ∃ B K : ℕ, 3 ≤ B ∧ n ≤ 2*(B+1)^2 ∧ n < B*B+(K+1)*B ∧
    let S := fun z : ℕ => 1 < z ∧ ∀ d : ℕ, 2 ≤ d → d ∣ z → d=z ∨ B < d
    let C := (range n).filter (fun p => p%6=5 ∧ 2*p ≤ n ∧ S p ∧ S (n-p))
    let a := 6-(B+5)%6
    let c := 6-(B+1)%6
    let L := (K+6-a-c)/6
    L*(L+1)/2 < C.card

/-- The unconditional loss estimate at the same depth. -/
def H2 : Prop :=
  ∀ n B K : ℕ, n%6=4 → 3 ≤ B → n ≤ 2*(B+1)^2 → n < B*B+(K+1)*B →
    let S := fun z : ℕ => 1 < z ∧ ∀ d : ℕ, 2 ≤ d → d ∣ z → d=z ∨ B < d
    let C := (range n).filter (fun p => p%6=5 ∧ 2*p ≤ n ∧ S p ∧ S (n-p))
    let a := 6-(B+5)%6
    let c := 6-(B+1)%6
    let L := (K+6-a-c)/6
    let R := (range n).filter (fun p => p%6=5 ∧ 2*p ≤ n ∧ p.Prime ∧ (n-p).Prime)
    C.card ≤ R.card + L*(L+1)/2

lemma residues (u v : ℕ) (h : (u*v)%6=5) :
    (u%6=1 ∧ v%6=5) ∨ (u%6=5 ∧ v%6=1) := by
  have test : ∀ i ∈ List.range 6, ∀ j ∈ List.range 6, (i*j)%6=5 →
      (i=1 ∧ j=5) ∨ (i=5 ∧ j=1) := by decide
  rw [Nat.mul_mod] at h
  exact test _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega)) h

lemma split_bad (B q : ℕ)
    (hs : 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ B < d)
    (hq : ¬q.Prime) :
    ∃ u v : ℕ, B < u ∧ B < v ∧ u*v=q := by
  have hp := Nat.minFac_prime (by have := hs.1; omega : q ≠ 1)
  have h := (hs.2 _ hp.two_le (Nat.minFac_dvd _)).resolve_left (fun h => hq (h ▸ hp))
  exact ⟨q.minFac,q/q.minFac,h,h.trans_le (Nat.minFac_le_div (by have := hs.1; omega) hq),
    Nat.mul_div_cancel' (Nat.minFac_dvd _)⟩

/-- Every failed candidate is indexed by a point in an integer triangle.
The factors can be ordered by residue rather than by size, and the
triangle does not need any primality test. -/
theorem triangle : H2 := by
  intro n B K hn hB hhalf hK S C a c L R
  let T := (range (L+1)).sigma (fun i => range i)
  let F (z : Σ _ : ℕ, ℕ) := n - (B+a+6*(z.1-1-z.2)) * (B+c+6*z.2)
  have size : T.card = L*(L+1)/2 := by
    dsimp [T]
    rw [Finset.card_sigma]
    simp only [card_range]
    have h := Finset.sum_range_id_mul_two (L+1)
    rw [Nat.add_sub_cancel,mul_comm (L+1)] at h
    omega
  have sub : C ⊆ R ∪ T.image F := by
    intro p hp
    obtain ⟨hpn,h5,h2,hsp,hsq⟩ := mem_filter.mp hp
    have hpr : p.Prime := by
      by_contra h
      obtain ⟨u,v,hu,hv,hprod⟩ := split_bad B p hsp h
      have hle := Nat.mul_le_mul hu hv
      have := hsq.1
      have hd : p ≠ (B+1)^2 := by
        intro he
        have ht := sq3 (B+1)
        omega
      change (B+1)*(B+1) ≤ u*v at hle
      rw [← pow_two,hprod] at hle
      omega
    by_cases hq : (n-p).Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨hpn,h5,h2,hpr,hq⟩)
    apply mem_union_right
    obtain ⟨u,v,hu,hv,he⟩ := split_bad B (n-p) hsq hq
    obtain ⟨u,v,hu,hv,he,h1,h5'⟩ :
        ∃ u v : ℕ, B < u ∧ B < v ∧ u*v=n-p ∧ u%6=1 ∧ v%6=5 := by
      rcases residues u v (by omega) with h|h
      · exact ⟨u,v,hu,hv,he,h⟩
      · exact ⟨v,u,hv,hu,by rwa [mul_comm],h.2,h.1⟩
    have hsum : u+v ≤ 2*B+K := by
      by_contra! h
      have h1 : B*(2*B+K+1) ≤ B*(u+v) := Nat.mul_le_mul_left _ h
      have hprod : B*(u+v) ≤ u*v+B*B := by
        obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hu.le
        obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hv.le
        rw [hx,hy]
        nlinarith
      have hh : u*v ≤ n := by omega
      nlinarith only [h1,hprod,hh,hK]
    let i := (u-B-a)/6
    let j := (v-B-c)/6
    have eq1 : u=B+a+6*i := by dsimp [i,a]; omega
    have eq2 : v=B+c+6*j := by dsimp [j,c]; omega
    have lim : i+j+1 ≤ L := by unfold L; omega
    refine mem_image.mpr ⟨⟨i+j+1,j⟩,mem_sigma.mpr
      ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩,?_⟩
    change n - (B+a+6*(i+j+1-1-j)) * (B+c+6*j) = p
    rw [show i+j+1-1-j=i by omega,← eq1,← eq2,he]
    omega
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_image_le.trans size.le) _))


lemma recover (n p : ℕ) (hn : n%6=4) (hp : p.Prime) (h5 : p%6=5)
    (h2 : 2*p ≤ n) (hq : (n-p).Prime) : (∃ p q : ℕ, p.Prime ∧ p%3=2 ∧ q.Prime ∧ q%3=2 ∧ n=p+q) :=
  ⟨p,n-p,hp,by omega,hq,by omega,by omega⟩

theorem bounded (n : ℕ) (hl : 4 ≤ n) (hu : n < 6291460) (hn : n%6=4)
    (hs : ¬ (∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t)) : (∃ p q : ℕ, p.Prime ∧ p%3=2 ∧ q.Prime ∧ q%3=2 ∧ n=p+q) := by
  by_cases h : n=4
  · exact ⟨2,2,Nat.prime_two,rfl,Nat.prime_two,rfl,h⟩
  have H := (optimal 1 557 557 (by decide)).mpr le_rfl n (by omega) hu hn hs
  obtain ⟨p,hp⟩ := card_pos.mp H
  obtain ⟨_,hp,h5,h2,hq⟩ := mem_filter.mp hp
  exact recover n p hn hp h5 h2 hq

theorem main : H1 → H2 → OMA.R_oeis_a241927_R2.H1 := by
  intro h₁ h₂ n he hl hm hs
  rw [Nat.even_iff] at he
  have hn : n%6=4 := by omega
  by_cases hu : n < 6291460
  · exact bounded n hl hu hn hs
  obtain ⟨B,K,hB,hhalf,hK,hh⟩ := h₁ n (by omega) hn hs
  have h := h₂ n B K hn hB hhalf hK
  dsimp only at h hh
  have hr := Nat.lt_of_lt_of_le hh h
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_lt_add_left hr)
  obtain ⟨_,h5,h2,hp,hq⟩ := mem_filter.mp hp
  exact recover n p hn hp h5 h2 hq

theorem sufficient : H1 → OMA.R_oeis_a241927_R2.H1 := fun h => main h triangle

/-- At full square-root depth the loss triangle is empty. Thus allowing
a choice of sieve depth preserves every genuine solution. -/
theorem necessary (h : OMA.R_oeis_a241927_R2.H1) : H1 := by
  intro n hl hn hs
  obtain ⟨p,q,hp,hp3,hq,hq3,he⟩ := h n (Nat.even_iff.mpr (by omega)) (by omega) (by omega) hs
  obtain ⟨p,q,hp,hp3,hq,he,hpq⟩ :
      ∃ p q : ℕ, p.Prime ∧ p%3=2 ∧ q.Prime ∧ n=p+q ∧ p ≤ q := by
    rcases le_total p q with hle|hle
    · exact ⟨p,q,hp,hp3,hq,he,hle⟩
    · exact ⟨q,p,hq,hq3,hp,by omega,hle⟩
  have h5 : p%6=5 := by
    rcases hp.eq_two_or_odd with h|h
    · rcases hq.eq_two_or_odd with hh|hh <;> omega
    omega
  let B := n.sqrt
  have hB : 3 ≤ B := Nat.le_sqrt.mpr (by omega)
  have hub : n < (B+1)*(B+1) := Nat.lt_succ_sqrt n
  refine ⟨B,2,hB,by nlinarith,by nlinarith,?_⟩
  have good (u : ℕ) (hp : u.Prime) : 1 < u ∧ ∀ d : ℕ, 2 ≤ d → d ∣ u → d=u ∨ B<d := by
    refine ⟨hp.one_lt,?_⟩
    intro d hd hdv
    exact Or.inl ((Nat.dvd_prime hp).mp hdv |>.resolve_left (by omega))
  have empty : (2+6-(6-(B+5)%6)-(6-(B+1)%6))/6 = 0 := by omega
  dsimp only
  rw [empty,zero_mul,Nat.zero_div,card_pos]
  have := hq.two_le
  refine ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),h5,by omega,good p hp,?_⟩⟩
  rw [show n-p=q by omega]
  exact good q hq

theorem exact_reduction : OMA.R_oeis_a241927_R2.H1 ↔ H1 :=
  ⟨necessary,sufficient⟩

end OMA.R_oeis_a241927_R2_H1_R1
