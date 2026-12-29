import OMAReductions.R_arxiv_1801_04770_R2

/-!
# Descent to the common odd Chebyshev index

Source: https://arxiv.org/abs/1801.04770, Conjecture 32
Credit: @para1lel

Suppose two odd indices give shifted values a^e and b^e. Let g = gcd(a,b).
The least positive odd index where the shifted value is divisible by g^e
divides both original indices. Its shifted value is exactly g^e. Composing
Chebyshev polynomials then replaces the common parameter s²−1 by g^e−1.

For g ≥ 3 the first index 1 now gives an allowed base in the original
problem. Only one additional odd index can cause a collision. We prove
that the corresponding ratio t of bases has to exceed g².
For g = 2 both indices are needed. A modular sieve forces each of them
to be congruent to 1 or −1 modulo a large explicit modulus. The three
certificates use only the Chebyshev recurrence and finite power tables.
The converse at the end shows these two remaining problems are exact.
-/

namespace OMA.R_arxiv_1801_04770_R2_H1_R1

open Polynomial Polynomial.Chebyshev

lemma twice (x a b : ℤ) :
    2 * (T ℤ a).eval x * (T ℤ b).eval x =
      (T ℤ (a+b)).eval x + (T ℤ (a-b)).eval x := by
  simpa using congrArg (Polynomial.eval x) (T_mul_T ℤ a b)

set_option maxHeartbeats 750000 in
/-- Reflect the index across b. The square identity supplies the mixed
congruence without assuming d is squarefree. -/
lemma reflect {x d a b : ℤ} (ha : d ∣ (T ℤ a).eval x + 1)
    (hb : d ∣ (T ℤ b).eval x + 1) : d ∣ (T ℤ (a-2*b)).eval x + 1 := by
  let f (j : ℤ) := (T ℤ j).eval x
  have aa : 2*f a*f a = f (a+a) + 1 := by simpa [f] using twice x a a
  have bb : 2*f b*f b = f (b+b) + 1 := by simpa [f] using twice x b b
  have ab : 2*f a*f b = f (a+b) + f (a-b) := twice x a b
  have ba : 2*f (a+b)*f (a-b) = f (a+a) + f (b+b) := by
    have h := twice x (a+b) (a-b)
    rw [show a+b+(a-b) = a+a by ring, show a+b-(a-b) = b+b by ring] at h
    exact h
  have norm : (f (a-b) - f a*f b)^2 =
      ((f a+1)*(f a-1))*((f b+1)*(f b-1)) := by
    linarith only [aa,bb,ba,congrArg (f (a-b) * ·) ab]
  have cross : d ∣ f (a-b) - f a*f b := by
    apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [norm,sq d]
    exact mul_dvd_mul (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  have ma : f a ≡ -1 [ZMOD d] :=
    (Int.modEq_iff_dvd.mpr (show d ∣ f a - -1 by simpa [f] using ha)).symm
  have mb : f b ≡ -1 [ZMOD d] :=
    (Int.modEq_iff_dvd.mpr (show d ∣ f b - -1 by simpa [f] using hb)).symm
  have mc : f (a-b) ≡ 1 [ZMOD d] := by
    simpa using (Int.modEq_iff_dvd.mpr cross).symm.trans (ma.mul mb)
  have r : 2*f (a-b)*f b = f a + f (a-2*b) := by
    have h := twice x (a-b) b
    rw [sub_add_cancel, show a-b-b = a-2*b by ring] at h
    exact h
  have h := (((Int.ModEq.refl (n:=d) 2).mul mc).mul mb).sub ma
  rw [r, add_sub_cancel_left] at h
  norm_num at h
  simpa [f] using Int.modEq_iff_dvd.mp h.symm

/-- Minimality forces divisibility, by taking the absolute value of
a reflected odd index strictly below the original one. -/
lemma index_dvd {x d : ℤ} {r : ℕ}
    (hr : Odd r) (dr : d ∣ (T ℤ r).eval x + 1)
    (minimal : ∀ j : ℕ, Odd j → d ∣ (T ℤ j).eval x + 1 → r ≤ j)
    (i : ℕ) (hi : Odd i) (di : d ∣ (T ℤ i).eval x + 1) : r ∣ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases (minimal i hi di).eq_or_lt with e | lt
    · exact e ▸ dvd_refl _
    have hp := Nat.odd_iff.mp hr
    have ht := Nat.odd_iff.mp hi
    have h₀ := reflect di dr
    let t := ((i:ℤ)-2*r).natAbs
    have h₁ : d ∣ (T ℤ t).eval x + 1 := by
      rcases Int.natAbs_eq ((i:ℤ)-2*r) with e | e
      · rwa [e] at h₀
      · rwa [e,T_neg] at h₀
    have h₂ : Odd t := by rw [Nat.odd_iff]; dsimp [t]; omega
    have h₃ : t < i := by dsimp [t]; omega
    have h₄ := ih t h₃ h₂ h₁
    apply Int.ofNat_dvd.mp
    have h₅ : (r:ℤ) ∣ (i:ℤ)-2*r := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h₄)
    exact (dvd_sub_left (dvd_mul_left (r:ℤ) 2)).mp h₅

lemma trace_positive (x : ℤ) (hx : 1 ≤ x) (i : ℕ) :
    1 ≤ (T ℤ i).eval x ∧ (T ℤ i).eval x ≤ (T ℤ ((i:ℤ)+1)).eval x := by
  induction i with
  | zero => simpa
  | succ i ih =>
    push_cast
    rw [show (i:ℤ)+1+1 = i+2 by ring, T_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    exact ⟨ih.1.trans ih.2, by nlinarith only [hx,ih.1,ih.2]⟩

set_option maxHeartbeats 800000 in
/-- One step of the odd-index recurrence, retaining congruences at
both x = -1 and x = 1 for x = D-1. -/
lemma quotient_step (D j : ℤ)
    (h₁ : ∃ G k r : ℤ, (T ℤ (j-2)).eval (D-1)+1 = D*G ∧
      G = (j-2)^2 + 4*D*k ∧ G = 1 + 4*(D-1)*(D-2)*r)
    (h₂ : ∃ G k r : ℤ, (T ℤ j).eval (D-1)+1 = D*G ∧
      G = j^2 + 4*D*k ∧ G = 1 + 4*(D-1)*(D-2)*r) :
    ∃ G k r : ℤ, (T ℤ (j+2)).eval (D-1)+1 = D*G ∧
      G = (j+2)^2 + 4*D*k ∧ G = 1 + 4*(D-1)*(D-2)*r := by
  obtain ⟨F,l,s,hf,fl,fs⟩ := h₁
  obtain ⟨G,k,r,hg,gk,gr⟩ := h₂
  refine ⟨2*G-F+4*(D-2)*(D*G-1),2*k-l+(D-2)*G-1,
    2*r-s+1+4*D*(D-2)*r,?_,?_,?_⟩
  · have recu := twice (D-1) j 2
    rw [T_two] at recu
    simp only [eval_sub,eval_mul,eval_ofNat,eval_pow,eval_X,eval_one] at recu
    linear_combination -recu + (2*(2*(D-1)^2-1))*hg - hf
  · linear_combination 2*gk - fl
  · linear_combination (2+4*(D-2)*D)*gr - fs

lemma quotient (D : ℤ) {j : ℕ} (hj : Odd j) :
    ∃ G k r : ℤ, (T ℤ j).eval (D-1)+1 = D*G ∧
      G = (j:ℤ)^2 + 4*D*k ∧ G = 1 + 4*(D-1)*(D-2)*r := by
  let P (n : ℤ) := ∃ G k r : ℤ, (T ℤ n).eval (D-1)+1 = D*G ∧
    G = n^2 + 4*D*k ∧ G = 1 + 4*(D-1)*(D-2)*r
  have step (k : ℕ) : P (2*(k:ℤ)-1) ∧ P (2*(k:ℤ)+1) := by
    induction k with
    | zero =>
      constructor <;> refine ⟨1,0,0,?_,?_,?_⟩ <;> simp
    | succ k ih =>
      push_cast
      rw [show 2*((k:ℤ)+1)-1 = 2*k+1 by ring, show 2*((k:ℤ)+1)+1 = 2*k+1+2 by ring]
      exact ⟨ih.2,quotient_step D _ (by
        rw [show 2*(k:ℤ)+1-2 = 2*k-1 by ring]
        exact ih.1) ih.2⟩
  change P (j:ℤ)
  obtain ⟨k,rfl⟩ := hj
  push_cast
  exact (step k).2

lemma reindex (x : ℤ) {r i : ℕ} (hi : Odd i) (ri : r ∣ i) :
    (T ℤ r).eval x + 1 ∣ (T ℤ i).eval x + 1 ∧
    ∃ k : ℕ, Odd k ∧ (T ℤ k).eval ((T ℤ r).eval x) = (T ℤ i).eval x := by
  obtain ⟨k,rfl⟩ := ri
  have hk := (Nat.odd_mul.mp hi).2
  have e : (T ℤ (↑(r*k) : ℤ)).eval x = (T ℤ k).eval ((T ℤ r).eval x) := by
    rw [Nat.cast_mul,mul_comm,T_mul,eval_comp]
  refine ⟨?_,k,hk,e.symm⟩
  obtain ⟨G,_,_,h,_,_⟩ := quotient ((T ℤ r).eval x + 1) hk
  rw [add_sub_cancel_right] at h
  exact ⟨G,by rw [e,h]⟩

lemma divisors_identify {D g a b e : ℕ} (hg : 0 < g) (h : g = a.gcd b)
    (lo : g^e ∣ D) (l : D ∣ a^e) (r : D ∣ b^e) : D = g^e := by
  have co : (a/g).Coprime (b/g) := by
    subst g
    exact Nat.coprime_div_gcd_div_gcd hg
  have ca : g * (a/g) = a := Nat.mul_div_cancel' (h.symm ▸ Nat.gcd_dvd_left a b)
  have cb : g * (b/g) = b := Nat.mul_div_cancel' (h.symm ▸ Nat.gcd_dvd_right a b)
  have l' : D ∣ (g*(a/g))^e := by rw [ca];exact l
  have r' : D ∣ (g*(b/g))^e := by rw [cb];exact r
  have both := Nat.dvd_gcd l' r'
  rw [mul_pow,mul_pow,Nat.gcd_mul_left,(co.pow e e).gcd_eq_one,mul_one] at both
  exact Nat.dvd_antisymm both lo

/-- For odd indices giving two powers, their common base descends to a
shifted Chebyshev value. The new parameter is determined by gcd alone. -/
lemma reduce_parameter {x : ℤ} (hx : 1 ≤ x) {a b i j e g : ℕ}
    (hg : 0 < g) (hgcd : g = a.gcd b) (hi : Odd i) (hj : Odd j)
    (ha : (T ℤ i).eval x + 1 = (a:ℤ)^e)
    (hb : (T ℤ j).eval x + 1 = (b:ℤ)^e) :
    (∃ u : ℕ, Odd u ∧ (T ℤ u).eval ((g:ℤ)^e-1) + 1 = (a:ℤ)^e) ∧
    (∃ v : ℕ, Odd v ∧ (T ℤ v).eval ((g:ℤ)^e-1) + 1 = (b:ℤ)^e) := by
  classical
  have da : (g:ℤ)^e ∣ (T ℤ i).eval x + 1 := by
    rw [ha]
    exact_mod_cast pow_dvd_pow_of_dvd (show g ∣ a by rw [hgcd]; exact Nat.gcd_dvd_left ..) e
  have db : (g:ℤ)^e ∣ (T ℤ j).eval x + 1 := by
    rw [hb]
    exact_mod_cast pow_dvd_pow_of_dvd (show g ∣ b by rw [hgcd]; exact Nat.gcd_dvd_right ..) e
  have ex : ∃ r : ℕ, Odd r ∧ (g:ℤ)^e ∣ (T ℤ r).eval x + 1 := ⟨i,hi,da⟩
  let r := Nat.find ex
  have hr : Odd r ∧ (g:ℤ)^e ∣ (T ℤ r).eval x + 1 := Nat.find_spec ex
  have small (k : ℕ) (o : Odd k) (d : (g:ℤ)^e ∣ (T ℤ k).eval x + 1) : r ≤ k :=
    Nat.find_min' ex ⟨o,d⟩
  obtain ⟨l,u,ou,eu⟩ := reindex x hi (index_dvd hr.1 hr.2 small i hi da)
  obtain ⟨w,v,ov,ev⟩ := reindex x hj (index_dvd hr.1 hr.2 small j hj db)
  rw [ha] at l
  rw [hb] at w
  let D := ((T ℤ r).eval x + 1).toNat
  have d : (D:ℤ) = (T ℤ r).eval x + 1 :=
    Int.toNat_of_nonneg (by linarith only [(trace_positive x hx r).1])
  have dl : (g:ℤ)^e ∣ (D:ℤ) := d.symm ▸ hr.2
  rw [← d] at l w
  have eg := divisors_identify (D:=D) (e:=e) hg hgcd
    (by exact_mod_cast dl) (by exact_mod_cast l) (by exact_mod_cast w)
  rw [eg,Nat.cast_pow] at d
  have z : (g:ℤ)^e - 1 = (T ℤ r).eval x := by omega
  exact ⟨⟨u,ou,by rw [z,eu,ha]⟩,⟨v,ov,by rw [z,ev,hb]⟩⟩

set_option maxHeartbeats 1100000 in
/-- Lift the surviving residues from m to n. A row (p,t,k) certifies a
period t modulo p and a necessary condition on e-th powers. The checks
do not rely on p being prime or on any unproved order computation. -/
lemma lift_residues (e i a m n : ℕ) (A B : List ℕ) (rows : List (ℕ × ℕ × ℕ))
    (h : (T ℤ i).eval ((2:ℤ)^e-1) + 1 = (a:ℤ)^e) (old : i%m ∈ A)
    (check :
      let c (p t : ℕ) := Nat.rec (motive:=fun _ => ℤ × ℤ)
        (1%(p:ℤ), ((2:ℤ)^e-1)%p)
        (fun _ z => (z.2, (2*((2:ℤ)^e-1)*z.2-z.1)%p)) t
      0 < m ∧ 0 < n ∧ m ∣ n ∧
      (∀ z ∈ rows, 0 < z.1 ∧ z.2.1 ∣ n ∧ c z.1 z.2.1 = c z.1 0 ∧
        ∀ b : Fin z.1, (b.val^e%z.1)^z.2.2%z.1 ≤ 1) ∧
      (∀ b ∈ A, ∀ j : Fin (n/m), let r := b+m*j.val
        r ∈ B ∨ ∃ z ∈ rows,
          1 < ((((c z.1 (r%z.2.1)).1+1)%z.1)^z.2.2)%(z.1:ℤ))) :
    i%n ∈ B := by
  let D := (2:ℤ)^e-1
  let c (p t : ℕ) := Nat.rec (motive:=fun _ => ℤ × ℤ)
    (1%(p:ℤ), D%p) (fun _ z => (z.2, (2*D*z.2-z.1)%p)) t
  obtain ⟨hm,hn,mn,cert,steps⟩ := check
  have evals (p j : ℕ) : c p j =
      ((T ℤ j).eval D % p, (T ℤ ((j:ℤ)+1)).eval D % p) := by
    induction j with
    | zero => simp [c]
    | succ j ih =>
      change ((c p j).2, (2*D*(c p j).2-(c p j).1)%p) = _
      rw [ih,Nat.cast_succ,show (j:ℤ)+1+1 = j+2 by ring,T_add_two]
      simp only [eval_sub,eval_mul,eval_ofNat,eval_X,Prod.mk.injEq,true_and]
      exact (((Int.ModEq.refl (n:=(p:ℤ)) (2*D)).mul (Int.mod_modEq _ _)).sub
        (Int.mod_modEq _ _))
  have rlt : (i%n)/m < n/m := (Nat.div_lt_iff_lt_mul hm).mpr
    (by rw [mul_comm, Nat.mul_div_cancel' mn]; exact Nat.mod_lt _ hn)
  have tr : i%m + m*((i%n)/m) = i%n := by
    rw [← Nat.mod_mod_of_dvd i mn, Nat.mod_add_div]
  have step := steps (i%m) old ⟨(i%n)/m,rlt⟩
  dsimp only at step
  rw [tr] at step
  rcases step with good | ⟨⟨p,t,k⟩,mem,bad⟩
  · exact good
  obtain ⟨hp,tn,per,power⟩ := cert _ mem
  change c p t = c p 0 at per
  change 1 < (((c p ((i%n)%t)).1+1)%p)^k%(p:ℤ) at bad
  have shift (j : ℕ) : c p (t+j) = c p j := by
    induction j with
    | zero => exact per
    | succ j ih =>
      rw [← Nat.add_assoc]
      change ((c p (t+j)).2,(2*D*(c p (t+j)).2-(c p (t+j)).1)%p) =
        ((c p j).2,(2*D*(c p j).2-(c p j).1)%p)
      rw [ih]
  have period (l : ℕ) : c p (i%t+t*l) = c p (i%t) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [show i%t+t*l.succ = t+(i%t+t*l) by rw [Nat.mul_succ];omega,shift,ih]
  have pi := period (i/t)
  rw [Nat.mod_add_div] at pi
  rw [Nat.mod_mod_of_dvd i tn,← pi,evals] at bad
  change (T ℤ i).eval D + 1 = (a:ℤ)^e at h
  dsimp only at bad
  rw [Int.emod_add_emod,h] at bad
  have pw : (((a%p)^e%p)^k%p) ≤ 1 := power ⟨a%p,Nat.mod_lt _ hp⟩
  zify at pw
  have modpow : ((a:ℤ)%p)^e%p = (a:ℤ)^e%p := (Int.mod_modEq _ _).pow _
  rw [modpow] at pw
  exact False.elim (bad.not_ge pw)

set_option maxHeartbeats 750000 in
lemma filters {e g t i : ℕ} (he : 2 ≤ e) (hg : 2 ≤ g) (ht : 1 < t)
    (hi : Odd i) (h : (T ℤ i).eval ((g:ℤ)^e-1)+1 = ((g*t:ℕ):ℤ)^e) :
    1 < i ∧ g^2 < t ∧ Odd t ∧
      4*(g:ℤ)^e ∣ (t:ℤ)^e - (i:ℤ)^2 ∧
      4*((g:ℤ)^e-1)*((g:ℤ)^e-2) ∣ (t:ℤ)^e - 1 := by
  let D := (g:ℤ)^e
  have hd : 4 ≤ D := by
    have a : 2^2 ≤ (g:ℕ)^2 := Nat.pow_le_pow_left hg _
    have b : 4 ≤ g^e := a.trans (Nat.pow_le_pow_right (by omega) he)
    dsimp [D]
    exact_mod_cast b
  have hp : 0 < D := by omega
  have p : 1 < (t:ℤ)^e := by exact_mod_cast one_lt_pow₀ ht (show e ≠ 0 by omega)
  rw [Nat.cast_mul,mul_pow] at h
  obtain ⟨G,k,r,w,gk,gr⟩ := quotient D hi
  have tG : (t:ℤ)^e = G := mul_left_cancel₀ hp.ne' (h.symm.trans w)
  rw [← tG] at gk gr
  have pr : 0 < r := by
    by_contra! bad
    have : 0 < 4*(D-1)*(D-2) := by
      have a : 0 < D-1 := by omega
      have b : 0 < D-2 := by omega
      positivity
    linarith only [gr,p,mul_nonpos_of_nonneg_of_nonpos this.le bad]
  have gt : D^2 < (t:ℤ)^e := by
    have l : 1 ≤ r := pr
    have a : 0 < D-1 := by omega
    have b : 0 < D-2 := by omega
    nlinarith only [hd,gr,mul_le_mul_of_nonneg_left l (show 0 ≤ 4*(D-1)*(D-2) by positivity)]
  have tg : g^2 < t := by
    by_contra! bad
    have q := Nat.pow_le_pow_left bad e
    rw [← pow_mul, mul_comm 2 e, pow_mul] at q
    exact gt.not_ge (by dsimp [D]; exact_mod_cast q)
  refine ⟨?_,tg,?_,⟨k,sub_eq_iff_eq_add'.mpr gk⟩,⟨r,?_⟩⟩
  · by_contra! bad
    have : i = 1 := by have := Nat.odd_iff.mp hi; omega
    subst i
    have e₁ : D = D*(t:ℤ)^e := by simpa [D] using h
    exact (mul_lt_mul_of_pos_left p hp).ne (by simpa using e₁)
  · apply (Nat.odd_pow_iff (show e ≠ 0 by omega)).mp
    rw [Nat.odd_iff]
    have q : (t:ℤ)^e = 1+4*((D-1)*(D-2)*r) := by rw [gr];ring
    rw [← Nat.cast_pow] at q
    omega
  · exact sub_eq_iff_eq_add'.mpr gr

lemma coprime_indices {e i j a b : ℕ} (he : 2 ≤ e)
    (g : 2 = a.gcd b) (hi : Odd i) (hj : Odd j)
    (ha : (T ℤ i).eval ((2:ℤ)^e-1)+1 = (a:ℤ)^e)
    (hb : (T ℤ j).eval ((2:ℤ)^e-1)+1 = (b:ℤ)^e) :
    i.Coprime j := by
  let c := i.gcd j
  let x := (2:ℤ)^e-1
  have hx : 2 ≤ x := by
    have : (2:ℤ)^2 ≤ 2^e := pow_le_pow_right₀ (by decide) he
    dsimp [x]
    norm_num at this
    omega
  have ip : 0 < i := by have := Nat.odd_iff.mp hi; omega
  have cp : 0 < c := Nat.gcd_pos_of_pos_left _ ip
  by_contra bad
  change c ≠ 1 at bad
  obtain ⟨l,_⟩ := reindex x hi (Nat.gcd_dvd_left i j)
  obtain ⟨r,_⟩ := reindex x hj (Nat.gcd_dvd_right i j)
  change (T ℤ c).eval x + 1 ∣ (T ℤ i).eval x + 1 at l
  change (T ℤ c).eval x + 1 ∣ (T ℤ j).eval x + 1 at r
  change (T ℤ i).eval x + 1 = _ at ha
  change (T ℤ j).eval x + 1 = _ at hb
  rw [ha] at l
  rw [hb] at r
  have lower : x < (T ℤ c).eval x := by
    obtain ⟨n,hn⟩ : ∃ n : ℕ, c=n+2 := ⟨c-2,by omega⟩
    rw [hn,Nat.cast_add,Nat.cast_ofNat,T_add_two]
    simp only [eval_sub,eval_mul,eval_ofNat,eval_X]
    obtain ⟨z,w⟩ := trace_positive x (by omega) n
    nlinarith only [z,w,hx]
  let D := ((T ℤ c).eval x + 1).toNat
  have d : (D:ℤ) = (T ℤ c).eval x + 1 := Int.toNat_of_nonneg (by omega)
  rw [← d] at l r
  have gd : D ∣ a^e := by exact_mod_cast l
  have ge : D ∣ b^e := by exact_mod_cast r
  have hc : (a/2).Coprime (b/2) := by
    have hh : 0 < a.gcd b := by omega
    simpa only [← g] using Nat.coprime_div_gcd_div_gcd hh
  have h₁ : D ∣ (2*(a/2))^e := by
    rw [Nat.mul_div_cancel' (show 2 ∣ a by rw [g]; exact Nat.gcd_dvd_left ..)]
    exact gd
  have h₂ : D ∣ (2*(b/2))^e := by
    rw [Nat.mul_div_cancel' (show 2 ∣ b by rw [g]; exact Nat.gcd_dvd_right ..)]
    exact ge
  have both := Nat.dvd_gcd h₁ h₂
  rw [mul_pow,mul_pow,Nat.gcd_mul_left,(hc.pow e e).gcd_eq_one,mul_one] at both
  have ub : (D:ℤ) ≤ 2^e := by exact_mod_cast Nat.le_of_dvd (by positivity) both
  rw [d] at ub
  dsimp [x] at lower ub
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma index_8 {i a : ℕ} (o : Odd i)
    (h : (T ℤ i).eval ((2:ℤ)^8-1)+1 = (a:ℤ)^8) :
    i%864864 ∈ [1,864863] := by
  have s0 : i%2 ∈ [1] := by simp [Nat.odd_iff.mp o]
  have s1 := lift_residues 8 i a 2 22 [1] [1, 21]
    [(241, 11, 30)] h s0 (by decide +kernel)
  have s2 := lift_residues 8 i a 22 176 [1, 21] [1, 67, 109, 175]
    [(353, 176, 44)] h s1 (by decide +kernel)
  have s3 := lift_residues 8 i a 176 352 [1, 67, 109, 175] [1, 175, 177, 351]
    [(2113, 352, 264)] h s2 (by decide +kernel)
  have s4 := lift_residues 8 i a 352 2464 [1, 175, 177, 351] [1, 2463]
    [(449, 224, 56), (13, 14, 3)] h s3 (by decide +kernel)
  have s5 := lift_residues 8 i a 2464 7392 [1, 2463] [1, 7391]
    [(181, 12, 45), (673, 336, 84)] h s4 (by decide +kernel)
  have s6 := lift_residues 8 i a 7392 22176 [1, 7391] [1, 22175]
    [(577, 72, 72)] h s5 (by decide +kernel)
  have s7 := lift_residues 8 i a 22176 66528 [1, 22175] [1, 66527]
    [(593, 297, 74)] h s6 (by decide +kernel)
  exact lift_residues 8 i a 66528 864864 [1, 66527] [1, 864863]
    [(233, 39, 29), (389, 78, 97), (2341, 468, 585)] h s7 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma index_10 {i a : ℕ} (o : Odd i)
    (h : (T ℤ i).eval ((2:ℤ)^10-1)+1 = (a:ℤ)^10) :
    i%72072000 ∈ [1,72071999] := by
  have s0 : i%2 ∈ [1] := by simp [Nat.odd_iff.mp o]
  have s1 := lift_residues 10 i a 2 24 [1] [1, 23]
    [(241, 24, 24)] h s0 (by decide +kernel)
  have s2 := lift_residues 10 i a 24 120 [1, 23] [1, 119]
    [(61, 60, 6)] h s1 (by decide +kernel)
  have s3 := lift_residues 10 i a 120 1560 [1, 119] [1, 1559]
    [(131, 130, 13)] h s2 (by decide +kernel)
  have s4 := lift_residues 10 i a 1560 4680 [1, 1559] [1, 4679]
    [(71, 36, 7)] h s3 (by decide +kernel)
  have s5 := lift_residues 10 i a 4680 32760 [1, 4679] [1, 32759]
    [(251, 252, 25)] h s4 (by decide +kernel)
  have s6 := lift_residues 10 i a 32760 360360 [1, 32759] [1, 360359]
    [(1231, 154, 123)] h s5 (by decide +kernel)
  have s7 := lift_residues 10 i a 360360 1801800 [1, 360359] [1, 1801799]
    [(401, 100, 40)] h s6 (by decide +kernel)
  have s8 := lift_residues 10 i a 1801800 9009000 [1, 1801799] [1, 9008999]
    [(751, 375, 75)] h s7 (by decide +kernel)
  have s9 := lift_residues 10 i a 9009000 36036000 [1, 9008999] [1, 36035999]
    [(1151, 96, 115)] h s8 (by decide +kernel)
  exact lift_residues 10 i a 36036000 72072000 [1, 36035999] [1, 72071999]
    [(641, 64, 64)] h s9 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma index_12 {i a : ℕ} (o : Odd i)
    (h : (T ℤ i).eval ((2:ℤ)^12-1)+1 = (a:ℤ)^12) :
    i%1058400 ∈ [1,1058399] := by
  have s0 : i%2 ∈ [1] := by simp [Nat.odd_iff.mp o]
  have s1 := lift_residues 12 i a 2 24 [1] [1, 23]
    [(337, 24, 28)] h s0 (by decide +kernel)
  have s2 := lift_residues 12 i a 24 72 [1, 23] [1, 71]
    [(73, 18, 6)] h s1 (by decide +kernel)
  have s3 := lift_residues 12 i a 72 504 [1, 71] [1, 503]
    [(127, 63, 21)] h s2 (by decide +kernel)
  have s4 := lift_residues 12 i a 504 3528 [1, 503] [1, 3527]
    [(97, 49, 8)] h s3 (by decide +kernel)
  have s5 := lift_residues 12 i a 3528 7056 [1, 3527] [1, 7055]
    [(223, 112, 37)] h s4 (by decide +kernel)
  have s6 := lift_residues 12 i a 7056 14112 [1, 7055] [1, 14111]
    [(257, 32, 64)] h s5 (by decide +kernel)
  have s7 := lift_residues 12 i a 14112 42336 [1, 14111] [1, 42335]
    [(757, 756, 63)] h s6 (by decide +kernel)
  have s8 := lift_residues 12 i a 42336 211680 [1, 42335] [1, 211679]
    [(541, 540, 45)] h s7 (by decide +kernel)
  exact lift_residues 12 i a 211680 1058400 [1, 211679] [1, 1058399]
    [(601, 100, 50)] h s8 (by decide +kernel)

/-- For g ≥ 3 only one further odd index has to be tested. -/
def H1 : Prop :=
  ∀ g t e i : ℕ, 3 ≤ g → (e = 8 ∨ e = 10 ∨ e = 12) →
    1 < i → Odd i → g^2 < t → Odd t →
    4*(g:ℤ)^e ∣ (t:ℤ)^e - (i:ℤ)^2 →
    4*((g:ℤ)^e-1)*((g:ℤ)^e-2) ∣ (t:ℤ)^e - 1 →
    (Polynomial.Chebyshev.T ℤ i).eval ((g:ℤ)^e-1)+1 ≠ ((g*t:ℕ):ℤ)^e

/-- A common base of two is outside the original domain. Here the
two indices are coprime, as are the two normalized bases. -/
def H2 : Prop :=
  ∀ e i j t u : ℕ, (e = 8 ∨ e = 10 ∨ e = 12) →
    let M : ℕ := if e=8 then 864864 else if e=10 then 72072000 else 1058400
    M-1 ≤ i → M-1 ≤ j → i%M ∈ [1,M-1] → j%M ∈ [1,M-1] →
    Odd i → Odd j → i.Coprime j → 4 < t → 4 < u → Odd t → Odd u → t.Coprime u →
    4*(2:ℤ)^e ∣ (t:ℤ)^e - (i:ℤ)^2 →
    4*(2:ℤ)^e ∣ (u:ℤ)^e - (j:ℤ)^2 →
    4*((2:ℤ)^e-1)*((2:ℤ)^e-2) ∣ (t:ℤ)^e - 1 →
    4*((2:ℤ)^e-1)*((2:ℤ)^e-2) ∣ (u:ℤ)^e - 1 →
    (Polynomial.Chebyshev.T ℤ i).eval ((2:ℤ)^e-1)+1 = ((2*t:ℕ):ℤ)^e →
    (Polynomial.Chebyshev.T ℤ j).eval ((2:ℤ)^e-1)+1 = ((2*u:ℕ):ℤ)^e → t = u

lemma normalized (h₁ : H1) (h₂ : H2) (g t u e i j : ℕ)
    (hg : 2 ≤ g) (he : e = 8 ∨ e = 10 ∨ e = 12)
    (ha : 2 < g*t) (hb : 2 < g*u) (hc : g = (g*t).gcd (g*u)) (hi : Odd i) (hj : Odd j)
    (a : (T ℤ i).eval ((g:ℤ)^e-1)+1 = ((g*t:ℕ):ℤ)^e)
    (b : (T ℤ j).eval ((g:ℤ)^e-1)+1 = ((g*u:ℕ):ℤ)^e) : g*t = g*u := by
  by_cases gs : g = 2
  · subst g
    have cp : t.Coprime u := by
      rw [Nat.gcd_mul_left] at hc
      change t.gcd u = 1
      omega
    have ci := coprime_indices (by omega : 2 ≤ e) hc hi hj a b
    obtain ⟨li,lt,ot,di,dt⟩ := filters (by omega : 2 ≤ e) hg (by omega : 1 < t) hi a
    obtain ⟨lj,lu,ou,dj,du⟩ := filters (by omega : 2 ≤ e) hg (by omega : 1 < u) hj b
    let M : ℕ := if e=8 then 864864 else if e=10 then 72072000 else 1058400
    have row (v s : ℕ) (hv : Odd v) (lv : 1 < v)
        (h : (T ℤ v).eval ((2:ℤ)^e-1)+1 = (s:ℤ)^e) :
        M-1 ≤ v ∧ v%M ∈ [1,M-1] := by
      have key : v%M ∈ [1,M-1] := by
        dsimp [M]
        rcases he with rfl|rfl|rfl
        · exact index_8 hv h
        · exact index_10 hv h
        · exact index_12 hv h
      refine ⟨?_,key⟩
      by_contra! bad
      rw [Nat.mod_eq_of_lt (by omega : v < M)] at key
      simp at key
      omega
    obtain ⟨bi,ri⟩ := row i _ hi li a
    obtain ⟨bj,rj⟩ := row j _ hj lj b
    exact congrArg (2 * ·) (h₂ e i j t u he bi bj ri rj hi hj ci lt lu ot ou cp di dj dt du a b)
  · have small (v k : ℕ) (hv : 2 < g*v) (hk : Odd k)
        (trace : (T ℤ k).eval ((g:ℤ)^e-1)+1 = ((g*v:ℕ):ℤ)^e) : v = 1 := by
      have vp : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
      by_contra bad
      obtain ⟨lk,lv,ov,dk,dv⟩ := filters (by omega : 2 ≤ e) hg (by omega : 1 < v) hk trace
      exact h₁ g v e k (by omega) he lk hk lv ov dk dv trace
    rw [small t i ha hi a,small u j hb hj b]

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2.H1 := by
  intro h₁ h₂ s e i j a b hs he ha hb nc ta tb
  let g := a.gcd b
  have hg : 2 ≤ g := by
    change a.gcd b ≠ 1 at nc
    have h := Nat.gcd_pos_of_pos_left b (by omega : 0 < a)
    dsimp [g]
    omega
  have h : 1 ≤ (s:ℤ)^2-1 := by
    have : 2 ≤ (s:ℤ) := by exact_mod_cast hs
    nlinarith
  obtain ⟨⟨r,hr,tr⟩,⟨l,hl,tl⟩⟩ := reduce_parameter h (g:=g) (a:=a) (b:=b)
    (i:=2*i+1) (j:=2*j+1) (e:=e) (by omega) rfl ⟨i,rfl⟩ ⟨j,rfl⟩
    (by push_cast; exact ta) (by push_cast; exact tb)
  obtain ⟨t,et⟩ : g ∣ a := Nat.gcd_dvd_left ..
  obtain ⟨u,eu⟩ : g ∣ b := Nat.gcd_dvd_right ..
  have cg : g = a.gcd b := rfl
  rw [et] at tr ha
  rw [eu] at tl hb
  rw [et,eu] at cg ⊢
  exact normalized h₁ h₂ g t u e r l hg he ha hb cg hr hl tr tl

lemma backwards (h : OMA.R_arxiv_1801_04770_R2.H1) {g a b i j e : ℕ}
    (hg : 2 ≤ g) (he : e = 8 ∨ e = 10 ∨ e = 12)
    (ha : 2 < a) (hb : 2 < b) (ga : g ∣ a) (gb : g ∣ b)
    (hi : Odd i) (hj : Odd j)
    (ta : (T ℤ i).eval ((g:ℤ)^e-1)+1 = (a:ℤ)^e)
    (tb : (T ℤ j).eval ((g:ℤ)^e-1)+1 = (b:ℤ)^e) : a = b := by
  have nc : ¬ a.Coprime b := by
    intro co
    have d := Nat.dvd_gcd ga gb
    rw [co.gcd_eq_one] at d
    have := Nat.eq_one_of_dvd_one d
    omega
  let s := g^(e/2)
  have hs : 2 ≤ s := hg.trans (Nat.le_self_pow (by omega) _)
  have eq : (s:ℤ)^2 = (g:ℤ)^e := by
    dsimp [s]
    rw [← pow_mul, show e/2*2=e by omega]
  obtain ⟨r,rfl⟩ := hi
  obtain ⟨l,rfl⟩ := hj
  push_cast at ta tb
  exact h s e r l a b hs he ha hb nc (by rw [eq]; exact ta) (by rw [eq]; exact tb)

/-- Both obstructions are necessary, including the single-index case
where index one contributes the common base itself. -/
theorem converse (h : OMA.R_arxiv_1801_04770_R2.H1) : H1 ∧ H2 := by
  constructor
  · intro g t e i hg he _ hi ht _ _ _ eq
    have one : (T ℤ (↑(1:ℕ) : ℤ)).eval ((g:ℤ)^e-1)+1 = (g:ℤ)^e := by simp
    have big : g < g*t := by
      have : 1 < t := by nlinarith
      exact lt_mul_of_one_lt_right (by omega) this
    exact big.ne (backwards h (by omega : 2 ≤ g) he hg (by omega) (dvd_refl _) (dvd_mul_right _ _)
      (by decide : Odd (1:ℕ)) hi one eq)
  · intro e i j t u he
    dsimp only
    intro _ _ _ _ hi hj _ ht hu _ _ _ _ _ _ _ ta tb
    exact Nat.mul_left_cancel (by decide : 0 < 2)
      (backwards h (by decide : 2 ≤ 2) he (by omega : 2 < 2*t) (by omega : 2 < 2*u)
        (dvd_mul_right _ _) (dvd_mul_right _ _) hi hj ta tb)

end OMA.R_arxiv_1801_04770_R2_H1_R1
