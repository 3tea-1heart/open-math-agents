import OMAReductions.R_mo_504184_R2

-- Reduction mo-504184.R2.H2.R1 of step mo-504184.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_504184_R2_H2_R1

open ArithmeticFunction

/-- Signed congruence counts for moduli up to the interval length.
For d at most 64 the log d term has already been estimated separately. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let X := t^5
    let P := fun n : ℕ => 18*n^2+18*n+5
    (-(X:ℝ)) ≤ ∑ d ∈ Finset.Icc 1 X, (moebius d : ℝ) *
      ∑ n ∈ (Finset.Ico X (X+X)).filter (fun n => d ∣ P n),
        (Real.log (P n) - if d ≤ 64 then 0 else Real.log d)

/-- One-sided cancellation over proper cofactors on arbitrarily large blocks.
Only e ≥ 2 occurs, and the weight depends on e alone. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ t ≥ L,
    let X := t^5
    let P := fun n : ℕ => 18*n^2+18*n+5
    (-(X:ℝ)) ≤ ∑ e ∈ Finset.Icc 2 (72*X), Real.log e *
      ∑ n ∈ (Finset.Ico X (X+X)).filter (fun n => e ∣ P n ∧ X*e < P n),
        (moebius (P n / e) : ℝ)

/-- The value is 5 modulo 9. This excludes exponents 2, 3 and 4. -/
theorem exponent (a k n : ℕ) (pos : 0 < k) (nk : k ≠ 1)
    (eq : a^k = 18*n^2+18*n+5) : 5 ≤ k := by
  have test : ∀ r : Fin 9, ∀ u : Fin 5, 2 ≤ u.val →
      r.val ^ u.val % 9 ≠ 5 := by decide +kernel
  by_contra! small
  have bad := test ⟨a%9,by omega⟩ ⟨k,small⟩ (by dsimp;omega)
  change (a%9)^k % 9 ≠ 5 at bad
  rw [← Nat.pow_mod,eq] at bad
  omega

theorem inc : StrictMono (fun n : ℕ => 18*n^2+18*n+5) := by
  apply strictMono_nat_of_lt_succ
  intro n
  nlinarith

theorem limits {X n : ℕ} (lo : X ≤ n) (hi : n < X+X) :
    18*X^2 ≤ 18*n^2+18*n+5 ∧ 18*n^2+18*n+5 < 72*X^2 := by
  constructor
  · nlinarith
  · nlinarith [Nat.pow_le_pow_left (show n+1 ≤ X+X by omega) 2]

/-- At X = t^5, higher powers in the block have small bases and exponents. -/
theorem shortPowers {p t k n : ℕ} (pt : 1 ≤ t) (hp : p.Prime)
    (hk : 0 < k) (np : k ≠ 1) (e : p^k = 18*n^2+18*n+5)
    (lo : t^5 ≤ n) (hi : n < t^5+t^5) :
    p < 3*t^2 ∧ k < 17*t := by
  have eq5 := exponent p k n hk np e
  have up := (limits lo hi).2
  rw [← e] at up
  constructor
  · have bound : p^5 ≤ p^k := Nat.pow_le_pow_right hp.pos eq5
    by_contra! big
    have := Nat.pow_le_pow_left big 5
    nlinarith [show 0 < t^10 by positivity]
  · by_contra! big
    have l : (2:ℕ)^(17*t) ≤ p^k := (Nat.pow_le_pow_left hp.two_le _).trans
      (Nat.pow_le_pow_right hp.pos big)
    have b : 2^7 * t^10 ≤ (2:ℕ)^(17*t) := by
      calc
        _ ≤ 2^7 * (2^t)^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
        _ = 2^(7+t*10) := by rw [pow_add,pow_mul]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith [show 0 < t^10 by positivity]

theorem logBound {t m : ℕ} (pt : 1 ≤ t) (lt : 0 < m) (hi : m ≤ 72*(t^5)^2) :
    Real.log m ≤ 17*(t:ℝ) := by
  have pos : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have cmp : (m:ℝ) ≤ 2^7*(t:ℝ)^10 := by
    have cmp' : m ≤ 2^7*t^10 := hi.trans (by rw [← pow_mul];norm_num; nlinarith)
    exact_mod_cast cmp'
  have e := Real.log_le_log (by exact_mod_cast lt : (0:ℝ) < m) cmp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at e
  norm_num at e
  linarith [Real.log_le_sub_one_of_pos pos,Real.log_two_lt_d9,
    (show (1:ℝ) ≤ t by exact_mod_cast pt)]

/-- If the block contains no prime value, only higher powers contribute.
Injectivity bounds their number by the number of possible base-exponent pairs. -/
theorem ifNoPrime {t : ℕ} (pt : 1 ≤ t)
    (no : ∀ n ∈ Finset.Ico (t^5) (t^5+t^5), ¬ (18*n^2+18*n+5).Prime) :
    (∑ n ∈ Finset.Ico (t^5) (t^5+t^5), vonMangoldt (18*n^2+18*n+5)) ≤
      867 * (t:ℝ)^4 := by
  let f := fun n : ℕ => 18*n^2+18*n+5
  let I := Finset.Ico (t^5) (t^5+t^5)
  let S := I.filter (fun n => IsPrimePow (f n))
  let B := (Finset.range (3*t^2)) ×ˢ (Finset.range (17*t))
  have small : S.card ≤ 51*t^3 := by
    have incl : S.image f ⊆ B.image (fun u => u.1^u.2) := by
      intro m hm
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨mem,pp⟩ := Finset.mem_filter.mp hn
      obtain ⟨p,k,hp,hk,eq⟩ := (isPrimePow_nat_iff _).mp pp
      have nk : k ≠ 1 := by
        rintro rfl
        rw [pow_one] at eq
        rw [eq] at hp
        exact no n mem hp
      have l := (Finset.mem_Ico.mp mem)
      have pair := shortPowers pt hp hk nk eq l.1 l.2
      exact Finset.mem_image.mpr ⟨(p,k),Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr pair.1, Finset.mem_range.mpr pair.2⟩,eq⟩
    have b := Finset.card_le_card incl
    rw [Finset.card_image_of_injective S inc.injective] at b
    refine (b.trans Finset.card_image_le).trans ?_
    simp [B]
    nlinarith
  have eq : (∑ n ∈ S, vonMangoldt (f n)) = ∑ n ∈ I, vonMangoldt (f n) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn skip
    exact vonMangoldt_eq_zero_iff.mpr fun yes => skip (Finset.mem_filter.mpr ⟨hn,yes⟩)
  change (∑ n ∈ I, vonMangoldt (f n)) ≤ _
  rw [← eq]
  calc
    _ ≤ ∑ _n ∈ S, (17*(t:ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      have e := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      exact vonMangoldt_le_log.trans (logBound pt (by unfold f;omega) (limits e.1 e.2).2.le)
    _ = (S.card:ℝ)*(17*t) := by simp
    _ ≤ 867 * (t:ℝ)^4 := by
      have w : (S.card : ℝ) ≤ 51*(t:ℝ)^3 := by exact_mod_cast small
      calc
        _ ≤ (51*(t:ℝ)^3)*(17*t) := mul_le_mul_of_nonneg_right w (by positivity)
        _ = _ := by ring

theorem modRoot {d r n : ℕ} (e : n ≡ r [MOD d]) :
    d ∣ 18*n^2+18*n+5 ↔ d ∣ 18*r^2+18*r+5 := by
  have m := ((e.pow 2).mul_left 18).add (e.mul_left 18)
  exact (m.add_right 5).dvd_iff (dvd_refl _)

set_option maxRecDepth 4000 in
/-- Only 1, 25 and primes can occur as divisors up to 64. -/
theorem smallType {n d : ℕ} (pd : 1 ≤ d) (sd : d ≤ 64)
    (hd : d ∣ 18*n^2+18*n+5) : d=1 ∨ d=25 ∨ d.Prime := by
  have table : ∀ d : Fin 65, 1 ≤ d.val → ∀ r : Fin d.val,
      d.val ∣ 18*r.val^2+18*r.val+5 → d.val=1 ∨ d.val=25 ∨ d.val.Prime := by
    decide +kernel
  exact table ⟨d,by omega⟩ pd ⟨n%d,Nat.mod_lt _ pd⟩
    ((modRoot (show n ≡ n%d [MOD d] from (Nat.mod_mod n d).symm)).mp hd)

theorem localSign {n d : ℕ} (pd : 1 ≤ d) (sd : d ≤ 64)
    (hd : d ∣ 18*n^2+18*n+5) : (moebius d : ℝ) * Real.log d ≤ 0 := by
  rcases smallType pd sd hd with rfl|rfl|p
  · simp
  · have h : ¬ Squarefree (25 : ℕ) := by
      intro sq
      have := sq 5 (by decide)
      exact (by decide : ¬ IsUnit (5 : ℕ)) this
    rw [moebius_eq_zero_of_not_squarefree h]
    simp
  · rw [moebius_apply_prime p]
    simpa using Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast pd)

/-- Count both residue classes on each complete period inside the block. -/
theorem many (X d a b : ℕ) (ab : a<b) (bd : b<d)
    (ha : d ∣ 18*a^2+18*a+5) (hb : d ∣ 18*b^2+18*b+5) :
    2 * ((X+X)/d-(X/d+1)) ≤
      ((Finset.Ico X (X+X)).filter fun n => d ∣ 18*n^2+18*n+5).card := by
  let S := Finset.Ico (X/d+1) ((X+X)/d) ×ˢ ({a,b} : Finset ℕ)
  let g := fun u : ℕ × ℕ => d*u.1 + u.2
  have snd (u : ℕ × ℕ) (h : u ∈ S) : u.2<d ∧ d ∣ 18*u.2^2+18*u.2+5 := by
    have t : u.2=a ∨ u.2=b := by simpa using (Finset.mem_product.mp h).2
    rcases t with e|e
    · rw [e];exact ⟨ab.trans bd,ha⟩
    · rw [e];exact ⟨bd,hb⟩
  have md (u : ℕ × ℕ) (h : u ∈ S) : g u%d=u.2 := by
    dsimp [g]
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (snd u h).1]
  have pos : 0<d := by omega
  have size : S.card = 2 * ((X+X)/d-(X/d+1)) := by
    simp [S,Nat.card_Ico,ab.ne,Nat.mul_comm]
  rw [← size]
  apply Finset.card_le_card_of_injOn g
  · intro u hu
    obtain ⟨lt,e⟩ := snd u hu
    have modg : g u ≡ u.2 [MOD d] := by
      exact (md u hu).trans (Nat.mod_eq_of_lt lt).symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_,(modRoot modg).mpr e⟩
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp (Finset.mem_product.mp hu).1
    have lef := Nat.mul_le_mul_left d l
    have rig := Nat.mul_le_mul_left d (show u.1+1 ≤ (X+X)/d by omega)
    rw [Nat.mul_add,Nat.mul_one] at lef rig
    have m := Nat.mod_add_div X d
    have m' := Nat.mod_add_div (X+X) d
    have lim := Nat.mod_lt X pos
    unfold g
    omega
  · intro u hu v hv e
    have eq := (md u hu).symm.trans (congrArg (fun n => n%d) e |>.trans (md v hv))
    have ee : d*u.1 = d*v.1 := by unfold g at e;omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left pos ee) eq

set_option maxHeartbeats 1600000 in
/-- Eight primes give at least 11X/5. For each prime d we exhibit two roots
and use 2^e ≤ d^10 and log 2 ≥ 69/100 to bound log d from below. -/
theorem shortMain (X : ℕ) (big : 10000 ≤ X) :
    11 * (X:ℝ) ≤ 5 * ∑ d ∈ Finset.Icc 1 64,
      -((moebius d : ℝ) * Real.log d) *
        (((Finset.Ico X (X+X)).filter fun n => d ∣ 18*n^2+18*n+5).card : ℝ) := by
  let S := fun d : ℕ => ((Finset.Ico X (X+X)).filter fun n => d ∣ 18*n^2+18*n+5)
  let F := fun d : ℕ => -((moebius d : ℝ) * Real.log d) * (S d).card
  let D : Finset ℕ := {5,13,17,29,37,41,53,61}
  have sub : D ⊆ Finset.Icc 1 64 := by unfold D; decide +kernel
  have nonneg (d : ℕ) (hd : d ∈ Finset.Icc 1 64) : 0 ≤ F d := by
    by_cases h : (S d).Nonempty
    · obtain ⟨n,hn⟩ := h
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
      have sign := localSign lo hi (Finset.mem_filter.mp hn).2
      exact mul_nonneg (neg_nonneg.mpr sign) (Nat.cast_nonneg _)
    · simp [F,Finset.not_nonempty_iff_eq_empty.mp h]
  have part : ∑ d ∈ D, F d ≤ ∑ d ∈ Finset.Icc 1 64, F d :=
    Finset.sum_le_sum_of_subset_of_nonneg sub fun d e _ => nonneg d e
  have term (d a b e : ℕ) (p : d.Prime) (ab : a<b) (bd : b<d)
      (ha : d ∣ 18*a^2+18*a+5) (hb : d ∣ 18*b^2+18*b+5) (ed : 2^e ≤ d^10) :
      138*(e:ℝ)*((X:ℝ)-2*d) ≤ 1000*d*F d := by
    have c : 2 * ((X+X)/d-(X/d+1)) ≤ (S d).card := many X d a b ab bd ha hb
    have size : 2*X ≤ d*((S d).card+4) := by
      have h := Nat.mul_le_mul_left d (show 2*((X+X)/d) ≤ (S d).card+2*(X/d)+2 by omega)
      have r := Nat.mod_add_div X d
      have s := Nat.mod_add_div (X+X) d
      have lt := Nat.mod_lt (X+X) p.pos
      simp only [Nat.mul_add,Nat.mul_left_comm d 2] at h ⊢
      omega
    have lc : 69*(e:ℝ) ≤ 1000*Real.log d := by
      have le := Real.log_le_log (by positivity : (0:ℝ) < 2^e) (by exact_mod_cast ed : (2:ℝ)^e ≤ (d:ℝ)^10)
      rw [Real.log_pow,Real.log_pow] at le
      norm_num at le
      nlinarith [Real.log_two_gt_d9,(show 0 ≤ (e:ℝ) by positivity)]
    have sz : 2*(X:ℝ) ≤ d*((S d).card+4 : ℝ) := by exact_mod_cast size
    unfold F
    rw [moebius_apply_prime p]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left sz (show (0:ℝ) ≤ 69*e by positivity),
      mul_le_mul_of_nonneg_left lc (show (0:ℝ) ≤ (d:ℝ)*(S d).card by positivity)]
  change 11 * (X:ℝ) ≤ 5 * ∑ d ∈ Finset.Icc 1 64, F d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left part (by norm_num))
  unfold D
  norm_num [Finset.sum_insert]
  have e5 := term 5 0 4 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e13 := term 13 3 9 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e17 := term 17 3 13 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e29 := term 29 12 16 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e37 := term 37 17 19 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e41 := term 41 1 39 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e53 := term 53 21 31 57 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e61 := term 61 18 42 59 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at e5 e13 e17 e29 e37 e41 e53 e61
  have hX : (10000:ℝ) ≤ X := by exact_mod_cast big
  linarith only [hX,e5,e13,e17,e29,e37,e41,e53,e61]

theorem spread (m : ℕ) (hm : 0 < m) (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ m.divisors, if d ∈ S then w d else 0) =
      ∑ d ∈ S, if d ∣ m then w d else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp [Nat.mem_divisors,hm.ne',and_comm]

theorem turn (m : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ m.divisors, f (m/d)) = ∑ d ∈ m.divisors, f d :=
  (Nat.sum_divisorsAntidiagonal' (n := m) (fun x _ => f x)).symm.trans
    (Nat.sum_divisorsAntidiagonal (n := m) (fun x _ => f x))

/-- A proper divisor above X has a complementary factor between 2 and 72X. -/
theorem complementary {X m d : ℕ} (x : 0 < X) (h : X < m) (bound : m < 72*X^2)
    (hd : d ∣ m) :
    (m/d ∈ Finset.Icc 2 (72*X) ∧ X*(m/d) < m) ↔ (X < d ∧ d≠m) := by
  let e := m/d
  have md : d*e=m := Nat.mul_div_cancel' hd
  have ep : 0 < e := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.pos_of_dvd_of_pos hd (by omega))
  have lt : X*e < m ↔ X < d := by rw [← md];exact mul_lt_mul_iff_of_pos_right ep
  change (e ∈ Finset.Icc 2 (72*X) ∧ X*e < m) ↔ _
  rw [lt,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨b,_⟩,a⟩
    refine ⟨a,?_⟩
    intro same
    have : e = 1 := by unfold e;rw [same,Nat.div_self (by omega)]
    omega
  · rintro ⟨a,ne⟩
    have e1 : e≠1 := by intro b;rw [b,mul_one] at md;exact ne md
    have up : X*e < X*(72*X) := by
      have l := (Nat.mul_lt_mul_of_pos_right a ep).trans_eq md
      rw [show X*(72*X)=72*X^2 by ring]
      exact l.trans bound
    exact ⟨⟨by omega,(lt_of_mul_lt_mul_left up (Nat.zero_le _)).le⟩,a⟩

theorem logRatio (m d : ℕ) (hm : 0 < m) (h : d ∣ m) :
    Real.log (↑(m / d : ℕ)) = Real.log m - Real.log d := by
  have p := Nat.pos_of_dvd_of_pos h hm
  have q := Nat.div_pos (Nat.le_of_dvd hm h) p
  have prod : (d : ℝ) * ↑(m / d : ℕ) = (m : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' h
  have l := Real.log_mul (by exact_mod_cast p.ne' : (d : ℝ) ≠ 0)
    (by exact_mod_cast q.ne' : (↑(m/d : ℕ) : ℝ) ≠ 0)
  rw [prod] at l
  linarith

/-- Möbius inversion puts the logarithm on the complementary divisor.
The term with d = m therefore vanishes exactly. -/
theorem divisorIdentity (m : ℕ) :
    vonMangoldt m = ∑ d ∈ m.divisors, (moebius d : ℝ) * Real.log (↑(m/d : ℕ)) := by
  rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
  simpa only [log_apply, intCoe_apply] using
    (Nat.sum_divisorsAntidiagonal (n := m) (fun a b => (moebius a : ℝ) * Real.log b))

/-- Extract the short negative Möbius-log sum. Keep the remaining terms
up to X in the original variable and switch the larger ones to e = m/d. -/
theorem splitSum (X m : ℕ) (x : 64 < X) (h : X < m) (bound : m < 72*X^2) :
    vonMangoldt m =
    (∑ d ∈ Finset.Icc 1 64, if d ∣ m then -((moebius d : ℝ)*Real.log d) else 0) +
    (∑ d ∈ Finset.Icc 1 X, if d ∣ m then
      (moebius d : ℝ) * (Real.log m - if d ≤ 64 then 0 else Real.log d) else 0) +
    (∑ e ∈ Finset.Icc 2 (72*X), if e ∣ m ∧ X*e < m then
      Real.log e * (moebius (m/e) : ℝ) else 0) := by
  have pos : 0 < m := by omega
  let g := fun e : ℕ => if X*e < m then Real.log e * (moebius (m/e) : ℝ) else 0
  have third : (∑ e ∈ Finset.Icc 2 (72*X), if e ∣ m ∧ X*e < m then
      Real.log e * (moebius (m/e) : ℝ) else 0) =
      ∑ d ∈ m.divisors, if m/d ∈ Finset.Icc 2 (72*X) then g (m/d) else 0 := by
    rw [turn m (fun e => if e ∈ Finset.Icc 2 (72*X) then g e else 0),spread m pos]
    refine Finset.sum_congr rfl ?_
    intro e _
    simp only [g,ite_and]
  rw [divisorIdentity,← spread m pos,← spread m pos,third]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have dvd := (Nat.mem_divisors.mp hd).1
  have dp := Nat.pos_of_dvd_of_pos dvd pos
  have ep : 0 < m/d := Nat.div_pos (Nat.le_of_dvd pos dvd) dp
  have flip : m/(m/d)=d := by
    conv => lhs; arg 1; rw [← Nat.mul_div_cancel' dvd]
    rw [Nat.mul_div_cancel _ ep]
  have e := complementary (by omega : 0 < X) h bound dvd
  dsimp only [g]
  rw [← ite_and]
  simp only [e,flip]
  simp only [Finset.mem_Icc,show 1 ≤ d by omega,true_and]
  by_cases small : d ≤ 64
  · rw [if_pos small,if_pos (show d ≤ X by omega),if_pos small,
      if_neg (show ¬ (X < d ∧ d ≠ m) by omega),logRatio m d pos dvd]
    ring
  rw [if_neg small]
  by_cases mid : d ≤ X
  · rw [if_pos mid,if_neg small,if_neg (show ¬ (X < d ∧ d ≠ m) by omega),
      logRatio m d pos dvd]
    ring
  rw [if_neg mid]
  by_cases last : d = m
  · subst d
    simp [Nat.div_self pos]
  · rw [if_pos (show X < d ∧ d ≠ m from ⟨by omega,last⟩)]
    ring

theorem sumCounts (I D : Finset ℕ) (P : ℕ → ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ I, ∑ d ∈ D, if d ∣ P n then w d else 0) =
    ∑ d ∈ D, w d * (((I.filter fun n => d ∣ P n).card) : ℝ) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem filteredSum (I D : Finset ℕ) (F : ℕ → ℕ → Prop) [DecidableRel F]
    (a : ℕ → ℝ) (b : ℕ → ℕ → ℝ) :
    (∑ n ∈ I, ∑ d ∈ D, if F d n then a d * b d n else 0) =
    ∑ d ∈ D, a d * ∑ n ∈ I.filter (F d), b d n := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [Finset.mul_sum,Finset.sum_filter]

/-- Combine the short contribution and the two signed sums over the block. -/
theorem total (X : ℕ) (x : 10000 ≤ X) :
    let I := Finset.Ico X (X+X)
    let P := fun n : ℕ => 18*n^2+18*n+5
    11 * (X:ℝ) + 5 * (∑ d ∈ Finset.Icc 1 X, (moebius d : ℝ) *
      ∑ n ∈ I.filter (fun n => d ∣ P n),
        (Real.log (P n) - if d ≤ 64 then 0 else Real.log d)) +
      5 * (∑ e ∈ Finset.Icc 2 (72*X), Real.log e *
        ∑ n ∈ I.filter (fun n => e ∣ P n ∧ X*e < P n), (moebius (P n / e) : ℝ)) ≤
      5 * ∑ n ∈ I, vonMangoldt (P n) := by
  intro I P
  have one (n : ℕ) (hn : n ∈ I) :
      vonMangoldt (P n) =
      (∑ d ∈ Finset.Icc 1 64, if d ∣ P n then -((moebius d : ℝ)*Real.log d) else 0) +
      (∑ d ∈ Finset.Icc 1 X, if d ∣ P n then
        (moebius d : ℝ) * (Real.log (P n) - if d ≤ 64 then 0 else Real.log d) else 0) +
      (∑ e ∈ Finset.Icc 2 (72*X), if e ∣ P n ∧ X*e < P n then
        Real.log e * (moebius (P n / e) : ℝ) else 0) := by
    have mem := Finset.mem_Ico.mp hn
    have b : 18*X^2 ≤ P n ∧ P n < 72*X^2 := limits mem.1 mem.2
    exact splitSum X (P n) (by omega) (by nlinarith [b.1]) b.2
  have all := Finset.sum_congr rfl one
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    sumCounts I (Finset.Icc 1 64) P (fun d => -((moebius d : ℝ)*Real.log d)),
    filteredSum I (Finset.Icc 1 X) (fun d n => d ∣ P n) (fun d => (moebius d : ℝ))
      (fun d n => Real.log (P n) - if d ≤ 64 then 0 else Real.log d),
    filteredSum I (Finset.Icc 2 (72*X)) (fun e n => e ∣ P n ∧ X*e < P n)
      (fun e => Real.log e) (fun e n => (moebius (P n / e) : ℝ))] at all
  rw [all,mul_add,mul_add]
  exact add_le_add_left (add_le_add_left (shortMain X x) _) _

/-- The two estimates leave at least X/5 of von Mangoldt mass.
For t ≥ 10000 this exceeds the contribution possible from higher powers. -/
theorem main : H1 → H2 → OMA.R_mo_504184_R2.H2 := by
  rintro ⟨U,h₁⟩ h₂
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨t,ht,comp⟩ := h₂ (U+a+10000)
  let X := t^5
  have pt : 1 ≤ t := by omega
  have tx : t ≤ X := Nat.le_self_pow (by decide) _
  have large : 10000 ≤ X := by omega
  by_contra! fail
  have no : ∀ n ∈ Finset.Ico (t^5) (t^5+t^5), ¬(18*n^2+18*n+5).Prime := by
    intro n hn hp
    have le : X ≤ n := (Finset.mem_Ico.mp hn).1
    have : n ≤ a := fail n hp
    omega
  have ub := ifNoPrime pt no
  have key := total X large
  have mid := h₁ t (by omega)
  have amp : 10000 * (t:ℝ)^4 ≤ (t:ℝ)^5 := by
    rw [pow_succ (t:ℝ) 4,mul_comm (10000:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show 10000 ≤ t by omega)) (by positivity)
  have pos : 0 < (t:ℝ)^4 := by positivity
  unfold X at key
  dsimp only at mid comp key
  push_cast at mid comp key
  linarith only [ub,key,mid,comp,amp,pos]

end OMA.R_mo_504184_R2_H2_R1
