import OMAReductions.R_mo_487119_R2_H2_R2

-- Reduction mo-487119.R2.H2.R2.H1.R1 of step mo-487119.R2.H2.R2.H1
-- Credit: @Falcury

namespace OMA.R_mo_487119_R2_H2_R2_H1_R1

-- The drift formulation is due to @TheBeems, after @bigdegenenergy.
-- For an odd composite to survive it must have two distinct, close prime
-- factors. In the semiprime case both are 1 mod 3 and the smaller exceeds
-- 253. Here the remaining cases are separated by the cofactor.

def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 253 < p → p < q → p%3 = 1 → q%3 = 1 →
    q < 2*⌈3*Real.log p⌉₊*p →
    (∀ r : ℕ, r.Prime → 3 ≤ r → 2*r ≤ p+1 → ¬r ∣ p-1 →
      ∃ s b : ℕ, 2*b+1 ≤ p ∧ q ∣ 2*s*p+2*b+1 ∧ 2*s*p+2*b+1 < 2*(r-1)*p+2*r-1) →
    ∀ d : ℕ → ℕ, d 0 = 0 →
      (∀ j < p*q-1, d (j+1) + 1 = d j + Nat.gcd (p*q) (d j + 2*j + 1)) →
      (∀ j < p*q-1, Nat.gcd (2*(p*q) + d j - 1) (2*j+1) = 1) → False

def H2 : Prop :=
  ∀ n : ℕ, n%2 = 1 → n%3 = 1 → 7 ≤ n.minFac →
    ∀ q a : ℕ, q.Prime → n.minFac < q → 1 < a → n = q*(n.minFac*a) →
      (if n.minFac = 7 then q ≤ 119 else q < 2*⌈3*Real.log n.minFac⌉₊*n.minFac) →
      ∀ d : ℕ → ℕ, d 0 = 0 →
        (∀ j < n-1, d (j+1) + 1 = d j + Nat.gcd n (d j + 2*j + 1)) →
        (∀ j < n-1, Nat.gcd (2*n + d j - 1) (2*j+1) = 1) → False

/-- A nonzero slope modulo a prime sweeps out every residue in one block. -/
lemma align {r u : ℕ} (hr : r.Prime) (hu : ¬ r ∣ u) (b : ℕ) :
    ∃ t < r, r ∣ b + t*u := by
  let : Fact r.Prime := ⟨hr⟩
  let t : ZMod r := -(b : ZMod r) * (u : ZMod r)⁻¹
  have hn : (u : ZMod r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff u r).mp hu
  refine ⟨t.val,t.val_lt, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  unfold t
  rw [mul_assoc, inv_mul_cancel₀ hn, mul_one, add_neg_cancel]

variable {p k r : ℕ}

lemma gcd_of_isolated {w : ℕ} (isol : ∀ l : ℕ, l.Prime → l ∣ k → l ∣ w → l = p) (hn : ¬p ∣ w) :
    Nat.gcd k w = 1 :=
  Nat.coprime_of_dvd fun q hq qk qw => hn (isol q hq qk qw ▸ qw)

lemma gcd_at_hit {v : ℕ} (hp : p ∣ k) (v0 : 0 < v) (vl : v < p)
    (isol : ∀ l : ℕ, l.Prime → l ∣ k → l ∣ (v*p) → l = p) : Nat.gcd k (v*p) = p := by
  obtain ⟨c,rfl⟩ := hp
  have cop : c.Coprime v := by
    apply Nat.coprime_of_dvd
    intro q hq qc qv
    have := isol q hq (dvd_mul_of_dvd_right qc _) (dvd_mul_of_dvd_left qv _)
    have := Nat.le_of_dvd v0 qv
    omega
  rw [Nat.mul_comm v p, Nat.gcd_mul_left, cop.gcd_eq_one, Nat.mul_one]

/-- At stage (t,a), the excess predicted by uninterrupted p-blocks is t(p−1)
and the odd argument is 2tp+2a+1. A failure to match needs another prime of k
in a strictly earlier part of these blocks. -/
lemma blocks {h : ℕ} (ph : p = 2*h+1) (hp : p ∣ k) (big : p*p ≤ k)
    {d : ℕ → ℕ} (start : d 0 = 0)
    (step : ∀ j < k-1, d (j+1) + 1 = d j + Nat.gcd k (d j + 2*j + 1))
    (t : ℕ) (ht : t ≤ h) (a : ℕ) (ha : a ≤ h)
    (iso : ∀ s b, b ≤ h → 2*s*p+2*b+1 < 2*t*p+2*a+1 → ∀ l : ℕ, l.Prime → l ∣ k → l ∣ (2*s*p+2*b+1) → l = p) :
    d (t*(h+1)+a) = t*(p-1) := by
  have size (i j : ℕ) (hi : i ≤ h) (hj : j ≤ h) : i*(h+1)+j ≤ k-1 := by
    have := Nat.mul_le_mul_right (h+1) hi
    rw [ph] at big
    have : i*(h+1)+j+1 ≤ k := by nlinarith
    omega
  induction t generalizing a with
  | zero =>
    induction a with
    | zero => simpa
    | succ a ih =>
      have old := ih (by omega) (fun s b hb hl => iso s b hb (by omega))
      simp only [Nat.zero_mul, Nat.zero_add] at old iso ⊢
      have g := gcd_of_isolated (iso 0 a (by omega) (by simp))
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at g
      have hh := size 0 (a+1) (by omega) ha
      simp only [Nat.zero_mul, Nat.zero_add] at hh
      have hs := step a hh
      rw [old, Nat.zero_add, Nat.zero_add, g (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))] at hs
      omega
  | succ t ih =>
    induction a with
    | zero =>
      have lt : 2*t*p+2*h+1 < 2*(t+1)*p+2*0+1 := by nlinarith
      have old := ih (by omega) h le_rfl (fun s b hb hl => iso s b hb (hl.trans lt))
      have hhit := iso t h le_rfl lt
      have arg : 2*t*p+2*h+1 = (2*t+1)*p := by nlinarith
      rw [arg] at hhit
      have g := gcd_at_hit hp (by omega) (by omega) hhit
      have sz := size (t+1) 0 ht (by omega)
      have hs := step (t*(h+1)+h) (by nlinarith)
      have eq : t*(p-1)+2*(t*(h+1)+h)+1 = (2*t+1)*p := by
        rw [show p-1 = 2*h by omega,ph]; ring
      rw [old,eq,g] at hs
      rw [Nat.succ_mul, Nat.succ_mul, Nat.add_zero, ← Nat.add_assoc]
      omega
    | succ a prev =>
      have lt : 2*(t+1)*p+2*a+1 < 2*(t+1)*p+2*(a+1)+1 := by omega
      have old := prev (by omega) (fun s b hb hl => iso s b hb (hl.trans lt))
      have no : ¬p ∣ 2*(t+1)*p+2*a+1 := by
        rw [Nat.add_assoc, ← Nat.dvd_add_iff_right (dvd_mul_left _ _)]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have g := gcd_of_isolated (iso (t+1) a (by omega) lt) no
      have sz := size (t+1) (a+1) ht ha
      have hs := step ((t+1)*(h+1)+a) (by omega)
      have eq : (t+1)*(p-1)+2*((t+1)*(h+1)+a)+1 = 2*(t+1)*p+2*a+1 := by
        rw [show p-1 = 2*h by omega,ph]; ring
      rw [old,eq,g] at hs
      rw [← Nat.add_assoc]
      omega

/-- Any passing integer whose factor p is at most its square root has a second
prime factor meeting an early odd argument. The exact window depends on r. -/
theorem witness (pass : ∃ d : ℕ → ℕ, d 0 = 0 ∧
      (∀ j < k-1, d (j+1) + 1 = d j + Nat.gcd k (d j + 2*j + 1)) ∧
      (∀ j < k-1, Nat.gcd (2*k + d j - 1) (2*j+1) = 1)) (p3 : 3 ≤ p) (po : p % 2 = 1) (pk : p ∣ k)
    (big : p*p ≤ k) (rp : r.Prime) (r3 : 3 ≤ r) (rl : 2*r ≤ p+1)
    (nr : ¬r ∣ p-1) :
    ∃ q s b : ℕ, q.Prime ∧ q ∣ k ∧ q ≠ p ∧ 2*b+1 ≤ p ∧
      q ∣ 2*s*p+2*b+1 ∧ 2*s*p+2*b+1 < 2*(r-1)*p+2*r-1 := by
  obtain ⟨d,h0,hs,hg⟩ := pass
  let h := p/2
  have ph : p = 2*h+1 := by unfold h; omega
  have h1 : 1 ≤ h := by omega
  obtain ⟨t,ht,dt⟩ := align rp nr (2*k-1)
  obtain ⟨a,ha,da⟩ := align rp (show ¬r ∣ 2 from Nat.not_dvd_of_pos_of_lt (by omega) r3)
    (2*(t*(h+1))+1)
  by_contra he
  have iso : ∀ s b, b ≤ h → 2*s*p+2*b+1 < 2*t*p+2*a+1 → ∀ l : ℕ, l.Prime → l ∣ k → l ∣ (2*s*p+2*b+1) → l = p := by
    intro s b hb lt q qp qk qw
    by_contra hn
    have := Nat.mul_le_mul_right p (show 2*t ≤ 2*(r-1) by omega)
    exact he ⟨q,s,b,qp,qk,hn,by omega,qw,by omega⟩
  have jlt : t*(h+1)+a < k-1 := by
    have := Nat.mul_le_mul_right (h+1) (show t ≤ h by omega)
    rw [ph] at big
    have : t*(h+1)+a+2 ≤ k := by nlinarith
    omega
  have g := hg _ jlt
  rw [blocks ph pk big h0 hs t (by omega) a (by omega) iso] at g
  have dv : r ∣ Nat.gcd (2*k+t*(p-1)-1) (2*(t*(h+1)+a)+1) := by
    apply Nat.dvd_gcd
    · have : 0 < k := by nlinarith
      rwa [show 2*k+t*(p-1)-1 = 2*k-1 + t*(p-1) by omega]
    · rwa [show 2*(t*(h+1)+a)+1 = 2*(t*(h+1))+1+a*2 by ring]
  rw [g, Nat.dvd_one] at dv
  omega

theorem closePrime (pass : ∃ d : ℕ → ℕ, d 0 = 0 ∧
      (∀ j < k-1, d (j+1) + 1 = d j + Nat.gcd k (d j + 2*j + 1)) ∧
      (∀ j < k-1, Nat.gcd (2*k + d j - 1) (2*j+1) = 1)) (p3 : 3 ≤ p) (po : p % 2 = 1) (pk : p ∣ k)
    (big : p*p ≤ k) (rp : r.Prime) (r3 : 3 ≤ r) (rl : 2*r ≤ p+1)
    (nr : ¬r ∣ p-1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ q ≠ p ∧ q < 2*r*p := by
  obtain ⟨q,s,b,qp,qk,ne,_,dvd,lt⟩ := witness pass p3 po pk big rp r3 rl nr
  have := Nat.le_of_dvd (by omega : 0 < 2*s*p+2*b+1) dvd
  have := Nat.sub_add_cancel (by omega : 1 ≤ r)
  refine ⟨q,qp,qk,ne,?_⟩
  have eq : 2*r*p = 2*(r-1)*p+2*p := by nlinarith [congrArg (fun z => 2*z*p) this]
  omega

variable {q : ℕ}

/-- In a product of two odd primes, until an odd multiple of q is reached,
only p can contribute. -/
lemma isolatedPQ (pp : p.Prime) (qp : q.Prime) {w : ℕ} (hn : ¬ q ∣ w) :
    ∀ l : ℕ, l.Prime → l ∣ (p*q) → l ∣ w → l = p := by
  intro l lp ld lw
  rcases lp.dvd_mul.mp ld with dl | dl
  · exact ((Nat.dvd_prime pp).mp dl).resolve_left lp.ne_one
  · have eq := ((Nat.dvd_prime qp).mp dl).resolve_left lp.ne_one
    exact (hn (eq ▸ lw)).elim

lemma initial {d : ℕ → ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p ≤ q)
    (po : p % 2 = 1) (p5 : 5 ≤ p) (h0 : d 0 = 0)
    (hs : ∀ j < p*q-1, d (j+1) + 1 = d j + Nat.gcd (p*q) (d j + 2*j + 1))
    (hg : ∀ j < p*q-1, Nat.gcd (2*(p*q) + d j - 1) (2*j+1) = 1)
    (a : ℕ) (ha : 2*a+1 ≤ p) : Nat.gcd (2*(p*q)-1) (2*a+1) = 1 := by
  have big := Nat.mul_le_mul_left p pq
  have hal : a < p*q-1 := by
    have : a+2 ≤ p*q := by nlinarith
    omega
  have hd := blocks (h := p/2) (by omega) (dvd_mul_right p q) big h0 hs 0 (by omega) a
    (by omega) (by
      intro s b hb lt
      rw [Nat.mul_zero, Nat.zero_mul] at lt
      exact isolatedPQ pp qp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  simp only [Nat.zero_mul, Nat.zero_add] at hd
  simpa only [hd, Nat.add_zero] using hg a hal

lemma impossible3 {x y : ℕ} (g : Nat.gcd x y = 1) (h : 3 ∣ x) (t : 3 ∣ y) : False := by
  have := Nat.dvd_gcd h t
  rw [g, Nat.dvd_one] at this
  omega

/-- If q lies in the second block, it causes a jump. In the 2,2 residue case
the very next test must see a common factor 3. -/
lemma second {d : ℕ → ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p ≤ q)
    (po : p % 2 = 1) (qo : q % 2 = 1) (p5 : 5 ≤ p) (pmod : p % 3 = 2)
    (qmod : q % 3 = 2) (km : (p*q) % 3 = 1)
    (h0 : d 0 = 0)
    (hs : ∀ j < p*q-1, d (j+1) + 1 = d j + Nat.gcd (p*q) (d j + 2*j + 1))
    (hg : ∀ j < p*q-1, Nat.gcd (2*(p*q) + d j - 1) (2*j+1) = 1)
    (lo : 2*p < q) (hi : q ≤ 3*p) : False := by
  let a := (q-2*p)/2
  have eq : q = 2*p+2*a+1 := by unfold a; omega
  have big := Nat.mul_le_mul_left p pq
  let h := p/2
  have ph : p = 2*h+1 := by unfold h; omega
  have hd := blocks ph (dvd_mul_right p q) big h0 hs 1 (by omega) a (by omega) (by
    intro s b hb lt
    exact isolatedPQ pp qp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  let j := 1*(h+1)+a
  change d j = 1*(p-1) at hd
  have jj : j = h+1+a := by unfold j; omega
  have jl : j+1 < p*q-1 := by
    have : j+3 ≤ p*q := by nlinarith
    omega
  have next := hs j (by omega)
  rw [show d j + 2*j+1 = q by omega, Nat.gcd_eq_right (dvd_mul_left q p)] at next
  exact impossible3 (hg (j+1) jl) (by omega) (by omega)

/-- This exceptional ratio makes 2pq−1 composite with a divisor in the initial block. -/
lemma ratio {d : ℕ → ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p ≤ q)
    (po : p % 2 = 1) (p5 : 5 ≤ p) (pmod : p % 3 = 2)
    (h0 : d 0 = 0)
    (hs : ∀ j < p*q-1, d (j+1) + 1 = d j + Nat.gcd (p*q) (d j + 2*j + 1))
    (hg : ∀ j < p*q-1, Nat.gcd (2*(p*q) + d j - 1) (2*j+1) = 1)
    (he : 3*q = 4*p+1) : False := by
  let a := (p-2)/3
  have eq : 2*p = 3*(2*a+1)+1 := by unfold a; omega
  have dv : 2*a+1 ∣ 2*(p*q)-1 := by
    refine ⟨4*p+3, ?_⟩
    have pos : 1 ≤ 2*(p*q) := by nlinarith
    have add := Nat.sub_add_cancel pos
    nlinarith [congrArg (fun z => p*z) he, congrArg (fun z => z*(4*p+3)) eq]
  have g := initial pp qp pq po p5 h0 hs hg a (by omega)
  have := Nat.dvd_gcd dv (dvd_refl _)
  rw [g, Nat.dvd_one] at this
  omega

lemma classify {s b : ℕ} (p5 : 5 ≤ p) (pq : p < q) (hb : 2*b+1 ≤ p)
    (lt : 2*s*p+2*b+1 < 4*p+3) (hd : q ∣ 2*s*p+2*b+1)
    (pm : p%3 = 2) (qm : q%3 = 2) : (2*p < q ∧ q ≤ 3*p) ∨ 3*q = 4*p+1 := by
  obtain ⟨v,hv⟩ := hd
  have v4 : v < 4 := by
    by_contra hv4
    have := Nat.mul_le_mul_left q (show 4 ≤ v by omega)
    omega
  have sh : s < 3 := by
    by_contra hs
    have := Nat.mul_le_mul_right p (show 6 ≤ 2*s by omega)
    omega
  have vodd : v = 1 ∨ v = 3 := by
    rw [Nat.mul_assoc] at hv
    interval_cases v <;> omega
  interval_cases s <;> rcases vodd with rfl | rfl <;>
    norm_num at hv lt <;> omega

/-- All surviving products of primes at least 5 would have both primes 1 modulo 3. -/
theorem semiprime (pp : p.Prime) (qp : q.Prime) (p5 : 5 ≤ p) (pq : p ≤ q)
    (pass : ∃ d : ℕ → ℕ, d 0 = 0 ∧
      (∀ j < (p*q)-1, d (j+1) + 1 = d j + Nat.gcd (p*q) (d j + 2*j + 1)) ∧
      (∀ j < (p*q)-1, Nat.gcd (2*(p*q) + d j - 1) (2*j+1) = 1)) : p%3 = 1 ∧ q%3 = 1 := by
  obtain ⟨d,h0,hs,hg⟩ := pass
  have po : p%2 = 1 := (Nat.odd_iff.mp (pp.odd_of_ne_two (by omega)))
  have qo : q%2 = 1 := (Nat.odd_iff.mp (qp.odd_of_ne_two (by omega)))
  have p3 : p%3 ≠ 0 := by
    intro he
    have := (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  have q3 : q%3 ≠ 0 := by
    intro he
    have := (Nat.dvd_prime qp).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  have big := Nat.mul_le_mul_left p pq
  have km : (p*q)%3 ≠ 2 := by
    intro hm
    exact impossible3 (initial pp qp pq po p5 h0 hs hg 1 (by omega)) (by omega) (by decide)
  have both : (p%3 = 1 ∧ q%3 = 1) ∨ (p%3 = 2 ∧ q%3 = 2 ∧ (p*q)%3 = 1) := by
    rw [Nat.mul_mod] at km ⊢
    rcases (show p%3 = 1 ∨ p%3 = 2 by omega) with pm|pm <;>
      rcases (show q%3 = 1 ∨ q%3 = 2 by omega) with qm|qm <;>
      rw [pm,qm] at km ⊢ <;> omega
  rcases both with done | ⟨pm,qm,km'⟩
  · exact done
  exfalso
  let h := p/2
  have ph : p = 2*h+1 := by unfold h; omega
  have hd := blocks ph (dvd_mul_right p q) big h0 hs 2 (by omega) 1 (by omega) (by
    intro s b hb lt
    by_cases eq : p = q
    · intro l lp ld _
      rw [← eq] at ld
      have dv := (lp.dvd_mul.mp ld).elim id id
      exact ((Nat.dvd_prime pp).mp dv).resolve_left lp.ne_one
    apply isolatedPQ pp qp
    intro dv
    rcases classify p5 (lt_of_le_of_ne pq eq) (by omega) (by omega) dv pm qm with hq | hq
    · exact second pp qp pq po qo p5 pm qm km' h0 hs hg hq.1 hq.2
    exact ratio pp qp pq po p5 pm h0 hs hg hq)
  have sz : 2*(h+1)+1 < p*q-1 := by
    have : p+5 ≤ p*q := by nlinarith
    omega
  have g := hg _ sz
  rw [hd] at g
  exact impossible3 g (by omega) (by omega)

/-- Multiples of 3 fail no later than j=4. -/
theorem three (pass : ∃ d : ℕ → ℕ, d 0 = 0 ∧
      (∀ j < k-1, d (j+1) + 1 = d j + Nat.gcd k (d j + 2*j + 1)) ∧
      (∀ j < k-1, Nat.gcd (2*k + d j - 1) (2*j+1) = 1)) (sz : 9 ≤ k) : ¬ 3 ∣ k := by
  intro dk
  obtain ⟨d,h0,hs,hg⟩ := pass
  have a := hs 0 (by omega)
  simp [h0] at a
  have b := hs 1 (by omega)
  change d 2 + 1 = _ at b
  rw [show d 1 = 0 by omega, show 0+2*1+1 = 3 by decide, Nat.gcd_eq_right dk] at b
  have c := hs 2 (by omega)
  change d 3 + 1 = _ at c
  rw [show d 2 = 2 by omega, show 2+2*2+1 = 7 by decide] at c
  have e := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (Nat.gcd_dvd_right k 7)
  have f := hs 3 (by omega)
  change d 4 + 1 = _ at f
  have dv := Nat.dvd_gcd dk (show 3 ∣ d 3 + 2*3 + 1 by omega)
  exact impossible3 (hg 4 (by omega)) (by omega) (by decide)

/-- Every survivor past the small exceptions is 1 modulo 3. -/
theorem mod3 (pass : ∃ d : ℕ → ℕ, d 0 = 0 ∧
      (∀ j < k-1, d (j+1) + 1 = d j + Nat.gcd k (d j + 2*j + 1)) ∧
      (∀ j < k-1, Nat.gcd (2*k + d j - 1) (2*j+1) = 1)) (sz : 9 ≤ k) : k%3 = 1 := by
  have dn := three pass sz
  obtain ⟨d,h0,hs,hg⟩ := pass
  have a := hs 0 (by omega)
  simp [h0] at a
  have g := hg 1 (by omega)
  by_contra hn
  exact impossible3 g (by omega) (by decide)

/-- Multiples of 5 fail no later than j=7. -/
theorem five (pass : ∃ d : ℕ → ℕ, d 0 = 0 ∧
      (∀ j < k-1, d (j+1) + 1 = d j + Nat.gcd k (d j + 2*j + 1)) ∧
      (∀ j < k-1, Nat.gcd (2*k + d j - 1) (2*j+1) = 1)) (sz : 9 ≤ k) : ¬ 5 ∣ k := by
  intro dk
  have km := mod3 pass sz
  have nd := three pass sz
  obtain ⟨d,h0,hs,hg⟩ := pass
  have a := hs 0 (by omega)
  simp [h0] at a
  have b := hs 1 (by omega)
  change d 2 + 1 = _ at b
  have g3 : Nat.gcd k 3 = 1 := by
    rw [Nat.gcd_comm]
    exact (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr nd
  rw [show d 1 = 0 by omega, show 0+2*1+1 = 3 by decide, g3] at b
  have c := hs 2 (by omega)
  change d 3 + 1 = _ at c
  rw [show d 2 = 0 by omega, show 0+2*2+1 = 5 by decide, Nat.gcd_eq_right dk] at c
  have e := hs 3 (by omega)
  change d 4 + 1 = _ at e
  rw [show d 3 = 4 by omega, show 4+2*3+1 = 11 by decide] at e
  have g11 := (Nat.dvd_prime (by decide : Nat.Prime 11)).mp (Nat.gcd_dvd_right k 11)
  have d4 : d 4 = 4 := by
    by_contra hn
    exact impossible3 (hg 4 (by omega)) (by omega) (by decide)
  have f := hs 4 (by omega)
  change d 5 + 1 = _ at f
  rw [d4, show 4+2*4+1 = 13 by decide] at f
  have g13 := (Nat.dvd_prime (by decide : Nat.Prime 13)).mp (Nat.gcd_dvd_right k 13)
  have j := hs 5 (by omega)
  change d 6 + 1 = _ at j
  have l := hs 6 (by omega)
  change d 7 + 1 = _ at l
  have kill := hg 7 (by omega)
  rcases (show d 5 = 4 ∨ d 5 = 16 by omega) with hb|hb
  · have g15 : Nat.gcd k 15 = 5 := by
      obtain ⟨u,hu⟩ := dk
      have g : Nat.gcd u 3 = 1 := by
        rw [Nat.gcd_comm]
        exact (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by omega)
      rw [hu, show 15 = 5*3 by decide, Nat.gcd_mul_left, g, Nat.mul_one]
    rw [hb, show 4+2*5+1 = 15 by decide, g15] at j
    rw [show d 6 = 8 by omega, show 8+2*6+1 = 21 by decide] at l
    have choices : ∀ i : Fin 22, i.val ∣ 21 → ¬ 3 ∣ i.val → i.val = 1 ∨ i.val = 7 := by
      decide +kernel
    have low : Nat.gcd k 21 < 22 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide)
      (Nat.gcd_dvd_right k 21))
    have gc : Nat.gcd k 21 = 1 ∨ Nat.gcd k 21 = 7 :=
      choices ⟨_,low⟩ (Nat.gcd_dvd_right _ _) (fun h => nd (h.trans (Nat.gcd_dvd_left _ _)))
    exact impossible3 kill (by omega) (by decide)
  · have g27 : Nat.gcd k 27 = 1 := by
      rw [Nat.gcd_comm, show 27 = 3^3 by decide]
      exact Nat.Coprime.pow_left 3 ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr nd)
    rw [hb, show 16+2*5+1 = 27 by decide, g27] at j
    rw [show d 6 = 16 by omega, show 16+2*6+1 = 29 by decide] at l
    rcases (Nat.dvd_prime (by decide : Nat.Prime 29)).mp (Nat.gcd_dvd_right k 29) with h|h
    · have dd := Nat.dvd_gcd (show 5 ∣ 2*k+d 7-1 by omega) (show 5 ∣ 2*7+1 by decide)
      rw [kill,Nat.dvd_one] at dd
      omega
    · exact impossible3 kill (by omega) (by decide)

/-- For 7, track the two possible jumps at 49. The obstruction at j = 24
is the modulo-seven alignment used by @Ha-Yo-Han in R1.H2.R1.H2.R3.
Here only the prime divisors up to 119 are constrained. -/
theorem seven (pass : ∃ d : ℕ → ℕ, d 0 = 0 ∧
      (∀ j < k-1, d (j+1) + 1 = d j + Nat.gcd k (d j + 2*j + 1)) ∧
      (∀ j < k-1, Nat.gcd (2*k + d j - 1) (2*j+1) = 1)) (sz : 49 ≤ k) (dv : 7 ∣ k) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ q ≠ 7 ∧ q ≤ 119 := by
  by_contra hn
  have iso (w : ℕ) (pos : 0 < w) (le : w ≤ 119) : ∀ l : ℕ, l.Prime → l ∣ k → l ∣ w → l = 7 := by
    intro q pr qk qw
    by_contra ne
    exact hn ⟨q,pr,qk,ne,(Nat.le_of_dvd pos qw).trans le⟩
  have one (w : ℕ) (pos : 0 < w) (le : w ≤ 119) (nd : ¬7 ∣ w) :
      Nat.gcd k w = 1 := gcd_of_isolated (iso w pos le) nd
  have hit (v : ℕ) (pos : 0 < v) (le : v*7 ≤ 119) (nd : ¬ 7 ∣ v) :
      Nat.gcd k (v*7) = 7 := by
    have isow := iso (v*7) (by omega) le
    obtain ⟨u,hu⟩ := dv
    have cop : u.Coprime v := by
      apply Nat.coprime_of_dvd
      intro q pr qu qv
      have eq := isow q pr (hu ▸ dvd_mul_of_dvd_right qu 7) (dvd_mul_of_dvd_left qv 7)
      exact nd (eq ▸ qv)
    rw [hu, Nat.mul_comm v 7, Nat.gcd_mul_left, cop.gcd_eq_one, Nat.mul_one]
  obtain ⟨d,h0,hs,hg⟩ := pass
  have old : d 15 = 18 := blocks (h := 3) rfl dv sz h0 hs 3 le_rfl 3 le_rfl
    (by intro s b hb hl; exact iso _ (by omega) (by omega))
  have g : Nat.gcd k 49 = 7 ∨ Nat.gcd k 49 = 49 := by
    have h := Nat.gcd_dvd_right k 49
    have a := Nat.dvd_gcd dv (by decide : 7 ∣ 49)
    have aux : ∀ i : Fin 50, i.val ∣ 49 → 7 ∣ i.val → i.val = 7 ∨ i.val = 49 := by decide +kernel
    exact aux ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h a
  have go (j D G : ℕ) (jl : j < k-1) (hj : d j = D) (hw : Nat.gcd k (D + 2*j + 1) = G) :
      d (j+1) = D + G - 1 := by
    have h := hs j jl
    rw [hj,hw] at h
    omega
  have e : d 24 = 36 ∨ d 24 = 78 := by
    rcases g with g|g
    · have h16 : d 16 = 24 := go 15 18 7 (by omega) old g
      have h17 : d 17 = 24 := go 16 24 1 (by omega) h16 (one 57 (by decide) (by decide) (by decide))
      have h18 : d 18 = 24 := go 17 24 1 (by omega) h17 (one 59 (by decide) (by decide) (by decide))
      have h19 : d 19 = 24 := go 18 24 1 (by omega) h18 (one 61 (by decide) (by decide) (by decide))
      have h20 : d 20 = 30 := go 19 24 7 (by omega) h19 (hit 9 (by decide) (by decide) (by decide))
      have h21 : d 21 = 30 := go 20 30 1 (by omega) h20 (one 71 (by decide) (by decide) (by decide))
      have h22 : d 22 = 30 := go 21 30 1 (by omega) h21 (one 73 (by decide) (by decide) (by decide))
      have h23 : d 23 = 30 := go 22 30 1 (by omega) h22 (one 75 (by decide) (by decide) (by decide))
      have h24 : d 24 = 36 := go 23 30 7 (by omega) h23 (hit 11 (by decide) (by decide) (by decide))
      exact Or.inl h24
    · have h16 : d 16 = 66 := go 15 18 49 (by omega) old g
      have h17 : d 17 = 66 := go 16 66 1 (by omega) h16 (one 99 (by decide) (by decide) (by decide))
      have h18 : d 18 = 66 := go 17 66 1 (by omega) h17 (one 101 (by decide) (by decide) (by decide))
      have h19 : d 19 = 66 := go 18 66 1 (by omega) h18 (one 103 (by decide) (by decide) (by decide))
      have h20 : d 20 = 72 := go 19 66 7 (by omega) h19 (hit 15 (by decide) (by decide) (by decide))
      have h21 : d 21 = 72 := go 20 72 1 (by omega) h20 (one 113 (by decide) (by decide) (by decide))
      have h22 : d 22 = 72 := go 21 72 1 (by omega) h21 (one 115 (by decide) (by decide) (by decide))
      have h23 : d 23 = 72 := go 22 72 1 (by omega) h22 (one 117 (by decide) (by decide) (by decide))
      have h24 : d 24 = 78 := go 23 72 7 (by omega) h23 (hit 17 (by decide) (by decide) (by decide))
      exact Or.inr h24
  have dd := Nat.dvd_gcd (show 7 ∣ 2*k+d 24-1 by omega) (show 7 ∣ 2*24+1 by decide)
  rw [hg 24 (by omega), Nat.dvd_one] at dd
  omega

/-- Once a primorial reaches p, at least one of its primes does not divide p−1. -/
lemma missing {N : ℕ} (p3 : 3 ≤ p) (po : p % 2 = 1) (bound : p ≤ primorial N) :
    ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ r ≤ N ∧ ¬ r ∣ p-1 := by
  by_contra he
  have sub : N.primesLE ⊆ (p-1).primeFactors := by
    intro r hr
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hr
    refine Nat.mem_primeFactors.mpr ⟨pr, ?_, by omega⟩
    by_cases h : r = 2
    · subst r; omega
    by_contra hn
    have := pr.two_le
    exact he ⟨r,pr,by omega,le,hn⟩
  have dv : primorial N ∣ p-1 := by
    rw [primorial_eq_prod_primesLE]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd _)
  have := Nat.le_of_dvd (by omega : 0 < p-1) dv
  omega

/-- An elementary fallback, even when N exceeds half of p.
Use a small odd neighbour of (p−1)/2 coprime to p−1. -/
lemma smallMiss (p11 : 11 ≤ p) (po : p % 2 = 1) :
    ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ 2*r ≤ p+1 ∧ ¬ r ∣ p-1 := by
  have h : ∃ v, 3 ≤ v ∧ v%2 = 1 ∧ 2*v ≤ p+1 ∧
      (p-1+2 = 2*v ∨ p-1 = 2*v+4) := by
    by_cases hm : p%4 = 1
    · exact ⟨(p+1)/2, by omega⟩
    exact ⟨(p-5)/2, by omega⟩
  obtain ⟨v,hv,vo,vl,eq⟩ := h
  have rp := Nat.minFac_prime (show v ≠ 1 by omega)
  have vd := Nat.minFac_dvd v
  have h2 := rp.two_le
  have r3 : 3 ≤ v.minFac := by
    by_contra hn
    rw [show v.minFac = 2 by omega] at vd
    omega
  have ub := Nat.le_of_dvd (by omega : 0 < v) vd
  refine ⟨_,rp,r3,by omega,?_⟩
  intro hd
  have h2v := vd.trans (dvd_mul_left v 2)
  have h4 : v.minFac ∣ 4 := by
    rcases eq with eq|eq
    · have h : v.minFac ∣ 2 := (Nat.dvd_add_iff_right hd).mpr (eq.symm ▸ h2v)
      exact h.trans (by decide)
    · rw [eq] at hd
      exact (Nat.dvd_add_iff_right h2v).mpr hd
  have := rp.dvd_mul.mp (show v.minFac ∣ 2*2 from h4)
  have := Nat.le_of_dvd (by decide : 0 < 2) (this.elim id id)
  omega

theorem primorialWindow {N : ℕ} (pass : ∃ d : ℕ → ℕ, d 0 = 0 ∧
      (∀ j < k-1, d (j+1) + 1 = d j + Nat.gcd k (d j + 2*j + 1)) ∧
      (∀ j < k-1, Nat.gcd (2*k + d j - 1) (2*j+1) = 1)) (p11 : 11 ≤ p) (po : p % 2 = 1)
    (pk : p ∣ k) (big : p*p ≤ k) (bound : p ≤ primorial N) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ q ≠ p ∧ q < 2*N*p := by
  have miss : ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ r ≤ N ∧ 2*r ≤ p+1 ∧ ¬ r ∣ p-1 := by
    by_cases h : 2*N ≤ p+1
    · obtain ⟨r,pr,r3,rl,rn⟩ := missing (by omega) po bound
      exact ⟨r,pr,r3,rl,by omega,rn⟩
    obtain ⟨r,pr,r3,rl,rn⟩ := smallMiss p11 po
    exact ⟨r,pr,r3,by omega,rl,rn⟩
  obtain ⟨r,pr,r3,rN,rl,rn⟩ := miss
  obtain ⟨q,qp,qk,ne,lt⟩ := closePrime pass (by omega) po pk big pr r3 rl rn
  exact ⟨q,qp,qk,ne,lt.trans_le (Nat.mul_le_mul_right p (by omega))⟩

open Real

/-- A coarse global lower bound, with the finite base range certified below. -/
lemma thetaLarge {n : ℕ} (hn : 4096 ≤ n) : (n : ℝ) / 3 ≤ log (primorial n) := by
  have hn' : 4096 ≤ (n : ℝ) := by exact_mod_cast hn
  have np : 0 < (n : ℝ) := by linarith
  have hs : 64 ≤ √(n : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n:ℝ), Real.sq_sqrt np.le]
  have sq := Real.sq_sqrt np.le
  have lo : (2:ℝ)/3 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have log64 : log 64 ≤ 9/2 := by
    rw [show (64 : ℝ) = 2^6 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have ln : log n ≤ 9 / 64 * √(n : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show 0 < √(n:ℝ)/64 by positivity)
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt np.le] at this
    linarith
  have la : log ((n : ℝ)+1) ≤ n/32 := by
    have h := Real.log_le_log (show 0 < (n:ℝ)+1 by positivity)
      (show (n:ℝ)+1 ≤ 2*n by linarith)
    rw [Real.log_mul (by norm_num) np.ne'] at h
    nlinarith [Real.log_two_lt_d9, mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg (n:ℝ))]
  have h := Chebyshev.theta_ge n
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at h
  nlinarith [mul_le_mul_of_nonneg_left ln (Real.sqrt_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left lo np.le]

lemma lower_le {n : ℕ} (h : n ≤ 2048) : ((List.range (n+1)).filter (fun m : ℕ => decide (2 ≤ m) && (List.range 44).all (fun i => decide (m ≤ i+2) || m % (i+2) != 0))).prod ≤ primorial n := by
  let L := (List.range (n+1)).filter (fun m : ℕ => decide (2 ≤ m) && (List.range 44).all (fun i => decide (m ≤ i+2) || m % (i+2) != 0))
  have sub : L.toFinset ⊆ Nat.primesLE n := by
    intro m hm
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at hm
    obtain ⟨le,two,test⟩ := hm
    refine Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_def_le_sqrt.mpr ⟨two,?_⟩⟩
    intro d hd dm he
    have lt := lt_of_le_of_lt dm (show m.sqrt < 46 from Nat.sqrt_lt.mpr (by omega))
    have a := test (d-2) (by omega)
    rw [Nat.sub_add_cancel hd] at a
    have dl : d < m := lt_of_le_of_lt dm (Nat.sqrt_lt.mpr (by nlinarith))
    exact (a.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd he)
  have dv := Finset.prod_dvd_prod_of_subset L.toFinset (Nat.primesLE n) (fun u => u) sub
  rw [List.prod_toFinset _ (show L.Nodup from List.nodup_range.filter _)] at dv
  change (List.map id L).prod ∣ primorial n at dv
  rw [List.map_id_fun] at dv
  exact Nat.le_of_dvd (primorial_pos n) dv

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma finiteBase {n : ℕ} (h : 5 ≤ n) (lt : n < 4096) :
    2^n ≤ (primorial n)^2 := by
  have start : ∀ a : Fin 32, 5 ≤ a.val → 2^a.val ≤ (((List.range (a.val+1)).filter (fun m : ℕ => decide (2 ≤ m) && (List.range 44).all (fun i => decide (m ≤ i+2) || m % (i+2) != 0))).prod)^2 := by decide +kernel
  by_cases hn : n < 32
  · exact (start ⟨n,hn⟩ h).trans (Nat.pow_le_pow_left (lower_le (by omega)) _)
  have lift (a b : ℕ) (lo : a ≤ n) (hi : n ≤ b) (sm : a ≤ 2048) (test : 2^b ≤ (((List.range (a+1)).filter (fun m : ℕ => decide (2 ≤ m) && (List.range 44).all (fun i => decide (m ≤ i+2) || m % (i+2) != 0))).prod)^2) :
      2^n ≤ (primorial n)^2 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans
      (test.trans (Nat.pow_le_pow_left ((lower_le sm).trans (primorial_mono lo)) _))
  by_cases h32 : n < 64
  · exact lift 32 64 (by omega) (by omega) (by decide) (by decide +kernel)
  by_cases h64 : n < 128
  · exact lift 64 128 (by omega) (by omega) (by decide) (by decide +kernel)
  by_cases h128 : n < 256
  · exact lift 128 256 (by omega) (by omega) (by decide) (by decide +kernel)
  by_cases h256 : n < 512
  · exact lift 256 512 (by omega) (by omega) (by decide) (by decide +kernel)
  by_cases h512 : n < 1024
  · exact lift 512 1024 (by omega) (by omega) (by decide) (by decide +kernel)
  by_cases h1024 : n < 2048
  · exact lift 1024 2048 (by omega) (by omega) (by decide) (by decide +kernel)
  exact lift 2048 4096 (by omega) (by omega) (by decide) (by decide +kernel)

theorem primorialBound {n : ℕ} (h : 5 ≤ n) : (n : ℝ) / 3 ≤ log (primorial n) := by
  by_cases hn : 4096 ≤ n
  · exact thetaLarge hn
  have hh : (2 : ℝ)^n ≤ (primorial n : ℝ)^2 := by
    exact_mod_cast finiteBase h (by omega)
  have := Real.log_le_log (by positivity) hh
  rw [Real.log_pow, Real.log_pow] at this
  norm_num at this
  nlinarith [mul_le_mul_of_nonneg_left (show 2/3 ≤ log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) n)]

theorem logarithmicWindow (pass : ∃ d : ℕ → ℕ, d 0 = 0 ∧
      (∀ j < k-1, d (j+1) + 1 = d j + Nat.gcd k (d j + 2*j + 1)) ∧
      (∀ j < k-1, Nat.gcd (2*k + d j - 1) (2*j+1) = 1)) (p11 : 11 ≤ p) (po : p % 2 = 1)
    (pk : p ∣ k) (big : p*p ≤ k) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ q ≠ p ∧ q < 2*⌈3*log p⌉₊*p := by
  let N := ⌈3*log p⌉₊
  have nc : 3*log p ≤ (N:ℝ) := Nat.le_ceil _
  have hn : 5 ≤ N := by
    have := Real.log_le_log (by norm_num : (0:ℝ) < 2^3)
      (show (2:ℝ)^3 ≤ p by norm_num; exact_mod_cast (show 8 ≤ p by omega))
    rw [Real.log_pow] at this
    norm_num at this
    by_contra ht
    have : (N:ℝ) ≤ 4 := by exact_mod_cast (show N ≤ 4 by omega)
    linarith [Real.log_two_gt_d9]
  have np : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have nt : 0 < (primorial N:ℝ) := by exact_mod_cast primorial_pos N
  have l : log p ≤ log (primorial N) := by linarith [primorialBound hn]
  exact primorialWindow pass p11 po pk big (N := N)
    (by exact_mod_cast (Real.log_le_log_iff np nt).mp l)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma table :
    ∃ f : ℕ → ℕ → ℕ → ℕ → Bool,
      (∀ k j w, f k 0 j w = false) ∧
      (∀ k n j w, f k (n+1) j w = (if Nat.gcd (2*k+w-1) (2*j+1) = 1 then
        f k n (j+1) (w + 1 + Nat.gcd k w) else true)) ∧
      ∀ a : Fin 42,
        let p := 6*(a.val+1)+1
        let r := if (p-1)%5 ≠ 0 then 5 else if (p-1)%7 ≠ 0 then 7 else 11
        ((List.range (max 20 ((2*r*p)/6+1))).all fun i =>
          let q := 6*i+1
          decide (q ≤ p) || f (p*q) (6*p) 0 1) = true := by
  let f (k : ℕ) : ℕ → ℕ → ℕ → Bool :=
    Nat.rec (fun _ _ => false) fun _ next j w =>
      if Nat.gcd (2*k+w-1) (2*j+1) = 1 then next (j+1) (w + 1 + Nat.gcd k w)
      else true
  refine ⟨f,fun _ _ _ => rfl,fun _ _ _ _ => rfl,?_⟩
  unfold f
  decide +kernel

/- The factor on the right has no a priori upper bound. Bound it using
a missing prime, then run only a short prefix of the recurrence. -/
set_option maxHeartbeats 1500000 in
theorem largeLeft (pp : p.Prime) (qp : q.Prime) (p7 : 7 ≤ p) (pq : p < q)
    (pass : ∃ d : ℕ → ℕ, d 0 = 0 ∧
      (∀ j < (p*q)-1, d (j+1) + 1 = d j + Nat.gcd (p*q) (d j + 2*j + 1)) ∧
      (∀ j < (p*q)-1, Nat.gcd (2*(p*q) + d j - 1) (2*j+1) = 1)) : 253 < p := by
  by_contra! h
  obtain ⟨pm,qm⟩ := semiprime pp qp (by omega) pq.le pass
  have po : p%2 = 1 := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have qo : q%2 = 1 := Nat.odd_iff.mp (qp.odd_of_ne_two (by omega))
  have other {u : ℕ} (up : u.Prime) (uk : u ∣ p*q) (ne : u ≠ p) : u = q := by
    rcases up.dvd_mul.mp uk with d|d
    · exact (ne (((Nat.dvd_prime pp).mp d).resolve_left up.ne_one)).elim
    exact ((Nat.dvd_prime qp).mp d).resolve_left up.ne_one
  let r := if (p-1)%5 ≠ 0 then 5 else if (p-1)%7 ≠ 0 then 7 else 11
  have big := Nat.mul_le_mul_left p pq.le
  have bound : q/6 < max 20 ((2*r*p)/6+1) := by
    by_cases ep : p = 7
    · obtain ⟨u,up,uk,ne,b⟩ := seven pass (by nlinarith) (ep ▸ dvd_mul_right p q)
      have := other up uk (by omega)
      omega
    have rr : Nat.Prime r ∧ 3 ≤ r ∧ 2*r ≤ p+1 ∧ ¬r ∣ p-1 := by
      have checkR : ∀ i : Fin 254, 13 ≤ i.val →
          let s := if (i.val-1)%5 ≠ 0 then 5 else if (i.val-1)%7 ≠ 0 then 7 else 11
          Nat.Prime s ∧ 3 ≤ s ∧ 2*s ≤ i.val+1 ∧ ¬s ∣ i.val-1 := by decide +kernel
      exact checkR ⟨p,by omega⟩ (by dsimp only; omega)
    obtain ⟨rp,r3,rl,rn⟩ := rr
    obtain ⟨u,up,uk,ne,b⟩ := closePrime pass (by omega) po (dvd_mul_right p q) big rp r3 rl rn
    have := other up uk ne
    omega
  obtain ⟨f,base,advance,tab⟩ := table
  have t := tab ⟨p/6-1,by omega⟩
  dsimp only at t
  rw [show 6*(p/6-1+1)+1 = p by omega] at t
  have fail := List.all_eq_true.mp t (q/6) (List.mem_range.mpr bound)
  rw [show 6*(q/6)+1 = q by omega, Bool.or_eq_true, decide_eq_true_eq] at fail
  obtain ⟨d,h0,hs,hg⟩ := pass
  have ok (n j : ℕ) (b : j+n ≤ p*q-1) : f (p*q) n j (d j + 2*j+1) = false := by
    induction n generalizing j with
    | zero => exact base _ _ _
    | succ n ih =>
      have g : Nat.gcd (2*(p*q)+(d j+2*j+1)-1) (2*j+1) = 1 := by
        rw [show 2*(p*q)+(d j+2*j+1)-1 = 2*(p*q)+d j-1+(2*j+1) by omega,
          Nat.gcd_add_self_left]
        exact hg j (by omega)
      rw [advance,if_pos g,show d j+2*j+1+1+Nat.gcd (p*q) (d j+2*j+1) =
        d (j+1)+2*(j+1)+1 by have := hs j (by omega); omega]
      exact ih _ (by omega)
  have := ok (6*p) 0 (by have : 6*p+1 ≤ p*q := by nlinarith
                         omega)
  rw [h0] at this
  exact Bool.noConfusion (this.symm.trans (fail.resolve_left (by omega)))

/-- A composite survivor has at least two distinct prime factors. -/
theorem constraints {n : ℕ} (odd : n%2 = 1) (ne : n ≠ 1) (np : ¬ n.Prime)
    (pass : ∃ d : ℕ → ℕ, d 0 = 0 ∧
      (∀ j < n-1, d (j+1) + 1 = d j + Nat.gcd n (d j + 2*j + 1)) ∧
      (∀ j < n-1, Nat.gcd (2*n + d j - 1) (2*j+1) = 1)) :
    n%3 = 1 ∧ 7 ≤ n.minFac ∧ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ n.minFac < q ∧
      (if n.minFac = 7 then q ≤ 119 else q < 2*⌈3*Real.log n.minFac⌉₊*n.minFac) := by
  let p := n.minFac
  have pp := Nat.minFac_prime ne
  have pk : p ∣ n := Nat.minFac_dvd n
  have p2 : 2 ≤ p := pp.two_le
  have po : p%2 = 1 := by
    by_contra hn
    have := dvd_trans (show 2 ∣ p by omega) pk
    omega
  have big : p*p ≤ n := by simpa only [sq] using Nat.minFac_sq_le_self (by omega) np
  have p3 : 3 ≤ p := by omega
  have sz : 9 ≤ n := by nlinarith
  have pn : p ≠ 3 := fun e => three pass sz (e ▸ pk)
  have pm : p ≠ 5 := fun e => five pass sz (e ▸ pk)
  have p7 : 7 ≤ p := by omega
  refine ⟨mod3 pass sz,p7,?_⟩
  change ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ p < q ∧
    (if p = 7 then q ≤ 119 else q < 2*⌈3*Real.log p⌉₊*p)
  have lt (q : ℕ) (pr : q.Prime) (dv : q ∣ n) (diff : q ≠ p) : p < q :=
    lt_of_le_of_ne (Nat.minFac_le_of_dvd pr.two_le dv) (Ne.symm diff)
  by_cases ep : p = 7
  · obtain ⟨q,pr,dv,diff,b⟩ := seven pass (by nlinarith) (ep ▸ pk)
    exact ⟨q,pr,dv,lt _ pr dv (by omega),by rw [if_pos ep]; exact b⟩
  have p9 : p ≠ 9 := by
    change p.Prime at pp
    intro e
    rw [e] at pp
    exact (by decide : ¬Nat.Prime 9) pp
  obtain ⟨q,pr,dv,diff,b⟩ := logarithmicWindow pass (show 11 ≤ p by omega) po pk big
  exact ⟨q,pr,dv,lt _ pr dv diff,by rw [if_neg ep]; exact b⟩

theorem main : H1 → H2 → OMA.R_mo_487119_R2_H2_R2.H1 := by
  intro semi many n odd one _ d h0 hs hg
  by_contra np
  obtain ⟨nm,p7,q,qp,dv,pq,bound⟩ := constraints odd one np ⟨d,h0,hs,hg⟩
  let p := n.minFac
  have pp : p.Prime := Nat.minFac_prime one
  have pn : p ∣ n := Nat.minFac_dvd n
  change p < q at pq
  change 7 ≤ p at p7
  obtain ⟨b,hb⟩ := dv
  have pd : p ∣ b := by
    have := pp.dvd_mul.mp (show p ∣ q*b from hb ▸ pn)
    exact this.resolve_left fun dv => (ne_of_lt pq) (((Nat.dvd_prime qp).mp dv).resolve_left pp.ne_one)
  obtain ⟨a,ha⟩ := pd
  have eq : n = q*(p*a) := by rw [hb,ha]
  have pos : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega, Nat.mul_zero,Nat.mul_zero] at eq
    omega
  by_cases a1 : a = 1
  · rw [a1,Nat.mul_one,Nat.mul_comm] at eq
    rw [eq] at hs hg
    have pass : ∃ d : ℕ → ℕ, d 0 = 0 ∧
      (∀ j < (p*q)-1, d (j+1) + 1 = d j + Nat.gcd (p*q) (d j + 2*j + 1)) ∧
      (∀ j < (p*q)-1, Nat.gcd (2*(p*q) + d j - 1) (2*j+1) = 1) := ⟨d,h0,hs,hg⟩
    have l := largeLeft pp qp p7 pq pass
    obtain ⟨pm,qm⟩ := semiprime pp qp (by omega) pq.le pass
    change (if p = 7 then q ≤ 119 else q < 2*⌈3*Real.log p⌉₊*p) at bound
    rw [if_neg (by omega : p ≠ 7)] at bound
    refine semi p q pp qp l pq pm qm bound ?_ d h0 hs hg
    intro r rp r3 rl rn
    have po : p%2 = 1 := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    obtain ⟨u,s,b,up,uk,ne,hb,ud,ult⟩ :=
      witness pass (by omega) po (dvd_mul_right p q) (Nat.mul_le_mul_left p pq.le) rp r3 rl rn
    have uq : u = q := by
      rcases up.dvd_mul.mp uk with dv|dv
      · exact (ne (((Nat.dvd_prime pp).mp dv).resolve_left up.ne_one)).elim
      exact ((Nat.dvd_prime qp).mp dv).resolve_left up.ne_one
    exact ⟨s,b,hb,uq ▸ ud,ult⟩
  exact many n odd nm p7 q a qp pq (by omega) eq bound d h0 hs hg

end OMA.R_mo_487119_R2_H2_R2_H1_R1
