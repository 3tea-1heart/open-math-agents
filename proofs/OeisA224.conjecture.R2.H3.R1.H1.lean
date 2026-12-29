import OMAReductions.R_OeisA224_conjecture_R2_H3_R1
import Mathlib

/-!
Four distinct odd primes in Thomas Ordowski's conjecture.
Credit: @mjkang-estrella. Source: https://oeis.org/A000224
https://lefttosolve.com/p/OeisA224.conjecture.R2.H3.R1.H1

Uses the bounds and formulation of @ECqwq in
https://github.com/lefttosolve2/open-math-agents/pull/259540
following @HudZah, @marcusbuffett and @BetAdmin237. The idea of using
generalized Pell orbits also appears in the parallel reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean

Set X = 2pqrs, Y = 2b-1. Multiply by a norm-one unit to generate the
solutions of X² − kY² = 4 − k from a bounded set of seeds. To find them
without scanning a large interval, start with the first quadrant and
repeatedly split a cone along the sum of its two generators. Discard the
positive sector. In a negative sector the coefficients are tiny because
all three terms in the form kY² − X² now have the same sign.

At each candidate use the bound h*d⁴ ≤ n*(d+1)⁴, where n is the
remaining product, h the product of its shifted factors and d a lower
bound on those primes. The first divisor found must be the smallest
prime. If the scan runs out before the inequality fails, the test is
inconclusive and the certificate would fail. The only external data
are the small units, checked by the kernel along with all enumerations.
-/
namespace OrdowskiFour

private def firstDiv (n h d : ℕ) : ℕ → ℕ
  | 0 => if h*d^4 > n*(d+1)^4 then 0 else 1
  | i+1 =>
    if n%d = 0 then d else firstDiv n h (d+1) i

private def reject (n h : ℕ) : ℕ → Bool
  | 0 => n != 1 || h != 1
  | i+1 =>
    if h ≤ n then true else
    let d := firstDiv n h 3 (min 4096 (8+6*n/(h-n)))
    d == 0 || (d != 1 && (h % (d+1) != 0 || reject (n/d) (h/(d+1)) i))

private def test (x y : ℕ) : Bool :=
  x < 720 || x % 2 != 0 || y % 2 != 1 || reject (x/2) (8*(y+1)) 4

private def orbit (k u v x y : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => x > 2^451 || (test x y &&
      (v == 0 || orbit k u v (u*x+k*v*y) (v*x+u*y) i))

private def sector (k u v z w m n a b : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 =>
    let x := z*a+m*b
    let y := w*a+n*b
    if x > k*v+256 then true else
    if k*y^2+4 > x^2+k then true else
    (k*y^2+4 != x^2+k || orbit k u v x y 453) &&
      sector k u v z w m n a (b+1) i

private def wedge (k u v z w m n a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 =>
    if k*(w*a)^2+4 > (z*a)^2+k then true else
    sector k u v z w m n a 0 256 && wedge k u v z w m n (a+1) i

private def cones (k u v x y z w : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 =>
    let m := x+z
    let n := y+w
    if z > k*v+256 then true else
    if m^2 > k*n^2 then cones k u v m n z w i else
    wedge k u v z w m n 1 15 && (m^2 == k*n^2 || cones k u v x y m n i)

private def validate (k u v : ℕ) : Bool :=
  (if v == 0 then k == u^2 else u^2 == k*v^2+1) &&
    cones k u v 1 0 0 1 256

private def up (l : List ℕ) : ℕ := (l.map (· + 1)).prod

private lemma prime_lower {p r : ℕ} {l : List ℕ}
    (h : ∀ q ∈ l, p ≤ q ∧ q.Prime) (hr : r.Prime) (hd : r ∣ l.prod) :
    p ≤ r := by
  induction l with
  | nil => exact (hr.not_dvd_one hd).elim
  | cons a l ih =>
    obtain ⟨hpa,ha⟩ := h a (by simp)
    rcases hr.dvd_mul.mp (show r ∣ a*l.prod from hd) with h'|h'
    · exact ((Nat.prime_dvd_prime_iff_eq hr ha).mp h').symm ▸ hpa
    · exact ih (fun q hq => h q (by simp [hq])) h'

private lemma lower {p d : ℕ} {l : List ℕ}
    (h : ∀ q ∈ l, p ≤ q ∧ q.Prime) (hd : 2 ≤ d) (he : d ∣ l.prod) :
    p ≤ d := by
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  exact (prime_lower h hr (hrd.trans he)).trans (Nat.le_of_dvd (by omega) hrd)

private lemma ratio (d : ℕ) {l : List ℕ} (h : ∀ q ∈ l, d ≤ q) :
    up l * d^l.length ≤ l.prod * (d+1)^l.length := by
  induction l with
  | nil => simp [up]
  | cons a l ih =>
    have ha : (a+1)*d ≤ a*(d+1) := by nlinarith [h a (by simp)]
    have hb := ih (fun q hq => h q (by simp [hq]))
    rw [show up (a::l) = (a+1)*up l by simp [up], List.prod_cons, List.length_cons,
      pow_succ, pow_succ]
    convert Nat.mul_le_mul ha hb using 1 <;> ring

private lemma ratio4 (d : ℕ) {l : List ℕ} (hl : l.length ≤ 4)
    (h : ∀ q ∈ l, d ≤ q) : up l * d^4 ≤ l.prod * (d+1)^4 := by
  have aux := Nat.mul_le_mul (ratio d h)
    (Nat.pow_le_pow_left (Nat.le_succ d) (4-l.length))
  rwa [mul_assoc, mul_assoc l.prod, ← pow_add, ← pow_add, Nat.add_sub_of_le hl] at aux

private lemma first_spec {p d : ℕ} {l : List ℕ}
    (hp : p ∈ l) (h : ∀ q ∈ l, p ≤ q ∧ q.Prime)
    (hl : l.length ≤ 4) (hd : 3 ≤ d) (hle : d ≤ p) (i : ℕ) :
    firstDiv l.prod (up l) d i = 1 ∨ firstDiv l.prod (up l) d i = p := by
  induction i generalizing d with
  | zero =>
    have he := ratio4 d hl (fun q hq => hle.trans (h q hq).1)
    left; rw [firstDiv, if_neg (not_lt.mpr he)]
  | succ i ih =>
    rw [firstDiv]
    split
    next ht => exact Or.inr (le_antisymm hle (lower h (by omega) (Nat.dvd_of_mod_eq_zero ht)))
    next ht =>
      have hlt : d < p := by
        refine lt_of_le_of_ne hle ?_
        rintro rfl
        exact ht (Nat.mod_eq_zero_of_dvd (List.dvd_prod hp))
      exact ih (by omega) hlt

private lemma upper (l : List ℕ) : l.prod ≤ up l ∧ 0 < up l := by
  induction l with
  | nil => simp [up]
  | cons a l ih =>
    rw [show up (a::l) = (a+1)*up l by simp [up], List.prod_cons]
    exact ⟨Nat.mul_le_mul (by omega) ih.1, Nat.mul_pos (by omega) ih.2⟩

private lemma strip {p : ℕ} {l : List ℕ} (hl : l.length < 4) (hp : 3 ≤ p)
    (hpr : p.Prime) (h : ∀ q ∈ l, p ≤ q ∧ q.Prime)
    (ht : reject l.prod (up l) l.length = false) :
    reject (p::l).prod (up (p::l)) (p::l).length = false := by
  have hh : ∀ q ∈ p::l, p ≤ q ∧ q.Prime := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨le_rfl,hpr⟩
    · exact h q hq
  have he := first_spec (l := p::l) (by simp : p ∈ p::l) hh (by simp; omega)
    (le_refl 3) hp
    (min 4096 (8+6*(p::l).prod/(up (p::l)-(p::l).prod)))
  have hu : (p::l).prod < up (p::l) := by
    rw [show up (p::l) = (p+1)*up l by simp [up],List.prod_cons]
    exact (Nat.mul_le_mul_left p (upper l).1).trans_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self p) (upper l).2)
  rw [List.length_cons,reject,if_neg (not_le.mpr hu)]
  rcases he with he|he
  · simp only [he]; simp
  · have hp0 : p ≠ 0 := by omega
    simp only [he]
    simp [hp0, show up (p::l) = (p+1)*up l by simp [up],
      Nat.mul_div_cancel_left _ (by omega : 0 < p), ht]

private lemma good {p q r s b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hb : 1 < b) (he : 16*b = (p+1)*(q+1)*(r+1)*(s+1)) :
    test (2*(p*q*r*s)) (2*b-1) = false := by
  have hi : 3*4*5*6 ≤ p*q*r*s :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp3 (by omega)) (by omega)) (by omega)
  have h : reject [p,q,r,s].prod (up [p,q,r,s]) [p,q,r,s].length = false := by
    apply strip (by simp) hp3 hp
    · simp [hq,hr,hs]; omega
    apply strip (by simp) (by omega) hq
    · simp [hr,hs]; omega
    apply strip (by simp) (by omega) hr
    · simp [hs]; omega
    exact strip (by simp) (by omega) hs (by simp) rfl
  simp only [up,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    List.length_cons,List.length_nil,← mul_assoc] at h
  rw [test,show 8*(2*b-1+1) = 16*b by omega,he]
  simp [h,show ¬ 2*(p*q*r*s)<720 by omega,show (2*b-1)%2=1 by omega]
private def Safe (k u v X Y : ℕ) : Prop :=
  ∃ i : ℕ, orbit k u v X Y i = true

private lemma safe_step {k u v X Y : ℕ} (hs : Safe k u v X Y) (hx : X ≤ 2^451) :
    test X Y = true ∧ (v = 0 ∨ Safe k u v (u*X+k*v*Y) (v*X+u*Y)) := by
  obtain ⟨i,hi⟩ := hs
  cases i with
  | zero => simp [orbit] at hi
  | succ i =>
    rw [orbit] at hi
    simp only [Bool.or_eq_true, Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hi
    rcases hi with he|⟨he,hv|h⟩
    · omega
    · exact ⟨he,Or.inl hv⟩
    · exact ⟨he,Or.inr ⟨i,h⟩⟩

private lemma negative {k z w m n : ℕ} (hz : z^2 < k*w^2)
    (hm : m^2 ≤ k*n^2) (hn : 0 < n) :
    z*m < k*w*n := by
  have hk : 0 < k := by by_contra! he; interval_cases k; simp at hz
  have h := Nat.mul_lt_mul_of_pos_right hz (show 0 < k*n^2 by positivity)
  have he : (z*m)^2 < (k*w*n)^2 := by
    rw [show (z*m)^2 = z^2*m^2 by ring,
      show (k*w*n)^2 = k*w^2*(k*n^2) by ring]
    exact (Nat.mul_le_mul_left _ hm).trans_lt h
  exact lt_of_not_ge (fun h' => he.not_ge (Nat.pow_le_pow_left h' 2))

private lemma positive {k x y m n c d : ℕ} (hx : k*y^2 < x^2)
    (hm : k*n^2 ≤ m^2) :
    k*(y*c+n*d)^2 ≤ (x*c+m*d)^2 := by
  have hc : k*y*n ≤ x*m := by
    have he : (k*y*n)^2 ≤ (x*m)^2 := by
      convert Nat.mul_le_mul hx.le hm using 1 <;> ring
    exact le_of_not_gt (fun h' => he.not_gt (Nat.pow_lt_pow_left h' (by decide)))
  nlinarith only [Nat.mul_le_mul_right (c^2) hx.le,
    Nat.mul_le_mul_right (d^2) hm,Nat.mul_le_mul_right (c*d) hc]

private lemma sector_ok {k u v z w m n a b B i X Y C D E : ℕ}
    (hs : sector k u v z w m n a b i = true)
    (form : ∀ t, k*(w*a+n*t)^2 = (z*a+m*t)^2+C+D*t+E*t^2)
    (hl : b ≤ B) (hr : B < b+i)
    (hX : X = z*a+m*B) (hY : Y = w*a+n*B)
    (hb : X ≤ k*v+256) (he : k*Y^2+4 = X^2+k) :
    Safe k u v X Y := by
  induction i generalizing b with
  | zero => omega
  | succ i ih =>
    have hg : z*a+m*b ≤ k*v+256 := by
      rw [hX] at hb
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _).trans hb
    have hf : k*(w*a+n*b)^2+4 ≤ (z*a+m*b)^2+k := by
      rw [hX,hY,form] at he
      rw [form]
      have := Nat.mul_le_mul_left D hl
      have := Nat.mul_le_mul_left E (Nat.pow_le_pow_left hl 2)
      omega
    rw [sector, if_neg (not_lt.mpr hg),if_neg (not_lt.mpr hf), Bool.and_eq_true] at hs
    rcases hl.eq_or_lt with rfl|hlt
    · subst X Y
      have h := hs.1
      simp only [he,bne_self_eq_false,Bool.false_or] at h
      exact ⟨453,h⟩
    · exact ih hs.2 hlt (by omega)

private lemma wedge_ok {k u v z w m n a A B i X Y : ℕ}
    (hs : wedge k u v z w m n a i = true)
    (hz : z^2 < k*w^2) (hm : m^2 ≤ k*n^2) (hn : 0 < n)
    (hl : a ≤ A) (ha : 0 < A) (hmax : a+i = 16)
    (hX : X = z*A+m*B) (hY : Y = w*A+n*B)
    (hb : X ≤ k*v+256) (he : k*Y^2+4 = X^2+k) (hk : k < 256) :
    Safe k u v X Y := by
  obtain ⟨C,hC⟩ := Nat.exists_eq_add_of_le hz.le
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le (negative hz hm hn).le
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le hm
  have form : ∀ s t, k*(w*s+n*t)^2 =
      (z*s+m*t)^2 + C*s^2 + (2*D*s)*t + E*t^2 := by
    intro s t
    linear_combination s^2*hC + (2*s*t)*hD + t^2*hE
  have hf := he
  rw [hX,hY,form] at hf
  have hc : 0 < C := by omega
  have hd : 0 < D := by have := negative hz hm hn; omega
  have hlt : A < 16 := by
    have := Nat.le_mul_of_pos_left (A^2) hc
    nlinarith only [show A^2 < 256 by omega]
  have hbt : B < 256 := by
    have := Nat.le_mul_of_pos_left B (show 0 < 2*D*A by positivity)
    omega
  induction i generalizing a with
  | zero => omega
  | succ i ih =>
    have hh : k*(w*a)^2+4 ≤ (z*a)^2+k := by
      have := form a 0
      simp at this
      have := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hl 2)
      omega
    rw [wedge,if_neg (not_lt.mpr hh),Bool.and_eq_true] at hs
    rcases hl.eq_or_lt with rfl|hlt'
    · exact sector_ok hs.1 (form a) (Nat.zero_le B) hbt hX hY hb he
    · exact ih hs.2 hlt' (by omega)
private lemma cones_ok {k u v x y z w a b i X Y : ℕ}
    (hs : cones k u v x y z w i = true)
    (hx : k*y^2 < x^2) (hz : z^2 < k*w^2)
    (hX : X = x*a+z*b) (hY : Y = y*a+w*b)
    (hb : X ≤ k*v+256) (he : k*Y^2+4 = X^2+k) (hk : k < 256) (hk' : 4 < k) :
    Safe k u v X Y := by
  induction i generalizing x y z w a b with
  | zero => simp [cones] at hs
  | succ i ih =>
    have hpos : X^2 < k*Y^2 := by omega
    have hq {m n c d : ℕ} (hm : k*n^2 ≤ m^2)
        (hmx : X = x*c+m*d) (hmy : Y = y*c+n*d) : False := by
      rw [hmx,hmy] at hpos
      exact hpos.not_ge (positive hx hm)
    have hb' : 0 < b := by
      by_contra! e
      have : b = 0 := by omega
      apply hq (c:=a) (d:=0) hx.le <;> simp_all only [Nat.mul_zero,Nat.add_zero]
    have hbound : z ≤ k*v+256 :=
      (Nat.le_mul_of_pos_right z hb').trans (by omega)
    have hn : 0 < y+w := by
      have hw : 0 < w := by
        by_contra! ee
        rw [show w = 0 by omega] at hz
        simp at hz
      omega
    rw [cones,if_neg (not_lt.mpr hbound)] at hs
    rcases le_or_gt ((x+z)^2) (k*(y+w)^2) with hm|hm
    · rw [if_neg (not_lt.mpr hm),Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hs
      rcases lt_or_ge a b with hab|hab
      · refine wedge_ok (A:=b-a) (B:=a) hs.1 hz hm hn (by omega) (by omega) rfl ?_ ?_ hb he hk
        · rw [hX]; zify [hab.le]; ring
        · rw [hY]; zify [hab.le]; ring
      have ex : X = x*(a-b)+(x+z)*b := by rw [hX]; zify [hab]; ring
      have ey : Y = y*(a-b)+(y+w)*b := by rw [hY]; zify [hab]; ring
      rcases hs.2 with h|h
      · exact (hq h.ge ex ey).elim
      exact ih h hx (lt_of_le_of_ne hm (fun heq =>
        hq heq.ge ex ey)) ex ey
    · rw [if_pos hm] at hs
      rcases lt_or_ge a b with hab|hab
      · refine ih (a:=a) (b:=b-a) hs hm hz ?_ ?_
        · rw [hX]; zify [hab.le]; ring
        · rw [hY]; zify [hab.le]; ring
      exfalso
      apply hq (c:=a-b) (d:=b) hm.le
      · rw [hX]; zify [hab]; ring
      · rw [hY]; zify [hab]; ring

private lemma down {k u v X Y : ℕ} (unit : u^2 = k*v^2+1)
    (hk : 4 < k) (hv : 0 < v) (he : k*Y^2+4 = X^2+k) (large : k*v+256 < X) :
    ∃ x y : ℕ, x < X ∧ k*y^2+4 = x^2+k ∧ X = u*x+k*v*y ∧ Y = v*x+u*y := by
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro e; rw [e] at unit; simp at unit)
  have h₁ : k*v*Y ≤ u*X := by
    have hp : (k*v*Y)^2 ≤ (u*X)^2 := by
      have h := Nat.pow_le_pow_left (show k*v ≤ X by omega) 2
      nlinarith only [h, Nat.zero_le (k*v^2),
        congrArg (· * X^2) unit, congrArg (· * (k*v^2)) he]
    exact le_of_not_gt (fun hh => hp.not_gt (Nat.pow_lt_pow_left hh (by decide)))
  have h₂ : v*X ≤ u*Y := by
    have hp : (v*X)^2 ≤ (u*Y)^2 := by
      have hh := Nat.mul_le_mul_left (v^2) (show X^2 ≤ k*Y^2 by omega)
      nlinarith only [hh, Nat.zero_le (Y^2), congrArg (· * Y^2) unit]
    exact le_of_not_gt (fun hh => hp.not_gt (Nat.pow_lt_pow_left hh (by decide)))
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le h₂
  have ex : X = u*x+k*v*y := by
    linear_combination u*hx + (k*v)*hy - X*unit
  have ey : Y = v*x+u*y := by
    linear_combination v*hx + u*hy - Y*unit
  refine ⟨x,y,?_,?_,ex,ey⟩
  · have h : 2 ≤ u := by nlinarith [show 0 < k*v^2 by positivity]
    have := Nat.mul_le_mul_right x h
    omega
  · rw [ex,ey] at he
    linear_combination he + x^2*unit - (k*y^2)*unit
private lemma safe_of_validate {k u v : ℕ} (hr : validate k u v = true)
    (hk : 4 < k) (hk' : k < 256) {X Y : ℕ} (hX : X ≤ 2^451)
    (he : k*Y^2+4 = X^2+k) :
    Safe k u v X Y := by
  rw [validate,Bool.and_eq_true] at hr
  induction X using Nat.strong_induction_on generalizing Y with
  | h X ih =>
    by_cases hb : X ≤ k*v+256
    · exact cones_ok (a:=X) (b:=Y) hr.2 (by simp) (by simp; omega)
        (by simp) (by simp) hb he hk' hk
    have hv : v ≠ 0 := by
      intro e
      have h : k = u^2 := by simpa [e] using hr.1
      have hl : X < u*Y := by
        by_contra! hle
        have hh := Nat.pow_le_pow_left hle 2
        rw [mul_pow,← h] at hh
        omega
      have hh := Nat.pow_le_pow_left hl 2
      rw [mul_pow,← h] at hh
      nlinarith
    have unit : u^2 = k*v^2+1 := by simpa [hv] using hr.1
    obtain ⟨x,y,hx,he',ex,ey⟩ := down unit hk (Nat.pos_of_ne_zero hv) he (by omega)
    have h := safe_step (ih x hx (Y:=y) (by omega) he') (by omega)
    rw [ex,ey]
    exact h.2.resolve_left hv

private def bound (k : ℕ) : Prop :=
  ∀ X Y : ℕ, X ≤ 2^451 → k*Y^2+4 = X^2+k → test X Y = true

private lemma certify {k u v : ℕ} (hr : validate k u v = true)
    (hk : 4 < k) (hk' : k < 256) : bound k := by
  intro X Y hX he
  exact (safe_step (safe_of_validate hr hk hk' hX he) hX).1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case5 : bound 5 :=
  certify (u:=9) (v:=4) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case6 : bound 6 :=
  certify (u:=5) (v:=2) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case7 : bound 7 :=
  certify (u:=8) (v:=3) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case8 : bound 8 :=
  certify (u:=3) (v:=1) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case9 : bound 9 :=
  certify (u:=3) (v:=0) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case10 : bound 10 :=
  certify (u:=19) (v:=6) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case11 : bound 11 :=
  certify (u:=10) (v:=3) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case12 : bound 12 :=
  certify (u:=7) (v:=2) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case13 : bound 13 :=
  certify (u:=649) (v:=180) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case14 : bound 14 :=
  certify (u:=15) (v:=4) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case15 : bound 15 :=
  certify (u:=4) (v:=1) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case16 : bound 16 :=
  certify (u:=4) (v:=0) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case17 : bound 17 :=
  certify (u:=33) (v:=8) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case18 : bound 18 :=
  certify (u:=17) (v:=4) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case19 : bound 19 :=
  certify (u:=170) (v:=39) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case20 : bound 20 :=
  certify (u:=9) (v:=2) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case21 : bound 21 :=
  certify (u:=55) (v:=12) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case22 : bound 22 :=
  certify (u:=197) (v:=42) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case23 : bound 23 :=
  certify (u:=24) (v:=5) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case24 : bound 24 :=
  certify (u:=5) (v:=1) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case25 : bound 25 :=
  certify (u:=5) (v:=0) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case26 : bound 26 :=
  certify (u:=51) (v:=10) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case27 : bound 27 :=
  certify (u:=26) (v:=5) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case28 : bound 28 :=
  certify (u:=127) (v:=24) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case29 : bound 29 :=
  certify (u:=9801) (v:=1820) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case30 : bound 30 :=
  certify (u:=11) (v:=2) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case31 : bound 31 :=
  certify (u:=1520) (v:=273) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case32 : bound 32 :=
  certify (u:=17) (v:=3) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case33 : bound 33 :=
  certify (u:=23) (v:=4) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case34 : bound 34 :=
  certify (u:=35) (v:=6) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case35 : bound 35 :=
  certify (u:=6) (v:=1) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case36 : bound 36 :=
  certify (u:=6) (v:=0) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case37 : bound 37 :=
  certify (u:=73) (v:=12) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case38 : bound 38 :=
  certify (u:=37) (v:=6) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case39 : bound 39 :=
  certify (u:=25) (v:=4) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case40 : bound 40 :=
  certify (u:=19) (v:=3) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case41 : bound 41 :=
  certify (u:=2049) (v:=320) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case42 : bound 42 :=
  certify (u:=13) (v:=2) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case43 : bound 43 :=
  certify (u:=3482) (v:=531) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case44 : bound 44 :=
  certify (u:=199) (v:=30) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case45 : bound 45 :=
  certify (u:=161) (v:=24) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case46 : bound 46 :=
  certify (u:=24335) (v:=3588) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case47 : bound 47 :=
  certify (u:=48) (v:=7) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case48 : bound 48 :=
  certify (u:=7) (v:=1) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case49 : bound 49 :=
  certify (u:=7) (v:=0) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case50 : bound 50 :=
  certify (u:=99) (v:=14) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case51 : bound 51 :=
  certify (u:=50) (v:=7) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case52 : bound 52 :=
  certify (u:=649) (v:=90) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case53 : bound 53 :=
  certify (u:=66249) (v:=9100) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case54 : bound 54 :=
  certify (u:=485) (v:=66) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case55 : bound 55 :=
  certify (u:=89) (v:=12) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case56 : bound 56 :=
  certify (u:=15) (v:=2) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case57 : bound 57 :=
  certify (u:=151) (v:=20) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case58 : bound 58 :=
  certify (u:=19603) (v:=2574) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case59 : bound 59 :=
  certify (u:=530) (v:=69) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case60 : bound 60 :=
  certify (u:=31) (v:=4) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case61 : bound 61 :=
  certify (u:=1766319049) (v:=226153980) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case62 : bound 62 :=
  certify (u:=63) (v:=8) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case63 : bound 63 :=
  certify (u:=8) (v:=1) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case64 : bound 64 :=
  certify (u:=8) (v:=0) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case65 : bound 65 :=
  certify (u:=129) (v:=16) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case66 : bound 66 :=
  certify (u:=65) (v:=8) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case67 : bound 67 :=
  certify (u:=48842) (v:=5967) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case68 : bound 68 :=
  certify (u:=33) (v:=4) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case69 : bound 69 :=
  certify (u:=7775) (v:=936) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case70 : bound 70 :=
  certify (u:=251) (v:=30) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case71 : bound 71 :=
  certify (u:=3480) (v:=413) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case72 : bound 72 :=
  certify (u:=17) (v:=2) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case73 : bound 73 :=
  certify (u:=2281249) (v:=267000) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case74 : bound 74 :=
  certify (u:=3699) (v:=430) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case75 : bound 75 :=
  certify (u:=26) (v:=3) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case76 : bound 76 :=
  certify (u:=57799) (v:=6630) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case77 : bound 77 :=
  certify (u:=351) (v:=40) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case78 : bound 78 :=
  certify (u:=53) (v:=6) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case79 : bound 79 :=
  certify (u:=80) (v:=9) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case80 : bound 80 :=
  certify (u:=9) (v:=1) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case81 : bound 81 :=
  certify (u:=9) (v:=0) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case82 : bound 82 :=
  certify (u:=163) (v:=18) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case83 : bound 83 :=
  certify (u:=82) (v:=9) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case84 : bound 84 :=
  certify (u:=55) (v:=6) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case85 : bound 85 :=
  certify (u:=285769) (v:=30996) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case86 : bound 86 :=
  certify (u:=10405) (v:=1122) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case87 : bound 87 :=
  certify (u:=28) (v:=3) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case88 : bound 88 :=
  certify (u:=197) (v:=21) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case89 : bound 89 :=
  certify (u:=500001) (v:=53000) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case90 : bound 90 :=
  certify (u:=19) (v:=2) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case91 : bound 91 :=
  certify (u:=1574) (v:=165) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case92 : bound 92 :=
  certify (u:=1151) (v:=120) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case93 : bound 93 :=
  certify (u:=12151) (v:=1260) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case94 : bound 94 :=
  certify (u:=2143295) (v:=221064) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case95 : bound 95 :=
  certify (u:=39) (v:=4) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case96 : bound 96 :=
  certify (u:=49) (v:=5) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case97 : bound 97 :=
  certify (u:=62809633) (v:=6377352) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case98 : bound 98 :=
  certify (u:=99) (v:=10) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case99 : bound 99 :=
  certify (u:=10) (v:=1) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case100 : bound 100 :=
  certify (u:=10) (v:=0) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case101 : bound 101 :=
  certify (u:=201) (v:=20) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case102 : bound 102 :=
  certify (u:=101) (v:=10) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case103 : bound 103 :=
  certify (u:=227528) (v:=22419) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case104 : bound 104 :=
  certify (u:=51) (v:=5) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case105 : bound 105 :=
  certify (u:=41) (v:=4) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case106 : bound 106 :=
  certify (u:=32080051) (v:=3115890) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case107 : bound 107 :=
  certify (u:=962) (v:=93) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case108 : bound 108 :=
  certify (u:=1351) (v:=130) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case109 : bound 109 :=
  certify (u:=158070671986249) (v:=15140424455100) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case110 : bound 110 :=
  certify (u:=21) (v:=2) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case111 : bound 111 :=
  certify (u:=295) (v:=28) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case112 : bound 112 :=
  certify (u:=127) (v:=12) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case113 : bound 113 :=
  certify (u:=1204353) (v:=113296) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case114 : bound 114 :=
  certify (u:=1025) (v:=96) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case115 : bound 115 :=
  certify (u:=1126) (v:=105) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case116 : bound 116 :=
  certify (u:=9801) (v:=910) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case117 : bound 117 :=
  certify (u:=649) (v:=60) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case118 : bound 118 :=
  certify (u:=306917) (v:=28254) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case119 : bound 119 :=
  certify (u:=120) (v:=11) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case120 : bound 120 :=
  certify (u:=11) (v:=1) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case121 : bound 121 :=
  certify (u:=11) (v:=0) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case122 : bound 122 :=
  certify (u:=243) (v:=22) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case123 : bound 123 :=
  certify (u:=122) (v:=11) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case124 : bound 124 :=
  certify (u:=4620799) (v:=414960) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case125 : bound 125 :=
  certify (u:=930249) (v:=83204) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case126 : bound 126 :=
  certify (u:=449) (v:=40) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case127 : bound 127 :=
  certify (u:=4730624) (v:=419775) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case128 : bound 128 :=
  certify (u:=577) (v:=51) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case129 : bound 129 :=
  certify (u:=16855) (v:=1484) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case130 : bound 130 :=
  certify (u:=6499) (v:=570) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case131 : bound 131 :=
  certify (u:=10610) (v:=927) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case132 : bound 132 :=
  certify (u:=23) (v:=2) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case133 : bound 133 :=
  certify (u:=2588599) (v:=224460) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case134 : bound 134 :=
  certify (u:=145925) (v:=12606) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case135 : bound 135 :=
  certify (u:=244) (v:=21) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case136 : bound 136 :=
  certify (u:=35) (v:=3) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case137 : bound 137 :=
  certify (u:=6083073) (v:=519712) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case138 : bound 138 :=
  certify (u:=47) (v:=4) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case139 : bound 139 :=
  certify (u:=77563250) (v:=6578829) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case140 : bound 140 :=
  certify (u:=71) (v:=6) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case141 : bound 141 :=
  certify (u:=95) (v:=8) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case142 : bound 142 :=
  certify (u:=143) (v:=12) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case143 : bound 143 :=
  certify (u:=12) (v:=1) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case144 : bound 144 :=
  certify (u:=12) (v:=0) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case145 : bound 145 :=
  certify (u:=289) (v:=24) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case146 : bound 146 :=
  certify (u:=145) (v:=12) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case147 : bound 147 :=
  certify (u:=97) (v:=8) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case148 : bound 148 :=
  certify (u:=73) (v:=6) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case149 : bound 149 :=
  certify (u:=25801741449) (v:=2113761020) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case150 : bound 150 :=
  certify (u:=49) (v:=4) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case151 : bound 151 :=
  certify (u:=1728148040) (v:=140634693) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case152 : bound 152 :=
  certify (u:=37) (v:=3) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case153 : bound 153 :=
  certify (u:=2177) (v:=176) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case154 : bound 154 :=
  certify (u:=21295) (v:=1716) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case155 : bound 155 :=
  certify (u:=249) (v:=20) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case156 : bound 156 :=
  certify (u:=25) (v:=2) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case157 : bound 157 :=
  certify (u:=46698728731849) (v:=3726964292220) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case158 : bound 158 :=
  certify (u:=7743) (v:=616) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case159 : bound 159 :=
  certify (u:=1324) (v:=105) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case160 : bound 160 :=
  certify (u:=721) (v:=57) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case161 : bound 161 :=
  certify (u:=11775) (v:=928) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case162 : bound 162 :=
  certify (u:=19601) (v:=1540) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case163 : bound 163 :=
  certify (u:=64080026) (v:=5019135) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case164 : bound 164 :=
  certify (u:=2049) (v:=160) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case165 : bound 165 :=
  certify (u:=1079) (v:=84) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case166 : bound 166 :=
  certify (u:=1700902565) (v:=132015642) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case167 : bound 167 :=
  certify (u:=168) (v:=13) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case168 : bound 168 :=
  certify (u:=13) (v:=1) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case169 : bound 169 :=
  certify (u:=13) (v:=0) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case170 : bound 170 :=
  certify (u:=339) (v:=26) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case171 : bound 171 :=
  certify (u:=170) (v:=13) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case172 : bound 172 :=
  certify (u:=24248647) (v:=1848942) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case173 : bound 173 :=
  certify (u:=2499849) (v:=190060) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case174 : bound 174 :=
  certify (u:=1451) (v:=110) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case175 : bound 175 :=
  certify (u:=2024) (v:=153) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case176 : bound 176 :=
  certify (u:=199) (v:=15) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case177 : bound 177 :=
  certify (u:=62423) (v:=4692) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case178 : bound 178 :=
  certify (u:=1601) (v:=120) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case179 : bound 179 :=
  certify (u:=4190210) (v:=313191) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case180 : bound 180 :=
  certify (u:=161) (v:=12) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case181 : bound 181 :=
  certify (u:=2469645423824185801) (v:=183567298683461940) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case182 : bound 182 :=
  certify (u:=27) (v:=2) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case183 : bound 183 :=
  certify (u:=487) (v:=36) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case184 : bound 184 :=
  certify (u:=24335) (v:=1794) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case185 : bound 185 :=
  certify (u:=9249) (v:=680) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case186 : bound 186 :=
  certify (u:=7501) (v:=550) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case187 : bound 187 :=
  certify (u:=1682) (v:=123) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case188 : bound 188 :=
  certify (u:=4607) (v:=336) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case189 : bound 189 :=
  certify (u:=55) (v:=4) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case190 : bound 190 :=
  certify (u:=52021) (v:=3774) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case191 : bound 191 :=
  certify (u:=8994000) (v:=650783) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case192 : bound 192 :=
  certify (u:=97) (v:=7) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case193 : bound 193 :=
  certify (u:=6224323426849) (v:=448036604040) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case194 : bound 194 :=
  certify (u:=195) (v:=14) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case195 : bound 195 :=
  certify (u:=14) (v:=1) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case196 : bound 196 :=
  certify (u:=14) (v:=0) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case197 : bound 197 :=
  certify (u:=393) (v:=28) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case198 : bound 198 :=
  certify (u:=197) (v:=14) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case199 : bound 199 :=
  certify (u:=16266196520) (v:=1153080099) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case200 : bound 200 :=
  certify (u:=99) (v:=7) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case201 : bound 201 :=
  certify (u:=515095) (v:=36332) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case202 : bound 202 :=
  certify (u:=19731763) (v:=1388322) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case203 : bound 203 :=
  certify (u:=57) (v:=4) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case204 : bound 204 :=
  certify (u:=4999) (v:=350) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case205 : bound 205 :=
  certify (u:=39689) (v:=2772) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case206 : bound 206 :=
  certify (u:=59535) (v:=4148) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case207 : bound 207 :=
  certify (u:=1151) (v:=80) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case208 : bound 208 :=
  certify (u:=649) (v:=45) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case209 : bound 209 :=
  certify (u:=46551) (v:=3220) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case210 : bound 210 :=
  certify (u:=29) (v:=2) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case211 : bound 211 :=
  certify (u:=278354373650) (v:=19162705353) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case212 : bound 212 :=
  certify (u:=66249) (v:=4550) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case213 : bound 213 :=
  certify (u:=194399) (v:=13320) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case214 : bound 214 :=
  certify (u:=695359189925) (v:=47533775646) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case215 : bound 215 :=
  certify (u:=44) (v:=3) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case216 : bound 216 :=
  certify (u:=485) (v:=33) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case217 : bound 217 :=
  certify (u:=3844063) (v:=260952) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case218 : bound 218 :=
  certify (u:=126003) (v:=8534) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case219 : bound 219 :=
  certify (u:=74) (v:=5) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case220 : bound 220 :=
  certify (u:=89) (v:=6) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case221 : bound 221 :=
  certify (u:=1665) (v:=112) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case222 : bound 222 :=
  certify (u:=149) (v:=10) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case223 : bound 223 :=
  certify (u:=224) (v:=15) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case224 : bound 224 :=
  certify (u:=15) (v:=1) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case225 : bound 225 :=
  certify (u:=15) (v:=0) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case226 : bound 226 :=
  certify (u:=451) (v:=30) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case227 : bound 227 :=
  certify (u:=226) (v:=15) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case228 : bound 228 :=
  certify (u:=151) (v:=10) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case229 : bound 229 :=
  certify (u:=5848201) (v:=386460) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case230 : bound 230 :=
  certify (u:=91) (v:=6) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case231 : bound 231 :=
  certify (u:=76) (v:=5) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case232 : bound 232 :=
  certify (u:=19603) (v:=1287) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case233 : bound 233 :=
  certify (u:=1072400673) (v:=70255304) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case234 : bound 234 :=
  certify (u:=5201) (v:=340) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case235 : bound 235 :=
  certify (u:=46) (v:=3) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case236 : bound 236 :=
  certify (u:=561799) (v:=36570) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case237 : bound 237 :=
  certify (u:=228151) (v:=14820) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case238 : bound 238 :=
  certify (u:=11663) (v:=756) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case239 : bound 239 :=
  certify (u:=6195120) (v:=400729) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case240 : bound 240 :=
  certify (u:=31) (v:=2) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case241 : bound 241 :=
  certify (u:=10085143557001249) (v:=649641205044600) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case242 : bound 242 :=
  certify (u:=19601) (v:=1260) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case243 : bound 243 :=
  certify (u:=70226) (v:=4505) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case244 : bound 244 :=
  certify (u:=1766319049) (v:=113076990) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case245 : bound 245 :=
  certify (u:=51841) (v:=3312) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case246 : bound 246 :=
  certify (u:=88805) (v:=5662) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case247 : bound 247 :=
  certify (u:=85292) (v:=5427) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case248 : bound 248 :=
  certify (u:=63) (v:=4) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case249 : bound 249 :=
  certify (u:=8553815) (v:=542076) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case250 : bound 250 :=
  certify (u:=39480499) (v:=2496966) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case251 : bound 251 :=
  certify (u:=3674890) (v:=231957) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case252 : bound 252 :=
  certify (u:=127) (v:=8) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case253 : bound 253 :=
  certify (u:=3222617399) (v:=202604220) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case254 : bound 254 :=
  certify (u:=255) (v:=16) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem case255 : bound 255 :=
  certify (u:=16) (v:=1) (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private lemma checked (k : ℕ) (hk : 4 < k) (hk' : k < 256) : bound k := by
  interval_cases k
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case11
  · exact case12
  · exact case13
  · exact case14
  · exact case15
  · exact case16
  · exact case17
  · exact case18
  · exact case19
  · exact case20
  · exact case21
  · exact case22
  · exact case23
  · exact case24
  · exact case25
  · exact case26
  · exact case27
  · exact case28
  · exact case29
  · exact case30
  · exact case31
  · exact case32
  · exact case33
  · exact case34
  · exact case35
  · exact case36
  · exact case37
  · exact case38
  · exact case39
  · exact case40
  · exact case41
  · exact case42
  · exact case43
  · exact case44
  · exact case45
  · exact case46
  · exact case47
  · exact case48
  · exact case49
  · exact case50
  · exact case51
  · exact case52
  · exact case53
  · exact case54
  · exact case55
  · exact case56
  · exact case57
  · exact case58
  · exact case59
  · exact case60
  · exact case61
  · exact case62
  · exact case63
  · exact case64
  · exact case65
  · exact case66
  · exact case67
  · exact case68
  · exact case69
  · exact case70
  · exact case71
  · exact case72
  · exact case73
  · exact case74
  · exact case75
  · exact case76
  · exact case77
  · exact case78
  · exact case79
  · exact case80
  · exact case81
  · exact case82
  · exact case83
  · exact case84
  · exact case85
  · exact case86
  · exact case87
  · exact case88
  · exact case89
  · exact case90
  · exact case91
  · exact case92
  · exact case93
  · exact case94
  · exact case95
  · exact case96
  · exact case97
  · exact case98
  · exact case99
  · exact case100
  · exact case101
  · exact case102
  · exact case103
  · exact case104
  · exact case105
  · exact case106
  · exact case107
  · exact case108
  · exact case109
  · exact case110
  · exact case111
  · exact case112
  · exact case113
  · exact case114
  · exact case115
  · exact case116
  · exact case117
  · exact case118
  · exact case119
  · exact case120
  · exact case121
  · exact case122
  · exact case123
  · exact case124
  · exact case125
  · exact case126
  · exact case127
  · exact case128
  · exact case129
  · exact case130
  · exact case131
  · exact case132
  · exact case133
  · exact case134
  · exact case135
  · exact case136
  · exact case137
  · exact case138
  · exact case139
  · exact case140
  · exact case141
  · exact case142
  · exact case143
  · exact case144
  · exact case145
  · exact case146
  · exact case147
  · exact case148
  · exact case149
  · exact case150
  · exact case151
  · exact case152
  · exact case153
  · exact case154
  · exact case155
  · exact case156
  · exact case157
  · exact case158
  · exact case159
  · exact case160
  · exact case161
  · exact case162
  · exact case163
  · exact case164
  · exact case165
  · exact case166
  · exact case167
  · exact case168
  · exact case169
  · exact case170
  · exact case171
  · exact case172
  · exact case173
  · exact case174
  · exact case175
  · exact case176
  · exact case177
  · exact case178
  · exact case179
  · exact case180
  · exact case181
  · exact case182
  · exact case183
  · exact case184
  · exact case185
  · exact case186
  · exact case187
  · exact case188
  · exact case189
  · exact case190
  · exact case191
  · exact case192
  · exact case193
  · exact case194
  · exact case195
  · exact case196
  · exact case197
  · exact case198
  · exact case199
  · exact case200
  · exact case201
  · exact case202
  · exact case203
  · exact case204
  · exact case205
  · exact case206
  · exact case207
  · exact case208
  · exact case209
  · exact case210
  · exact case211
  · exact case212
  · exact case213
  · exact case214
  · exact case215
  · exact case216
  · exact case217
  · exact case218
  · exact case219
  · exact case220
  · exact case221
  · exact case222
  · exact case223
  · exact case224
  · exact case225
  · exact case226
  · exact case227
  · exact case228
  · exact case229
  · exact case230
  · exact case231
  · exact case232
  · exact case233
  · exact case234
  · exact case235
  · exact case236
  · exact case237
  · exact case238
  · exact case239
  · exact case240
  · exact case241
  · exact case242
  · exact case243
  · exact case244
  · exact case245
  · exact case246
  · exact case247
  · exact case248
  · exact case249
  · exact case250
  · exact case251
  · exact case252
  · exact case253
  · exact case254
  · exact case255

end OrdowskiFour

open OrdowskiFour

theorem OMA.solution : OMA.R_OeisA224_conjecture_R2_H3_R1.H1 := by
  intro p q r s b k hp hq hr hs hp3 hpq hqr hrs hb hk hk' hn he hw
  have hg := good hp hq hr hs hp3 hpq hqr hrs hb he
  have hm : 2*(p*q*r*s) ≤ 2^451 := by omega
  have ht : k*(2*b-1)^2+4 = (2*(p*q*r*s))^2+k := by
    zify [show 1 ≤ b by omega,show 1 ≤ 2*b by omega] at hw ⊢
    nlinarith only [hw]
  have ht' := checked k hk hk' _ _ hm ht
  simp [hg] at ht'
