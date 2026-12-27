import OMAStatements.S_oeis_a225106

-- Credit: @ijointables

/-!
# A225106 by parity and the position of the square

The unit and two-square cases are settled by elementary means. After removing
shared exponent factors, separate the odd square on the left of a difference,
the gap four, the two odd exponents, and the remaining square case.

Statement credit @luciusacarr. The elementary coprimality argument is adapted
from @NONO6202, Left to Solve #207689 (Apache 2.0).
-/

/-!
For the difference with base 3, solve the two positive definite
norm forms. A small lattice point represents the prime, its odd power
recovers the unique primitive representation up to signs, and the
two coefficient divisibilities force a contradiction.
-/
namespace SmallNorm

private lemma small_pair {q : ℕ} (hq : q.Prime) (X Y : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ u^2 < q ∧ v^2 < q ∧
      (u : ZMod q) * Y = v * (X : ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  let f : Fin (q.sqrt+1) × Fin (q.sqrt+1) → ZMod q :=
    fun p => p.1.val * (Y : ZMod q) - p.2.val * (X : ZMod q)
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact Nat.lt_succ_sqrt q)
  have bd (i j : Fin (q.sqrt+1)) : ((i.val : ℤ) - j.val)^2 < (q : ℤ) := by
    have hs : q.sqrt * q.sqrt < q :=
      lt_of_le_of_ne (Nat.sqrt_le q) (fun h => hq.not_isSquare ⟨q.sqrt,h.symm⟩)
    have h : (q.sqrt : ℤ) * q.sqrt < q := by exact_mod_cast hs
    have l : 0 ≤ (q.sqrt : ℤ) - (i.val - (j.val : ℤ)) := by omega
    have r : 0 ≤ (q.sqrt : ℤ) + (i.val - (j.val : ℤ)) := by omega
    nlinarith [mul_nonneg l r]
  refine ⟨a.val - (c.val : ℤ),b.val - (d.val : ℤ), ?_, bd a c, bd b d, ?_⟩
  · by_contra! h
    apply hne
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · dsimp [f] at e
    push_cast
    linear_combination e

private lemma small_multiple {q : ℕ} {r X Y : ℤ} (hq : q.Prime)
    (hr : r = 1 ∨ r = 2) (hy : ¬ (q : ℤ) ∣ Y)
    (he : (q : ℤ) ∣ r*X^2+3*Y^2) :
    ∃ u v t : ℤ, 0 < t ∧ t < r+3 ∧ r*u^2+3*v^2=t*q := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨u,v,ne,bu,bv,e⟩ := small_pair hq X Y
  have hd : (q : ℤ) ∣ r*u^2+3*v^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at he hy ⊢
    push_cast at he ⊢
    apply (mul_eq_zero.mp (show ((r : ZMod q)*u^2+3*v^2)*(Y : ZMod q)^2 = 0 from ?_)).resolve_right
      (pow_ne_zero _ hy)
    linear_combination (r : ZMod q)*(u*Y+v*X)*e + (v : ZMod q)^2*he
  obtain ⟨t,ht⟩ := hd
  have hpos : (0:ℤ) < q := by exact_mod_cast hq.pos
  refine ⟨u,v,t,?_,?_,ht.trans (mul_comm _ _)⟩
  · apply pos_of_mul_pos_right _ hpos.le
    rw [← ht]
    rcases hr with rfl|rfl <;> rcases ne with h|h <;> nlinarith [sq_pos_of_ne_zero h]
  · apply lt_of_mul_lt_mul_left _ hpos.le
    rw [← ht]
    rcases hr with rfl|rfl <;> linarith

private lemma sq16 (u : ℤ) : u^2%16=0 ∨ u^2%16=1 ∨ u^2%16=4 ∨ u^2%16=9 := by
  have he : u^2 ≡ (u%16)^2 [ZMOD 16] := Int.ModEq.pow 2 (by simp [Int.ModEq])
  change u^2%16 = _ at he
  rw [he]
  have h := Int.emod_nonneg u (by decide : (16:ℤ) ≠ 0)
  have h' := Int.emod_lt_of_pos u (by decide : (0:ℤ) < 16)
  interval_cases u % 16 <;> decide

lemma rep {q : ℕ} {r X Y : ℤ} (hq : q.Prime) (oq : Odd q)
    (hr : r = 1 ∨ r = 2) (h8 : r = 2 → q%8 = 3)
    (hy : ¬ (q : ℤ) ∣ Y) (he : (q : ℤ) ∣ r*X^2+3*Y^2) :
    ∃ u v : ℤ, r*u^2+3*v^2=q := by
  obtain ⟨u,v,t,lt,gt,eq⟩ := small_multiple hq hr hy he
  have su := sq16 u
  have sv := sq16 v
  have odd := oq.not_two_dvd_nat
  rcases hr with rfl|rfl
  · interval_cases t
    · exact ⟨u,v,by linarith⟩
    · omega
    · have h : (3:ℤ) ∣ u :=
        (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow
          (show (3:ℤ) ∣ u^2 by omega)
      obtain ⟨w,rfl⟩ := h
      exact ⟨v,w,by linarith⟩
  · specialize h8 rfl
    interval_cases t
    · exact ⟨u,v,by linarith⟩
    · omega
    · omega
    · have hu : (2:ℤ) ∣ u :=
        (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow
          (show (2:ℤ) ∣ u^2 by omega)
      have hv : (2:ℤ) ∣ v :=
        (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow
          (show (2:ℤ) ∣ v^2 by omega)
      obtain ⟨i,rfl⟩ := hu
      obtain ⟨j,rfl⟩ := hv
      exact ⟨i,j,by linarith⟩

end SmallNorm


namespace SmallNorm

private lemma vanish {Q r f g : ℤ} (hQ : 0 < Q) (hr : 0 < r)
    (h : 3*r*f^2 + g^2 = Q^2) (hd : Q ∣ f) : f = 0 := by
  obtain ⟨d,rfl⟩ := hd
  by_cases hz : d = 0
  · simp [hz]
  have h1 : 1 ≤ d^2 := by have := sq_pos_of_ne_zero hz; omega
  have h2 : Q^2 ≤ (Q*d)^2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) h1
  have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ r by omega) (sq_nonneg (Q*d))
  nlinarith [sq_nonneg g]

set_option maxHeartbeats 600000 in
lemma unique {q b : ℕ} (hq : q.Prime) {r X Y U V : ℤ}
    (hr : 0 < r) (hqr : ¬ (q:ℤ) ∣ r) (h2 : ¬ (q:ℤ) ∣ 2)
    (hx : ¬ (q:ℤ) ∣ X) (hv : ¬ (q:ℤ) ∣ V)
    (h : r*X^2+3*Y^2=(q:ℤ)^b) (h' : r*U^2+3*V^2=(q:ℤ)^b) :
    U^2=X^2 ∧ V^2=Y^2 := by
  have pr := Nat.prime_iff_prime_int.mp hq
  have hQ : 0 < (q:ℤ)^b := pow_pos (by exact_mod_cast hq.pos) _
  have iden : r*((X*V-Y*U)*(X*V+Y*U)) = (q:ℤ)^b*(V^2-Y^2) := by
    linear_combination V^2*h - Y^2*h'
  have hd := pr.pow_dvd_of_dvd_mul_left b hqr (a := r) (b := (X*V-Y*U)*(X*V+Y*U)) (by rw [iden]; exact dvd_mul_right _ _)
  have hz : (X*V-Y*U)*(X*V+Y*U) = 0 := by
    by_cases hminus : (q:ℤ) ∣ X*V-Y*U
    · have hplus : ¬ (q:ℤ) ∣ X*V+Y*U := by
        intro hp
        have hn : (q:ℤ) ∣ 2*(X*V) := by
          rw [show 2*(X*V) = (X*V-Y*U)+(X*V+Y*U) by ring]
          exact dvd_add hminus hp
        exact hv ((pr.dvd_or_dvd ((pr.dvd_or_dvd hn).resolve_left h2)).resolve_left hx)
      apply mul_eq_zero_of_left
      refine vanish (g := r*X*U+3*Y*V) hQ hr ?_ (pr.pow_dvd_of_dvd_mul_right b hplus hd)
      calc
        _ = (r*X^2+3*Y^2)*(r*U^2+3*V^2) := by ring
        _ = _ := by rw [h,h',sq]
    · apply mul_eq_zero_of_right
      refine vanish (g := r*X*U-3*Y*V) hQ hr ?_ (pr.pow_dvd_of_dvd_mul_left b hminus hd)
      calc
        _ = (r*X^2+3*Y^2)*(r*U^2+3*V^2) := by ring
        _ = _ := by rw [h,h',sq]
  rw [hz,mul_zero] at iden
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp iden.symm).resolve_left hQ.ne')
  exact ⟨mul_left_cancel₀ hr.ne' (by linarith),eq⟩
end SmallNorm


namespace SmallNorm

set_option maxHeartbeats 800000 in
lemma powerRep {q : ℕ} (hq : q.Prime) (oq : Odd q) {a c : ℤ}
    (hac : a+c=q) (ha : ¬ (q : ℤ) ∣ a) (hc : 3 ∣ c) (j : ℕ) :
    ∃ A B : ℤ, a*A^2+c*B^2=(q:ℤ)^(2*j+1) ∧ Odd A ∧
      (A : ZMod 3) = (q : ZMod 3)^j ∧ (B : ZMod 3) = (2*j+1)*(q : ZMod 3)^j ∧
      (A : ZMod q) = B ∧ (B : ZMod q) ≠ 0 := by
  let : Fact q.Prime := ⟨hq⟩
  have hc' : (c : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mpr hc
  have ha' : (a : ZMod 3) = q := by
    have e := congrArg (fun z : ℤ => (z : ZMod 3)) hac
    simpa [hc'] using e
  have hq' : (c : ZMod q) = -a := by
    have e := congrArg (fun z : ℤ => (z : ZMod q)) hac
    rw [Int.cast_add,Int.cast_natCast,ZMod.natCast_self] at e
    exact eq_neg_of_add_eq_zero_right e
  have ha0 : (a : ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp ha
  have h2 : (2 : ZMod q) ≠ 0 := by
    have e := oq.not_two_dvd_nat
    have : ¬q ∣ 2 := by
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
      omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp this
  have ho : Odd (a-c) := by
    have h := oq.not_two_dvd_nat
    rw [Int.odd_iff]
    omega
  induction j with
  | zero => exact ⟨1,1,by simpa using hac,by decide,by simp,by simp,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨A,B,n,oA,A3,B3,AB,Bq⟩ := ih
    refine ⟨(a-c)*A-2*(c*B), 2*a*A+(a-c)*B, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show 2*(j+1)+1=(2*j+1)+2 by omega, pow_add, ← n, ← hac]
      ring
    · exact (ho.mul oA).sub_even (even_two_mul _)
    · push_cast
      rw [ha',hc',A3]
      ring
    · push_cast
      rw [ha',hc',A3,B3]
      ring
    · push_cast
      rw [AB,hq']
      ring
    · push_cast
      rw [AB,hq', show 2*(a : ZMod q)*B+(a - -(a : ZMod q))*B =
        2*2*(a : ZMod q)*B by ring]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) ha0) Bq
end SmallNorm



/-!
For A225106, an odd common divisor of exponents on the even base
and one odd base forces neighboring roots. The other odd prime
would otherwise divide the linear factor, and lifting the exponent
would make the whole prime power too small.
-/

namespace OMA.OtherPairs

private lemma exp_growth {t z : ℕ} (ht : 3 ≤ t) (hz : 1 < z) :
    t < z ^ (t - 1) := by
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (show 2 ≤ z by omega) (t - 1))
  rw [show t-1 = (t-2)+1 by omega, pow_succ]
  have : t - 2 < 2 ^ (t - 2) := Nat.lt_two_pow_self
  omega

private lemma linear_factor {d q b : ℕ} (hq : q.Prime)
    (hd : 1 < d) (hdq : d ∣ q^b) : q ∣ d := by
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp hdq
  apply dvd_pow_self
  rintro rfl
  simp at hd

private lemma lte_bound {d t q b : ℕ} (hd : 0 < d) (ht : 0 < t)
    (he : b = padicValNat q d + padicValNat q t) : q^b ≤ d * t := by
  apply Nat.le_of_dvd (Nat.mul_pos hd ht)
  rw [he, pow_add]
  exact mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd

lemma odd_prime_exclusion {x y q b t : ℕ}
    (hx : 1 < x) (hy : 1 < y) (hq : q.Prime) (oq : Odd q)
    (hqx : ¬ q ∣ x) (hqy : ¬ q ∣ y) (ht : t.Prime) (ot : Odd t)
    (he : x^t + y^t = q^b ∨ x^t + q^b = y^t) : y = x + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have ht3 : 3 ≤ t := by
    have := ht.two_le
    have := ot.not_two_dvd_nat
    omega
  have hform (z : ℕ) : z^t = z * z^(t - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel ht.pos]
  rcases he with he | he
  · have hd : q ∣ x + y := linear_factor hq (by omega) (by
      rw [← he]
      exact ot.nat_add_dvd_pow_add_pow x y)
    have hlt := padicValNat.pow_add_pow oq hd hqx ot
    rw [he, padicValNat.prime_pow] at hlt
    have hbd := lte_bound (by omega : 0 < x+y) ht.pos hlt
    have hxg := Nat.mul_lt_mul_of_pos_left (exp_growth ht3 hx) (show 0 < x by omega)
    have hyg := Nat.mul_lt_mul_of_pos_left (exp_growth ht3 hy) (show 0 < y by omega)
    rw [hform x, hform y] at he
    rw [add_mul] at hbd
    omega
  · have hxy : x < y := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle t
      have := pow_pos hq.pos b
      omega
    by_contra hn
    have hs : y^t - x^t = q^b := by omega
    have hd : q ∣ y - x := linear_factor hq (by omega) (by
      rw [← hs]
      exact Nat.sub_dvd_pow_sub_pow y x t)
    have hlt := padicValNat.pow_sub_pow oq hxy hd hqy ht.ne_zero
    rw [hs, padicValNat.prime_pow] at hlt
    have hbd := lte_bound (by omega : 0 < y-x) ht.pos hlt
    have hlow := Nat.mul_lt_mul_of_pos_left (exp_growth ht3 hy) (Nat.sub_pos_of_lt hxy)
    have hhigh := Nat.mul_le_mul_left x (Nat.pow_le_pow_left hxy.le (t-1))
    rw [Nat.sub_mul y x (y ^ (t - 1))] at hlow
    rw [hform x, hform y] at he
    omega

end OMA.OtherPairs

namespace SmallNorm

lemma noCube {q a b k : ℕ} (hq : q.Prime) (ha : 3 ≤ a) (hb : 3 ≤ b) (hk : 2 ≤ k)
    (nq : ¬ 3 ∣ q) (e : 3^a + 2^k = q^b) : ¬ 3 ∣ b := by
  rintro ⟨i,rfl⟩
  have dk : 3 ∣ k := by
    have d9 : 9 ∣ 3^a := pow_dvd_pow 3 (show 2 ≤ a by omega)
    rw [mul_comm 3 i, pow_mul] at e
    have hc : (q^i)^3 ≡ 2^k [MOD 9] := by
      change _ % 9 = _ % 9
      omega
    have per : 2^k ≡ 2^(k%6) [MOD 9] := by
      calc
        _ = 2^(k%6)*(2^6)^(k/6) := by rw [← pow_mul, ← pow_add,Nat.mod_add_div]
        _ ≡ 2^(k%6)*1^(k/6) [MOD 9] := Nat.ModEq.mul_left _ ((show 2^6 ≡ 1 [MOD 9] by decide).pow _)
        _ = _ := by simp
    have tab : ∀ x : Fin 9, ∀ j : Fin 6, x.val^3%9 = 2^j.val%9 → 3 ∣ j.val := by decide
    have hh := tab ⟨q^i%9,by omega⟩ ⟨k%6,by omega⟩ (by
      dsimp
      rw [← Nat.pow_mod]
      exact hc.trans per)
    dsimp at hh
    omega
  obtain ⟨j,rfl⟩ := dk
  rw [mul_comm 3 i, mul_comm 3 j, pow_mul, pow_mul, add_comm] at e
  have adj := OMA.OtherPairs.odd_prime_exclusion
    (one_lt_pow₀ (by decide : 1 < 2) (show j ≠ 0 by omega))
    (one_lt_pow₀ hq.one_lt (show i ≠ 0 by omega)) Nat.prime_three (by decide)
    (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
    (fun h => nq (Nat.prime_three.dvd_of_dvd_pow h)) Nat.prime_three (by decide)
    (b := a) (Or.inr e)
  rw [adj] at e
  have hd : 3 ∣ 3^a := dvd_pow_self 3 (by omega)
  rw [show (2^j+1)^3 = (2^j)^3 + 3*((2^j)^2+2^j) + 1 by ring] at e
  omega

end SmallNorm


namespace SmallNorm

private lemma unit_square {p n : ℕ} (hp : p.Prime) {A u : ℤ}
    (hd : ¬ (p:ℤ) ∣ A) (he : (u*A)^2 = ((p:ℤ)^n)^2) : A^2 = 1 := by
  have hh : A ∣ (p:ℤ)^n := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · rw [← h]; exact dvd_mul_left _ _
    · apply (dvd_neg).mp
      rw [← h]; exact dvd_mul_left _ _
  have hn := Int.natAbs_dvd_natAbs.mpr hh
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hn
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp hn
  have : i = 0 := by
    by_contra he
    apply hd
    rw [Int.natCast_dvd,hi]
    exact dvd_pow_self p he
  rw [this,pow_zero] at hi
  rcases Int.natAbs_eq_iff.mp hi with h|h <;> rw [h] <;> norm_num

private lemma primitive {q : ℕ} (hq : q.Prime) (hq2 : ¬ (q:ℤ) ∣ 2)
    (hq3 : ¬ (q:ℤ) ∣ 3) {r u v : ℤ} (hr : r=1 ∨ r=2) (he : r*u^2+3*v^2=q) :
    ¬ (q:ℤ) ∣ r*u^2 ∧ ¬ (q:ℤ) ∣ v := by
  have pr := Nat.prime_iff_prime_int.mp hq
  have nr : ¬ (q:ℤ) ∣ r := by rcases hr with rfl|rfl; exact pr.not_dvd_one; exact hq2
  have hn (hd : (q:ℤ) ∣ r*u^2) : False := by
    have hu := pr.dvd_of_dvd_pow ((pr.dvd_or_dvd hd).resolve_left nr)
    have h3 : (q:ℤ) ∣ 3*v^2 := by rw [show 3*v^2=(q:ℤ)-r*u^2 by linarith]; exact dvd_sub dvd_rfl hd
    have hv := pr.dvd_of_dvd_pow ((pr.dvd_or_dvd h3).resolve_left hq3)
    have h2 : (q:ℤ)^2 ∣ (q:ℤ) := by
      nth_rw 2 [← he]
      exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu _) _)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hv _) _)
    have hn' : q^2 ∣ q := by exact_mod_cast h2
    have := Nat.le_of_dvd hq.pos hn'
    nlinarith [hq.two_le]
  refine ⟨hn, fun h => hn ?_⟩
  rw [show r*u^2=(q:ℤ)-3*v^2 by linarith]
  exact dvd_sub dvd_rfl (dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)

set_option maxHeartbeats 1000000 in
lemma impossible {q b m n : ℕ} {r : ℤ} (hq : q.Prime) (oq : Odd q)
    (hq2 : ¬ (q:ℤ) ∣ 2) (hq3 : ¬ (q:ℤ) ∣ 3) (nq : ¬ 3 ∣ q)
    (hr : r=1 ∨ r=2) (h8 : r = 2 → q%8=3)
    (hb : 3 ≤ b) (ob : Odd b) (nb : ¬ 3 ∣ b)
    (he : r*((2:ℤ)^m)^2+3*((3:ℤ)^n)^2=(q:ℤ)^b) : False := by
  let : Fact q.Prime := ⟨hq⟩
  have pr := Nat.prime_iff_prime_int.mp hq
  have hx : ¬ (q:ℤ) ∣ (2:ℤ)^m := fun h => hq2 (pr.dvd_of_dvd_pow h)
  have hy : ¬ (q:ℤ) ∣ (3:ℤ)^n := fun h => hq3 (pr.dvd_of_dvd_pow h)
  obtain ⟨u,v,en⟩ := rep (X := (2:ℤ)^m) hq oq hr h8 hy (by rw [he]; exact dvd_pow_self _ (by omega))
  obtain ⟨hn,hv⟩ := primitive hq hq2 hq3 hr en
  obtain ⟨j,rfl⟩ := ob
  obtain ⟨A,B,norm,odd,_,B3,_,Bq⟩ := powerRep hq oq en hn (dvd_mul_right _ _) j
  have hB : ¬ (3:ℤ) ∣ B := by
    have h1 := mt (ZMod.natCast_eq_zero_iff (2*j+1) 3).mp nb
    have h2 := mt (ZMod.natCast_eq_zero_iff q 3).mp nq
    push_cast at h1
    intro hd
    exact mul_ne_zero h1 (pow_ne_zero _ h2) (B3.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd B 3).mpr hd))
  have hvB : ¬ (q:ℤ) ∣ v*B := fun h =>
    Bq ((ZMod.intCast_zmod_eq_zero_iff_dvd B q).mpr ((pr.dvd_or_dvd h).resolve_left hv))
  have rp : 0 < r := by omega
  have nr : ¬ (q:ℤ) ∣ r := fun h => hn (dvd_mul_of_dvd_left h _)
  have h' : r*(u*A)^2+3*(v*B)^2 = (q:ℤ)^(2*j+1) := by rw [← norm]; ring
  obtain ⟨ua,vb⟩ := unique hq rp nr hq2 hx hvB he h'
  have na : ¬ (2:ℤ) ∣ A := by rw [Int.odd_iff] at odd; omega
  rw [unit_square Nat.prime_two na ua, unit_square Nat.prime_three hB vb, mul_one, mul_one,en] at norm
  have hgt : q^1 < q^(2*j+1) := Nat.pow_lt_pow_right hq.one_lt (by omega)
  rw [pow_one] at hgt
  exact hgt.ne (by exact_mod_cast norm)

end SmallNorm


namespace SmallNorm

private lemma odd8 {q b : ℕ} (oq : Odd q) (ob : Odd b) : q^b ≡ q [MOD 8] := by
  have hh : q^2 ≡ 1 [MOD 8] := by
    change q^2%8=1%8
    rw [Nat.pow_mod]
    have := oq.not_two_dvd_nat
    have hu : q % 8 < 8 := Nat.mod_lt _ (by decide)
    have hg : q%8=1 ∨ q%8=3 ∨ q%8=5 ∨ q%8=7 := by omega
    rcases hg with h|h|h|h <;> rw [h]
  obtain ⟨j,rfl⟩ := ob
  rw [pow_succ,pow_mul]
  simpa using Nat.ModEq.mul_right q (hh.pow j)

set_option maxHeartbeats 600000 in
theorem three_gap {q a b k : ℕ} (hq : q.Prime) (oq : Odd q)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hk : 2 ≤ k) (oa : Odd a) (ob : Odd b)
    (he : 3^a + 2^k = q^b) : False := by
  have nq : ¬ 3 ∣ q := by
    intro hd
    have d := dvd_pow hd (show b ≠ 0 by omega)
    rw [← he] at d
    have h := (Nat.dvd_add_right (dvd_pow_self 3 (show a ≠ 0 by omega))).mp d
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have h2 : ¬ (q:ℤ) ∣ 2 := by
    intro hd
    have e := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (by exact_mod_cast hd)
    exact oq.not_two_dvd_nat (by omega)
  have h3 : ¬ (q:ℤ) ∣ 3 := by
    intro hd
    have e := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (by exact_mod_cast hd)
    exact nq (by omega)
  have nb := noCube hq ha hb hk nq he
  have q8 (h : 3 ≤ k) : q%8=3 := by
    have d : 8 ∣ 2^k := pow_dvd_pow 2 h
    have a8 : 3^a%8=3%8 := odd8 (by decide) oa
    have b8 : q^b%8=q%8 := odd8 oq ob
    omega
  obtain ⟨n,rfl⟩ := oa
  zify at he
  rw [pow_succ, mul_comm 2 n,pow_mul] at he
  rcases Nat.even_or_odd k with ⟨m,rfl⟩|⟨m,rfl⟩
  · rw [pow_add] at he
    exact impossible (m := m) (n := n) (r := 1) hq oq h2 h3 nq (Or.inl rfl)
      (by omega) hb ob nb (by linarith)
  · rw [pow_succ (2:ℤ), mul_comm 2 m, pow_mul (2:ℤ)] at he
    exact impossible (m := m) (n := n) (r := 2) hq oq h2 h3 nq (Or.inr rfl)
      (fun _ => q8 (by omega)) hb ob nb (by linarith)
end SmallNorm

namespace OMA.UnitCase
open OMA.S_oeis_a225106

private lemma spacing {a b k : ℕ} (ha : a ∣ 2 ^ k) (hb : b ∣ 2 ^ k)
    (hlt : a < b) : 2 * a ∣ b := by
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
  have hij := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  rw [← pow_succ']
  exact pow_dvd_pow _ hij

private lemma no_middle {a k : ℕ} (ha : 0 < a) (hlt : a < 2 ^ k)
    (h : a ≡ 2 ^ k [MOD 2 * a]) : False := by
  have dvd : a ∣ 2 ^ k := (h.dvd_iff (dvd_mul_left _ _)).mp (dvd_refl _)
  have dbl := spacing dvd (dvd_refl _) hlt
  have low := Nat.le_of_dvd ha ((h.dvd_iff (dvd_refl _)).mpr dbl)
  omega

private lemma odd_power {p m d : ℕ} (hp : 1 < p) (hm : Odd m)
    (hd : d ∣ (p - 1) * (p + 1)) : p ≡ p ^ m [MOD d] := by
  have fact : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    zify [show 1 ≤ p ^ 2 by nlinarith, hp.le]
    ring
  have h : 1 ≡ p ^ 2 [MOD d] := (Nat.modEq_iff_dvd' (by nlinarith)).mpr (fact.symm ▸ hd)
  obtain ⟨r, hr⟩ := hm
  rw [hr, pow_succ, pow_mul]
  simpa only [one_pow, one_mul] using (h.pow r).mul_right p

private lemma square_difference {y k : ℕ} (he : 1 + 2 ^ k = y ^ 2) : y ^ 2 = 9 := by
  have hy : 1 < y := by
    have := Nat.pow_pos (n := k) (by decide : 0 < 2)
    nlinarith
  have hf : 2 ^ k = (y - 1) * (y + 1) := by
    zify [hy.le] at he ⊢
    nlinarith
  have ha : y - 1 ∣ 2 ^ k := ⟨_, hf⟩
  have hb : y + 1 ∣ 2 ^ k := ⟨_, by rw [hf, mul_comm]⟩
  have h1 := Nat.le_of_dvd (by omega : 0 < y + 1) (spacing ha hb (by omega))
  have h2 : y ≠ 2 := by
    intro hy2
    rw [hy2] at hb
    exact absurd (Nat.prime_three.dvd_of_dvd_pow hb) (by decide)
  rw [show y = 3 by omega]; norm_num

lemma unit_exact {x n : ℕ} (hx : IsA025475 x) (hn : IsA025475 n)
    (hne : x ≠ 1) (he : 1 + x = n) : n = 9 := by
  obtain ⟨p, i, hp, hi, rfl⟩ := hx.resolve_left hne
  have hp1 := hp.one_lt
  have hpi : p < p ^ i := by
    simpa using (Nat.pow_lt_pow_iff_right hp1).mpr (show 1 < i by omega)
  obtain ⟨q, j, hq, hj, rfl⟩ := hn.resolve_left (by omega)
  have hq1 := hq.one_lt
  have hqj : q < q ^ j := by
    simpa using (Nat.pow_lt_pow_iff_right hq1).mpr (show 1 < j by omega)
  by_cases ep : 2 ∣ p ^ i
  · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.prime_two.dvd_of_dvd_pow ep)
    subst p
    have nq : ¬2 ∣ q := fun h => by have := dvd_pow h (show j ≠ 0 by omega); omega
    rcases Nat.even_or_odd j with ⟨r, hr⟩ | odd
    · rw [hr, ← two_mul, mul_comm, pow_mul] at he ⊢
      exact square_difference he
    · have h := odd_power hq1 odd (mul_dvd_mul (dvd_refl (q - 1)) (by omega : 2 ∣ q + 1))
      rw [mul_comm (q - 1) 2] at h
      have hh := h.sub_right (show 1 ≤ q by omega) (show 1 ≤ q ^ j by omega)
      rw [← he, Nat.add_sub_cancel_left] at hh
      exact (no_middle (by omega) (by omega) hh).elim
  · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
      (Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ q ^ j))
    subst q
    have np : ¬2 ∣ p := fun h => ep (dvd_pow h (by omega))
    exfalso
    rcases Nat.even_or_odd i with ⟨r, hr⟩ | odd
    · have h4 : 4 ∣ 2 ^ j := pow_dvd_pow 2 hj
      rw [hr, ← two_mul, mul_comm, pow_mul] at he
      have hy : (p ^ r) ^ 2 % 4 = 3 := by omega
      rw [Nat.pow_mod] at hy
      have h := Nat.mod_lt (p ^ r) (by decide : 0 < 4)
      interval_cases (p ^ r % 4) <;> norm_num at hy
    · have h := odd_power hp1 odd (mul_dvd_mul (by omega : 2 ∣ p - 1) (dvd_refl (p + 1)))
      have hh := h.add_right 1
      rw [add_comm (p ^ i) 1, he] at hh
      exact no_middle (by omega) (by omega) hh

end OMA.UnitCase

namespace OMA.UnitCase
open OMA.S_oeis_a225106

/-- Two squares separated by an odd prime power must be consecutive squares
if the prime is coprime to one of their roots. -/
private lemma roots_succ {x y p m : ℕ} (hp : p.Prime)
    (hfree : (¬ p ∣ 2 * x) ∨ (¬ p ∣ 2 * y)) (he : x ^ 2 + p ^ m = y ^ 2) :
    y = x + 1 := by
  have pos := Nat.pow_pos (n := m) hp.pos
  have hxy : x < y := by nlinarith
  have hf : p ^ m = (y - x) * (y + x) := by
    zify [hxy.le] at he ⊢
    nlinarith
  have ha : y - x ∣ p ^ m := ⟨_, hf⟩
  have hb : y + x ∣ p ^ m := ⟨_, by rw [hf, mul_comm]⟩
  have fac : ∀ a : ℕ, a ∣ p ^ m → 1 < a → p ∣ a := by
    intro a ha h
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
    exact dvd_pow_self p (by rintro rfl; simp at h)
  by_contra hn
  have pa := fac _ ha (by omega)
  have pb := fac _ hb (by omega)
  rcases hfree with h | h
  · exact h (by rw [show 2 * x = y + x - (y - x) by omega]; exact Nat.dvd_sub pb pa)
  · exact h (by rw [show 2 * y = y - x + (y + x) by omega]; exact dvd_add pa pb)

private lemma two_power_free {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (r : ℕ) :
    ¬p ∣ 2 * 2 ^ r := by
  rw [← pow_succ']
  exact fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow h))

lemma even_two_rhs {k y p m : ℕ} (hk : 2 ≤ k) (ek : Even k) (hp : p.Prime)
    (hodd : p ≠ 2) (hm : 2 ≤ m) (he : 2 ^ k + p ^ m = y ^ 2) : y ^ 2 = 25 := by
  obtain ⟨r, hr⟩ := ek
  have ht : 2 ^ k = (2 ^ r) ^ 2 := by rw [hr, ← two_mul, mul_comm, pow_mul]
  rw [ht] at he
  have hy := roots_succ hp (Or.inl (two_power_free hp hodd r)) he
  have hadd : 1 + 2 ^ (r + 1) = p ^ m := by rw [pow_succ]; rw [hy] at he; nlinarith
  have hx : IsA025475 (2 ^ (r + 1)) := Or.inr ⟨2, _, Nat.prime_two, by omega, rfl⟩
  have hn : IsA025475 (p ^ m) := Or.inr ⟨p, m, hp, hm, rfl⟩
  have hne : 2 ^ (r + 1) ≠ 1 := by rw [pow_succ]; omega
  have h9 := unit_exact hx hn hne hadd
  rw [pow_succ] at hadd
  rw [show y = 5 by omega]; norm_num

lemma even_two_lhs {k y p m : ℕ} (hk : 2 ≤ k) (ek : Even k) (hp : p.Prime)
    (hodd : p ≠ 2) (hm : 2 ≤ m) (he : y ^ 2 + p ^ m = 2 ^ k) : False := by
  obtain ⟨r, hr⟩ := ek
  have ht : 2 ^ k = (2 ^ r) ^ 2 := by rw [hr, ← two_mul, mul_comm, pow_mul]
  rw [ht] at he
  have hy := roots_succ hp (Or.inr (two_power_free hp hodd r)) he
  have hadd : 1 + p ^ m = 2 ^ (r + 1) := by rw [pow_succ, hy]; rw [hy] at he; nlinarith
  have hx : IsA025475 (p ^ m) := Or.inr ⟨p, m, hp, hm, rfl⟩
  have hn : IsA025475 (2 ^ (r + 1)) := Or.inr ⟨2, _, Nat.prime_two, by omega, rfl⟩
  have hne : p ^ m ≠ 1 := (one_lt_pow₀ hp.one_lt (by omega : m ≠ 0)).ne'
  have h9 := unit_exact hx hn hne hadd
  rw [pow_succ] at h9
  omega

end OMA.UnitCase

namespace OMA.EvenCase

private lemma three_pow_residues (n : ℕ) :
    3 ^ n % 80 = 1 ∨ 3 ^ n % 80 = 3 ∨ 3 ^ n % 80 = 9 ∨ 3 ^ n % 80 = 27 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h | h <;> rw [h] <;> decide

private lemma roots_classify {x y k : ℕ} (hx : 1 < x)
    (tx : 3 ∣ x → ∃ t : ℕ, x = 3 ^ t)
    (ty : 3 ∣ y → ∃ t : ℕ, y = 3 ^ t)
    (he : x ^ 2 + 2 ^ k = y ^ 2) :
    (x = 3 ∧ y = 5 ∧ k = 4) ∨ (x = 7 ∧ y = 9 ∧ k = 5) := by
  have hlt : x < y := by
    have := Nat.pow_pos (n := k) (by decide : 0 < 2)
    nlinarith
  have hfac : (y - x) * (y + x) = 2 ^ k := by
    zify [hlt.le]
    have : (x : ℤ) ^ 2 + (2 : ℤ) ^ k = (y : ℤ) ^ 2 := by exact_mod_cast he
    nlinarith
  obtain ⟨i, _, hi⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp ⟨y + x, hfac.symm⟩
  obtain ⟨j, _, hj⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp ⟨y - x, by rw [mul_comm]; exact hfac.symm⟩
  have hij : i < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have no3 (m : ℕ) : ¬ 3 ∣ 2 ^ m := fun h => by
    have := Nat.prime_three.dvd_of_dvd_pow h
    norm_num at this
  have h3 : 3 ∣ x ∨ 3 ∣ y := by
    have h3i := no3 i
    have h3j := no3 j
    have hxm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hym : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases hxm with h | h | h <;> rcases hym with g | g | g <;> omega
  have hres : ∃ t : ℕ, x = 3 ^ t ∨ y = 3 ^ t := by
    rcases h3 with h | h
    · obtain ⟨t, ht⟩ := tx h
      exact ⟨t, Or.inl ht⟩
    · obtain ⟨t, ht⟩ := ty h
      exact ⟨t, Or.inr ht⟩
  obtain ⟨t, ht⟩ := hres
  have hodd : ¬ 2 ∣ 3 ^ t := fun h => by
    have := Nat.prime_two.dvd_of_dvd_pow h
    norm_num at this
  have h2j : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
  have hi1 : i = 1 := by
    by_cases h0 : i = 0
    · rw [h0, pow_zero] at hi
      omega
    by_contra hn
    have h4i : 4 ∣ 2 ^ i := pow_dvd_pow 2 (show 2 ≤ i by omega)
    have h4j : 4 ∣ 2 ^ j := pow_dvd_pow 2 (show 2 ≤ j by omega)
    omega
  rw [hi1, pow_one] at hi
  have hj4 : j ≤ 4 := by
    by_contra hn
    have h32 : 32 ∣ 2 ^ j := pow_dvd_pow 2 (show 5 ≤ j by omega)
    have h5 : ¬ 5 ∣ 2 ^ j := fun h => by
      have := (by decide : Nat.Prime 5).dvd_of_dvd_pow h
      norm_num at this
    have := three_pow_residues t
    omega
  have hj2 : 2 < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by
    norm_num
    omega)
  have hjk : 2 ^ k = 2 ^ (j+1) := by rw [← hfac, hi, hj, pow_succ, mul_comm]
  have hk := (Nat.pow_right_injective (by decide : 1 < 2)) hjk
  rcases (show j = 3 ∨ j = 4 by omega) with rfl | rfl <;> norm_num at hj <;> omega

/-- All solutions in positive powers of primes when both exponents are even. -/
lemma even_classify {p q a b k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 1 ≤ a)
    (he : (p^a)^2 + 2^k = (q^b)^2) :
    (p^a = 3 ∧ q^b = 5 ∧ k = 4) ∨ (p^a = 7 ∧ q^b = 9 ∧ k = 5) := by
  have hx : 1 < p^a := one_lt_pow₀ hp.one_lt (by omega : a ≠ 0)
  apply roots_classify hx _ _ he
  · intro h
    have ep := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow h)
    exact ⟨a, by rw [ep]⟩
  · intro h
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
      (Nat.prime_three.dvd_of_dvd_pow h)
    exact ⟨b, by rw [eq]⟩

end OMA.EvenCase

namespace OMA.Exponents

private lemma no_odd_power {x y : ℤ} {d k : ℕ}
    (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y) (hd : Odd d)
    (hpos : 0 < x - y) (hg : x - y < x^d - y^d)
    (he : x^d - y^d = 2^k) : False := by
  have hxy : 2 ∣ x - y := by omega
  have hd' : ¬ (2 : ℤ) ∣ d := by exact_mod_cast hd.not_two_dvd_nat
  have hdiv : (2 : ℤ)^k ∣ x - y := by
    rw [pow_dvd_iff_le_emultiplicity,
      ← emultiplicity_pow_sub_pow_of_prime Int.prime_two hxy hx hd',
      ← pow_dvd_iff_le_emultiplicity, he]
  exact (not_lt_of_ge (Int.le_of_dvd hpos hdiv)) (hg.trans_eq he)

private lemma no_common {x y d k : ℕ} (hx : 1 < x) (hy : 1 < y)
    (ox : Odd x) (oy : Odd y) (hd : Odd d) (hd1 : 1 < d)
    (he : x^d + y^d = 2^k ∨ x^d + 2^k = y^d) : False := by
  have hx' : ¬ (2 : ℤ) ∣ x := by exact_mod_cast ox.not_two_dvd_nat
  have hy' : ¬ (2 : ℤ) ∣ y := by exact_mod_cast oy.not_two_dvd_nat
  rcases he with h | h
  · have hnx : ¬ (2 : ℤ) ∣ -(x : ℤ) := by omega
    apply no_odd_power (k := k) hy' hnx hd (by omega)
    · rw [hd.neg_pow, sub_neg_eq_add, sub_neg_eq_add]
      have hxp : x < x^d := by simpa using Nat.pow_lt_pow_right hx hd1
      have hyp : y < y^d := by simpa using Nat.pow_lt_pow_right hy hd1
      exact_mod_cast Nat.add_lt_add hyp hxp
    · rw [hd.neg_pow, sub_neg_eq_add, add_comm]
      exact_mod_cast h
  · have hxy : x < y := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle d
      have : 0 < (2 : ℕ)^k := by positivity
      omega
    apply no_odd_power (k := k) hy' hx' hd (by omega)
    · have h1 : (1 : ℤ) < (y : ℤ) ^ (d - 1) := by
        exact_mod_cast one_lt_pow₀ hy (show d - 1 ≠ 0 by omega)
      have h2 : (x : ℤ) ^ (d - 1) ≤ (y : ℤ) ^ (d - 1) := by
        exact_mod_cast Nat.pow_le_pow_left hxy.le (d - 1)
      have hyx : (x : ℤ) < y := by exact_mod_cast hxy
      have hshift (z : ℤ) : z ^ d = z ^ (d - 1) * z := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [hshift, hshift]
      nlinarith [mul_lt_mul_of_pos_right h1 (sub_pos.mpr hyx),
        mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg x)]
    · rw [sub_eq_iff_eq_add', eq_comm]
      exact_mod_cast h

lemma coprime_or_even {p q a b k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (_hk : 2 ≤ k) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (he : p^a + q^b = 2^k ∨ p^a + 2^k = q^b) :
    a.Coprime b ∨ (Even a ∧ Even b) := by
  by_cases hev : Even a ∧ Even b
  · exact Or.inr hev
  left
  apply Nat.coprime_of_dvd
  intro d hd hda hdb
  have hodd : Odd d := by
    rcases hd.eq_two_or_odd' with rfl | h
    · exact (hev ⟨even_iff_two_dvd.mpr hda, even_iff_two_dvd.mpr hdb⟩).elim
    · exact h
  obtain ⟨i, rfl⟩ := hda
  obtain ⟨j, rfl⟩ := hdb
  have hi : i ≠ 0 := by intro h; rw [h, mul_zero] at ha; omega
  have hj : j ≠ 0 := by intro h; rw [h, mul_zero] at hb; omega
  rw [mul_comm d i, mul_comm d j, pow_mul p, pow_mul q] at he
  exact no_common (one_lt_pow₀ hp.one_lt hi) (one_lt_pow₀ hq.one_lt hj)
    op.pow oq.pow hodd hd.one_lt he

end OMA.Exponents

namespace OMA.R_oeis_a225106_R2
open OMA.S_oeis_a225106

lemma positive {a : ℕ} (ha : IsA025475 a) : 0 < a := by
  rcases ha with rfl | ⟨p,m,hp,_,rfl⟩
  · decide
  · exact pow_pos hp.pos _

lemma pure {a p : ℕ} (ha : IsA025475 a) (hp : p.Prime) (h : p ∣ a) :
    ∃ m : ℕ, 2 ≤ m ∧ a = p^m := by
  rcases ha with rfl | ⟨q,m,hq,hm,rfl⟩
  · exact (hp.not_dvd_one h).elim
  have ep := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)
  exact ⟨m,hm,by rw [ep]⟩

lemma no_sum {p i j k : ℕ} (hp : p.Prime) (lt : p^i < p^j)
    (eq : p^i + p^j = p^k) : False := by
  have jk : j < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by
    rw [← eq]; exact Nat.lt_add_of_pos_left (pow_pos hp.pos _))
  have h := Nat.pow_le_pow_right hp.pos jk
  rw [pow_succ, ← eq] at h
  nlinarith [Nat.mul_le_mul_left (p^j) hp.two_le]

lemma coprime {a b : ℕ} (ha : IsA025475 a) (hb : IsA025475 b)
    (hn : IsA025475 (a+b)) (ne : a ≠ b) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp pa pb
  obtain ⟨i,_,hi⟩ := pure ha hp pa
  obtain ⟨j,_,hj⟩ := pure hb hp pb
  obtain ⟨k,_,hk⟩ := pure hn hp (dvd_add pa pb)
  rw [hi,hj] at ne hk
  rcases lt_or_gt_of_ne ne with h | h
  · exact no_sum hp h hk
  · exact no_sum hp h ((add_comm _ _).trans hk)

private lemma small_odd {p a : ℕ} (hp : p.Prime) (op : Odd p) (ha : 2 ≤ a)
    (lt : p^a < 64) : p^a = 9 ∨ p^a = 25 ∨ p^a = 27 ∨ p^a = 49 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨_,_⟩ := op; omega
  have hp7 : p ≤ 7 := by
    by_contra! h
    have := (Nat.pow_le_pow_left (show 8 ≤ p by omega) 2).trans (Nat.pow_le_pow_right hp.pos ha)
    omega
  have ha3 : a ≤ 3 := by
    by_contra! h
    have := (Nat.pow_le_pow_left hp3 4).trans (Nat.pow_le_pow_right hp.pos h)
    omega
  interval_cases p <;> interval_cases a <;> revert lt hp <;> decide

private lemma not_small_sum {p q a b k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 2 ≤ k)
    (e : p^a + q^b = 2^k) : 7 ≤ k := by
  by_contra! h
  have le : 2^k ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 6 by omega)
  have ap := Nat.pow_pos (n := a) hp.pos
  have bp := Nat.pow_pos (n := b) hq.pos
  have x := small_odd hp op ha (by omega)
  have y := small_odd hq oq hb (by omega)
  interval_cases k <;> omega

private lemma odd_square {p a : ℕ} (op : Odd p) (ha : Even a) : p^a % 4 = 1 := by
  obtain ⟨u, rfl⟩ := ha
  have hu := op.pow (n := u)
  rw [← two_mul, mul_comm, pow_mul, Nat.pow_mod]
  obtain ⟨_,_⟩ := hu
  rcases (show p^u % 4 = 1 ∨ p^u % 4 = 3 by omega) with h | h <;> rw [h] <;> decide

private lemma odd_of_prime {p : ℕ} (hp : p.Prime) (h : p ≠ 2) : Odd p :=
  hp.eq_two_or_odd'.resolve_left h

private lemma gap_cases {P : ℕ → Prop} (h25 : P 25) (h81 : P 81)
    (gap : ∀ p q a b k : ℕ, p.Prime → q.Prime → Odd p → Odd q →
      2 ≤ a → 2 ≤ b → 2 ≤ k → a.Coprime b → (Even k → Odd b) →
      p^a + 2^k = q^b → P (q^b))
    {p q a b k : ℕ} (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 2 ≤ k) (e : p^a + 2^k = q^b) : P (q^b) := by
  by_cases both : Even k ∧ Even b
  · obtain ⟨ek,t,et⟩ := both
    have ht : q^b = (q^t)^2 := by rw [et, ← two_mul, mul_comm, pow_mul]
    rw [ht]
    have np : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) op
    rw [OMA.UnitCase.even_two_rhs hk ek hp np ha
      ((add_comm _ _).trans (e.trans ht) : 2^k + p^a = (q^t)^2)]
    exact h25
  rcases OMA.Exponents.coprime_or_even hp hq op oq hk ha hb (Or.inr e) with cop | ⟨⟨u,hu⟩,v,hv⟩
  · apply gap p q a b k hp hq op oq ha hb hk cop _ e
    intro ek
    exact (Nat.even_or_odd b).resolve_left (fun eb => both ⟨ek,eb⟩)
  · have hx : p^a = (p^u)^2 := by rw [hu, ← two_mul, mul_comm, pow_mul]
    have hy : q^b = (q^v)^2 := by rw [hv, ← two_mul, mul_comm, pow_mul]
    rw [hx,hy] at e
    rw [hy]
    rcases OMA.EvenCase.even_classify hp hq (by omega : 1 ≤ u) e with
      ⟨_,h,_⟩ | ⟨_,h,_⟩
    · rw [h]; exact h25
    · rw [h]; exact h81

private lemma sum_cases {P : ℕ → Prop}
    (total : ∀ p q a b k : ℕ, p.Prime → q.Prime → Odd p → Odd q →
      2 ≤ a → 2 ≤ b → 7 ≤ k → a.Coprime b → (Even k → Odd a ∧ Odd b) →
      (p^a).Coprime (q^b) → p^a + q^b = 2^k → P (2^k))
    {p q a b k : ℕ} (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 2 ≤ k) (cop : (p^a).Coprime (q^b))
    (e : p^a + q^b = 2^k) : P (2^k) := by
  have k7 := not_small_sum hp hq op oq ha hb hk e
  have ab := OMA.Exponents.coprime_or_even hp hq op oq hk ha hb (Or.inl e)
  have ab' : a.Coprime b := ab.resolve_right (by
    rintro ⟨ea,eb⟩
    have := odd_square op ea
    have := odd_square oq eb
    have : 4 ∣ 2^k := pow_dvd_pow 2 hk
    omega)
  apply total p q a b k hp hq op oq ha hb k7 ab' _ cop e
  intro ek
  have np : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) op
  have nq : q ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) oq
  constructor
  · apply (Nat.even_or_odd a).resolve_left
    rintro ⟨u,hu⟩
    rw [show p^a = (p^u)^2 by rw [hu, ← two_mul, mul_comm, pow_mul]] at e
    exact OMA.UnitCase.even_two_lhs hk ek hq nq hb e
  · apply (Nat.even_or_odd b).resolve_left
    rintro ⟨v,hv⟩
    rw [show q^b = (q^v)^2 by rw [hv, ← two_mul, mul_comm, pow_mul], add_comm] at e
    exact OMA.UnitCase.even_two_lhs hk ek hp np ha e

/-- Eliminate units, small totals, shared odd exponent factors and square exceptions. -/
lemma classify {P : ℕ → Prop} (h9 : P 9) (h25 : P 25) (h81 : P 81)
    (gap : ∀ p q a b k : ℕ, p.Prime → q.Prime → Odd p → Odd q →
      2 ≤ a → 2 ≤ b → 2 ≤ k → a.Coprime b → (Even k → Odd b) →
      p^a + 2^k = q^b → P (q^b))
    (total : ∀ p q a b k : ℕ, p.Prime → q.Prime → Odd p → Odd q →
      2 ≤ a → 2 ≤ b → 7 ≤ k → a.Coprime b → (Even k → Odd a ∧ Odd b) →
      (p^a).Coprime (q^b) → p^a + q^b = 2^k → P (2^k))
    {n : ℕ} (hn : IsA025475 n)
    (w : ∃ a b : ℕ, a ≠ b ∧ IsA025475 a ∧ IsA025475 b ∧ n = a + b) : P n := by
  obtain ⟨x,y,ne,hx,hy,e⟩ := w
  by_cases ux : x = 1
  · subst x
    rw [OMA.UnitCase.unit_exact hy hn (Ne.symm ne) e.symm]; exact h9
  by_cases uy : y = 1
  · subst y
    rw [OMA.UnitCase.unit_exact hx hn ne (by omega)]; exact h9
  have hc : x.Coprime y := coprime hx hy (e ▸ hn) ne
  have nn : n ≠ 1 := by have := positive hx; have := positive hy; omega
  obtain ⟨p,a,hp,ha,rfl⟩ := hx.resolve_left ux
  obtain ⟨q,b,hq,hb,rfl⟩ := hy.resolve_left uy
  obtain ⟨r,k,hr,hk,rfl⟩ := hn.resolve_left nn
  have n2 : ¬(2 ∣ p^a ∧ 2 ∣ q^b) := fun h =>
    Nat.prime_two.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h.1 h.2)
  by_cases p2 : p = 2
  · subst p
    have dp : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
    have oq := odd_of_prime hq (by rintro rfl; exact n2 ⟨dp,dvd_pow_self 2 (by omega)⟩)
    have oo := odd_of_prime hr (by rintro rfl; have : 2 ∣ 2^k := dvd_pow_self 2 (by omega); omega)
    exact gap_cases h25 h81 gap hq hr oq oo hb hk ha ((add_comm _ _).trans e.symm)
  by_cases q2 : q = 2
  · subst q
    have dq : 2 ∣ 2^b := dvd_pow_self 2 (by omega)
    have oo := odd_of_prime hr (by rintro rfl; have : 2 ∣ 2^k := dvd_pow_self 2 (by omega); omega)
    exact gap_cases h25 h81 gap hp hr (odd_of_prime hp p2) oo ha hk hb e.symm
  have op := odd_of_prime hp p2
  have oq := odd_of_prime hq q2
  have dr : 2 ∣ r^k := by
    obtain ⟨u,hu⟩ := op.pow (n := a)
    obtain ⟨v,hv⟩ := oq.pow (n := b)
    omega
  have r2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp (Nat.prime_two.dvd_of_dvd_pow dr)
  subst r
  exact sum_cases total hp hq op oq ha hb hk hc e.symm

private lemma odd_partner {a b : ℕ} (co : a.Coprime b) (ea : Even a) : Odd b := by
  apply (Nat.even_or_odd b).resolve_left
  intro eb
  exact Nat.prime_two.not_dvd_one
    (co.gcd_eq_one ▸ Nat.dvd_gcd (even_iff_two_dvd.mp ea) (even_iff_two_dvd.mp eb))

private lemma three_of_odd {a : ℕ} (ha : 2 ≤ a) (oa : Odd a) : 3 ≤ a := by
  obtain ⟨_,_⟩ := oa
  omega

/-- Classify an odd prime power squared plus a power of two. -/
def H1 : Prop :=
  ∀ p a y b k : ℕ, p.Prime → Odd p → 1 ≤ a → 2 ≤ k → 2 ≤ b → Odd b →
    (p^a)^2 + 2^k = y^b → k = 2 ∧ p^a = 11 ∧ y^b = 125

/-- The gap four with both odd-base exponents odd. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ p q a b : ℕ, p.Prime → q.Prime → Odd p → Odd q →
    3 ≤ a → 3 ≤ b → Odd a → Odd b → a.Coprime b → 5 ≤ p → p^a + 4 = q^b → q^b ≤ N

/-- Both odd-base exponents odd and all three exponents at least three. -/
def H3 : Prop :=
  ∃ N : ℕ, ∀ p q a b k : ℕ, p.Prime → q.Prime → Odd p → Odd q →
    3 ≤ a → 3 ≤ b → 3 ≤ k → Odd a → Odd b → a.Coprime b →
    ((p^a + 2^k = q^b ∧ 5 ≤ p) ∨ p^a + q^b = 2^k) → max (q^b) (2^k) ≤ N

/-- The remaining square on the other side, or as a summand of a power of two. -/
def H4 : Prop :=
  ∃ N : ℕ, ∀ p q a b k : ℕ, p.Prime → q.Prime → Odd p → Odd q →
    3 ≤ a → 2 ≤ b → 3 ≤ k → Odd a → Even b → Odd k → a.Coprime b →
    (p^a + 2^k = q^b ∨ p^a + q^b = 2^k) → max (q^b) (2^k) ≤ N

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a225106.main := by
  rintro sq ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  apply (Set.finite_Iic (125+A+B+C)).subset
  rintro n ⟨hn,w⟩
  change n ≤ 125+A+B+C
  apply classify (P := fun x => x ≤ 125+A+B+C) (by omega) (by omega) (by omega) _ _ hn w
  · intro p q a b k hp hq op oq ha hb hk ab kb e
    rcases Nat.even_or_odd a with ea | oa
    · have ob := odd_partner ab ea
      obtain ⟨j,hj⟩ := ea
      rw [show p^a = (p^j)^2 by rw [hj, ← two_mul, mul_comm, pow_mul]] at e
      rw [(sq p j q b k hp op (by omega) hk hb ob e).2.2]
      omega
    have a3 := three_of_odd ha oa
    rcases Nat.even_or_odd b with eb | ob
    · have ok := (Nat.even_or_odd k).resolve_left (fun ek => (kb ek).not_two_dvd_nat (even_iff_two_dvd.mp eb))
      have := hC p q a b k hp hq op oq a3 hb (three_of_odd hk ok) oa eb ok ab (Or.inl e)
      omega
    have b3 := three_of_odd hb ob
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      have hodd := op.not_two_dvd_nat
      by_contra hn
      have pe : p = 3 := by omega
      subst p
      exact SmallNorm.three_gap hq oq a3 b3 hk oa ob e
    by_cases small : k = 2
    · subst k
      exact (hA p q a b hp hq op oq a3 b3 oa ob ab hp5 e).trans (by omega)
    have := hB p q a b k hp hq op oq a3 b3 (by omega) oa ob ab (Or.inl ⟨e,hp5⟩)
    omega
  · intro p q a b k hp hq op oq ha hb hk ab kab _ e
    rcases Nat.even_or_odd a with ea | oa
    · have ob := odd_partner ab ea
      have ok := (Nat.even_or_odd k).resolve_left (fun ek => (kab ek).1.not_two_dvd_nat (even_iff_two_dvd.mp ea))
      have := hC q p b a k hq hp oq op (three_of_odd hb ob) ha (by omega) ob ea ok ab.symm
        (Or.inr ((add_comm _ _).trans e))
      omega
    have a3 := three_of_odd ha oa
    rcases Nat.even_or_odd b with eb | ob
    · have ok := (Nat.even_or_odd k).resolve_left (fun ek => (kab ek).2.not_two_dvd_nat (even_iff_two_dvd.mp eb))
      have := hC p q a b k hp hq op oq a3 hb (by omega) oa eb ok ab (Or.inr e)
      omega
    have := hB p q a b k hp hq op oq a3 (three_of_odd hb ob) (by omega) oa ob ab (Or.inr e)
    omega

end OMA.R_oeis_a225106_R2
