import OMAReductions.R_mo_507228_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The three existing prime filters are adapted from OMA reductions R2
-- and R2.H2.R2 by diptobiswas and pankajarm, with contributions by
-- xup5, yuanli19960805, and Eloitor.

namespace OneLeaf507228

open Finset OMA.S_mo_507228 OMA.R_mo_507228_R3_H2_R1
open scoped BigOperators

namespace FirstFilters

private lemma square_ne_prime {p : ℕ} (hp : p.Prime) (a : ℤ) : a^2 ≠ (p:ℤ) := by
  intro he
  have hh : a.natAbs * a.natAbs = p := by
    simpa [pow_two,Int.natAbs_mul] using congrArg Int.natAbs he
  have hd : a.natAbs ∣ p := ⟨_,hh.symm⟩
  rcases (Nat.dvd_prime hp).mp hd with h|h
  · rw [h] at hh; have := hp.two_le; omega
  · rw [h] at hh; have := hp.two_le; nlinarith

private lemma norm_positive {p : ℕ} (hp : p.Prime) (x y : ℤ)
    (he : x^2+x*y+y^2=(p:ℤ)) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+u*v+v^2=(p:ℤ) := by
  have xy (a b : ℤ) (ha : 0≤a) (hb : 0≤b) (h : a^2+a*b+b^2=(p:ℤ)) :
      ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+u*v+v^2=(p:ℤ) := by
    refine ⟨a,b,?_,?_,h⟩
    · by_contra! hz; have : a=0 := by omega
      subst a; exact square_ne_prime hp b (by simpa using h)
    · by_contra! hz; have : b=0 := by omega
      subst b; exact square_ne_prime hp a (by simpa using h)
  by_cases hx : 0≤x
  · by_cases hy : 0≤y
    · exact xy x y hx hy he
    · by_cases hs : 0≤x+y
      · exact xy (-y) (x+y) (by omega) hs (by nlinarith)
      · exact xy x (-(x+y)) hx (by omega) (by nlinarith)
  · by_cases hy : 0≤y
    · by_cases hs : 0≤x+y
      · exact xy (-x) (x+y) (by omega) hs (by nlinarith)
      · exact xy y (-(x+y)) hy (by omega) (by nlinarith)
    · exact xy (-x) (-y) (by omega) (by omega) (by nlinarith)

private lemma short_norm {p : ℕ} (hp : p.Prime) (m : ZMod p) (hm : m^2+m+1=0) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+u*v+v^2=(p:ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  let s := p.sqrt
  have hsq : s*s < p := by
    have h := Nat.sqrt_le p
    change s*s ≤ p at h
    by_contra! ht
    have eq : s*s=p := by omega
    exact square_ne_prime hp (s:ℤ) (by exact_mod_cast (show s^2=p by simpa [pow_two] using eq))
  let f : Fin (s+1) × Fin (s+1) → ZMod p := fun z => z.1.val-m*z.2.val
  have card : Fintype.card (ZMod p) < Fintype.card (Fin (s+1) × Fin (s+1)) := by
    simpa [s, Fintype.card_prod, ZMod.card] using Nat.lt_succ_sqrt p
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let x : ℤ := (a.1.val:ℤ)-b.1.val
  let y : ℤ := (a.2.val:ℤ)-b.2.val
  have hx : -(s:ℤ) ≤ x ∧ x ≤ (s:ℤ) := by dsimp [x]; have := a.1.isLt; have := b.1.isLt; omega
  have hy : -(s:ℤ) ≤ y ∧ y ≤ (s:ℤ) := by dsimp [y]; have := a.2.isLt; have := b.2.isLt; omega
  have hne : x≠0 ∨ y≠0 := by
    by_contra! h; apply hab; apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at h <;> omega
  have hcast : (x : ZMod p)=m*(y : ZMod p) := by
    dsimp [f] at he; dsimp [x,y]; push_cast; linear_combination he
  have hd : (p:ℤ) ∣ x^2+x*y+y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; rw [hcast]; linear_combination y^2 * hm
  obtain ⟨q,hq⟩ := hd
  have hs : (s:ℤ)*s < (p:ℤ) := by exact_mod_cast hsq
  have pos : 0<x^2+x*y+y^2 := by
    rcases hne with h|h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg y, sq_nonneg (x+y)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg x, sq_nonneg (x+y)]
  have xx : x*x ≤ (s:ℤ)*s := by nlinarith [mul_nonneg (by linarith [hx.1] : 0≤(s:ℤ)+x) (by linarith [hx.2] : 0≤(s:ℤ)-x)]
  have yy : y*y ≤ (s:ℤ)*s := by nlinarith [mul_nonneg (by linarith [hy.1] : 0≤(s:ℤ)+y) (by linarith [hy.2] : 0≤(s:ℤ)-y)]
  have bound : x^2+x*y+y^2 < 3*(p:ℤ) := by nlinarith [sq_nonneg (x-y)]
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have qpos : 0<q := by by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos pp.le hn]
  have qlt : q<3 := by by_contra! hn; nlinarith [mul_nonneg pp.le (show 0≤q-3 by omega)]
  have oddp : p%2=1 := by
    by_contra! hh
    have pe : p=2 := hp.eq_two_or_odd.resolve_right (by simpa [Nat.odd_iff] using hh)
    subst p; fin_cases m <;> revert hm <;> decide
  have qone : q=1 := by
    by_contra! h
    have htwo : q=2 := by omega
    have par : (x^2+x*y+y^2)%4 ≠ 2 := by
      have hx4 : x%4<4 := Int.emod_lt_of_pos _ (by decide)
      have hy4 : y%4<4 := Int.emod_lt_of_pos _ (by decide)
      have hx0 : 0≤x%4 := Int.emod_nonneg _ (by decide)
      have hy0 : 0≤y%4 := Int.emod_nonneg _ (by decide)
      have form : (x^2+x*y+y^2)%4 = ((x%4)^2+(x%4)*(y%4)+(y%4)^2)%4 := by
        simp [pow_two,Int.add_emod,Int.mul_emod]
      rw [form]; interval_cases x%4 <;> interval_cases y%4 <;> decide
    rw [hq,htwo] at par; omega
  apply norm_positive hp x y
  simpa [qone] using hq


private lemma parameters {p : ℕ} (hp : p.Prime) (m d : ℤ)
    (hm : (p:ℤ) ≤ m) (hd : 0<d) (hd2 : d≤2)
    (hdp : (d : ZMod p)≠0) (hroot : (p:ℤ) ∣ m^2+d*m+d^2) :
    ∃ u v h j : ℤ, 0<u ∧ 0<v ∧ 0<h ∧ 0<j ∧
      v*j=u*h+d ∧ v*h+u*j+u*h=m := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hroot
  push_cast at hz
  have hr : ((m:ZMod p)/(d:ZMod p))^2+(m:ZMod p)/(d:ZMod p)+1=0 := by
    field_simp; linear_combination hz
  obtain ⟨a,b,ha,hb,hn⟩ := short_norm hp _ hr
  have hnorm : ((a:ZMod p)^2+a*b+b^2)=0 := by
    have e := congrArg (fun x:ℤ => (x:ZMod p)) hn
    simpa using e
  have prod : ((d:ZMod p)*a-m*b)*(d*b-m*a)=0 := by
    linear_combination ((a:ZMod p)*b)*hz - ((d:ZMod p)*m)*hnorm
  have orient : ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+u*v+v^2=(p:ℤ) ∧
      (d:ZMod p)*u=m*v := by
    rcases mul_eq_zero.mp prod with he|he
    · exact ⟨a,b,ha,hb,hn,sub_eq_zero.mp he⟩
    · exact ⟨b,a,hb,ha,by nlinarith,sub_eq_zero.mp he⟩
  obtain ⟨u,v,hu,hv,he,huv⟩ := orient
  have hh : (p:ℤ) ∣ m*v-d*u := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; linear_combination -huv
  have hj : (p:ℤ) ∣ u*m+d*(u+v) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    apply (mul_right_inj' hdp).mp
    linear_combination ((m:ZMod p)+d)*huv + (v:ZMod p)*hz
  obtain ⟨h,hh⟩ := hh
  obtain ⟨j,hj⟩ := hj
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have hup : 2*u < (p:ℤ) := by
    nlinarith [mul_nonneg (show 0≤u-1 by omega) hu.le,
      mul_nonneg (show 0≤v-1 by omega) hu.le, sq_nonneg (v-1)]
  have hpos : 0<h := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos pp.le hn,
      mul_nonneg (show 0≤v-1 by omega) (show 0≤ m by omega),
      mul_nonneg (show 0≤2-d by omega) hu.le]
  have jpos : 0<j := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos pp.le hn,
      mul_pos hd (show 0<u+v by omega),mul_nonneg hu.le (show 0≤ m by omega)]
  refine ⟨u,v,h,j,hu,hv,hpos,jpos,?_,?_⟩
  · apply (mul_right_inj' pp.ne').mp
    linear_combination u*hh - v*hj + d*he
  · apply (mul_right_inj' pp.ne').mp
    linear_combination -(v+u)*hh - u*hj + m*he

private lemma triple {n r x y z : ℤ} (hr : 0<r) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hs : x+y+z=n) (hp : x*y*z=r*(r+1)*(r+2)) :
    sumWithProduct 3 n.toNat := by
  refine ⟨r.toNat,by omega,![x.toNat,y.toNat,z.toNat],?_,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> omega
  · simp [Fin.sum_univ_succ]; omega
  · simp [Fin.prod_univ_succ]
    zify
    simp [le_of_lt,hr,hx,hy,hz]
    nlinarith

private lemma sum_upper {m u v h j : ℤ} (hu : 0<u) (hv : 0<v) (hh : 0<h) (hj : 0<j)
    (hd : v*j=u*h+1) (hs : v*h+u*j+u*h=m) :
    sumWithProduct 3 (m+2).toNat := by
  apply triple (r:=u*h) (x:=v*h) (y:=u*j) (z:=u*h+2) (mul_pos hu hh) (mul_pos hv hh)
    (mul_pos hu hj) (by nlinarith [mul_pos hu hh]) (by linarith)
  linear_combination u*h*(u*h+2)*hd

private lemma sum_lower {m u v h j : ℤ} (hm : 5≤ m) (hu : 0<u) (hv : 0<v) (hh : 0<h) (hj : 0<j)
    (hd : v*j=u*h+1) (hs : v*h+u*j+u*h=m) :
    sumWithProduct 3 (m-1).toNat := by
  have htwo : 1<u*h := by
    by_contra! hn
    have he : u*h=1 := by have := mul_pos hu hh; omega
    have ub : u≤u*h := by nlinarith [mul_nonneg hu.le (show 0≤h-1 by omega)]
    have hb : h≤u*h := by nlinarith [mul_nonneg hh.le (show 0≤u-1 by omega)]
    have u1 : u=1 := by omega
    have h1 : h=1 := by omega
    subst u; subst h
    have vj : v*j=2 := by linarith
    have : v+j≤3 := by nlinarith [mul_nonneg (show 0≤v-1 by omega) (show 0≤j-1 by omega)]
    linarith
  apply triple (r:=u*h-1) (x:=v*h) (y:=u*j) (z:=u*h-1) (by omega) (mul_pos hv hh)
    (mul_pos hu hj) (by omega) (by linarith)
  linear_combination u*h*(u*h-1)*hd

private lemma sum_middle {m u v h j : ℤ} (hu : 0<u) (hv : 0<v) (hh : 0<h) (hj : 0<j)
    (hd : v*j=u*h+2) (hs : v*h+u*j+u*h=m) :
    sumWithProduct 3 (m+1).toNat := by
  apply triple (r:=u*h) (x:=v*h) (y:=u*j) (z:=u*h+1) (mul_pos hu hh) (mul_pos hv hh)
    (mul_pos hu hj) (by nlinarith [mul_pos hu hh]) (by linarith)
  linear_combination u*h*(u*h+1)*hd

private lemma composite_factor (m : ℕ) (hm : 1≤ m) (hc : ¬(m^2+m+1).Prime) :
    ∃ p : ℕ, p.Prime ∧ p≤ m ∧ p ∣ m^2+m+1 := by
  let a := m^2+m+1
  have ha : a≠1 := by dsimp [a]; omega
  have hs := Nat.minFac_sq_le_self (show 0<a by dsimp [a]; omega) hc
  refine ⟨a.minFac,Nat.minFac_prime ha,?_,Nat.minFac_dvd a⟩
  by_contra! h
  have hl := Nat.mul_self_le_mul_self (show m+1≤a.minFac by omega)
  dsimp [a] at hs
  nlinarith

theorem composite_shift (m : ℕ) (hm : 5≤ m) (hc : ¬(m^2+m+1).Prime) :
    sumWithProduct 3 (m+2) ∧ sumWithProduct 3 (m-1) ∧ sumWithProduct 3 (2*m+1) := by
  obtain ⟨p,hp,hpm,hpd⟩ := composite_factor m (by omega) hc
  let : Fact p.Prime := ⟨hp⟩
  have hd : ((p:ℤ) ∣ (m:ℤ)^2 + 1*m + 1^2) := by
    simpa using (show (p:ℤ) ∣ (m:ℤ)^2+m+1 by exact_mod_cast hpd)
  obtain ⟨u,v,h,j,hu,hv,hh,hj,hd,hs⟩ := parameters hp (m:ℤ) 1
    (by exact_mod_cast hpm) (by decide) (by decide) (by simp) hd
  refine ⟨?_,?_,?_⟩
  · have eq : ((m:ℤ)+2).toNat=m+2 := by omega
    simpa [eq] using sum_upper hu hv hh hj hd hs
  · have eq : ((m:ℤ)-1).toNat=m-1 := by omega
    simpa [eq] using sum_lower (by exact_mod_cast hm) hu hv hh hj hd hs
  · have eq : (2*(m:ℤ)+1).toNat=2*m+1 := by omega
    rw [←eq]
    exact sum_middle hu hv (show 0<2*h by omega) (show 0<2*j by omega)
      (by linear_combination 2*hd) (by linear_combination 2*hs)

theorem even_middle (n : ℕ) (hn : 6≤n) (he : n%2=0) (hc : ¬(n^2+3).Prime) :
    sumWithProduct 3 n := by
  let a:=n^2+3
  let p:=a.minFac
  have pp : p.Prime := Nat.minFac_prime (by dsimp [a]; omega)
  have dp : p ∣ a := Nat.minFac_dvd _
  have p_ne : p≠2 := by
    intro hh
    have : 2 ∣ n^2+3 := by simpa only [hh] using (show p ∣ n^2+3 from dp)
    have : (n^2+3)%2=0 := Nat.mod_eq_zero_of_dvd this
    simp [Nat.add_mod,Nat.pow_mod n 2 2,he] at this
  have pl : p≤n := by
    have sq := Nat.minFac_sq_le_self (show 0<a by dsimp [a]; omega) hc
    change p^2 ≤ n^2+3 at sq
    by_contra! h
    nlinarith [Nat.mul_self_le_mul_self (show n+1≤p by omega)]
  have pn : p<n := by
    have odd := pp.eq_two_or_odd.resolve_left p_ne
    omega
  have pp2 : 2<p := by have := pp.two_le; omega
  let : Fact p.Prime := ⟨pp⟩
  have two : ((2:ℤ):ZMod p)≠0 := by
    norm_cast
    have h : ¬ p ∣ 2 := fun z => (not_le.mpr pp2) (Nat.le_of_dvd (by decide) z)
    simpa [←ZMod.natCast_eq_zero_iff] using h
  have dz : (p:ℤ) ∣ ((n:ℤ)-1)^2+2*((n:ℤ)-1)+2^2 := by
    convert (show (p:ℤ) ∣ (n:ℤ)^2+3 by exact_mod_cast dp) using 1 <;> ring
  obtain ⟨u,v,h,j,hu,hv,hh,hj,hd,hs⟩ := parameters pp ((n:ℤ)-1) 2
    (by omega) (by decide) (by decide) two dz
  simpa using sum_middle hu hv hh hj hd hs

theorem outside_prime_triple (n : ℕ) (hn : 11≤n) (he : ¬(((n-2)^2+(n-2)+1).Prime ∧ ((n+1)^2+(n+1)+1).Prime ∧
  (if n%2=0 then n^2+3 else ((n/2)^2+n/2+1)).Prime)) : sumWithProduct 3 n := by
  by_cases ha : ((n-2)^2+(n-2)+1).Prime
  · by_cases hb : ((n+1)^2+(n+1)+1).Prime
    · have hc := fun hp => he ⟨ha,hb,hp⟩
      by_cases even : n%2=0
      · exact even_middle n (by omega) even (by simpa [even] using hc)
      · have hh : ¬((n/2)^2+n/2+1).Prime := by simpa [even] using hc
        have hc' := (composite_shift (n/2) (by omega) hh).2.2
        convert hc' using 1; omega
    · simpa using (composite_shift (n+1) (by omega) hb).2.1
  · have hc' := (composite_shift (n-2) (by omega) ha).1
    convert hc' using 1; omega

end FirstFilters

namespace FurtherFilters

private lemma nonsq (x y : ℤ) (h : x^2 = 69*y^2) : x=0 ∧ y=0 := by
  suffices aux : ∀ n : ℕ, ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → b = n → a^2 = 69*b^2 → b=0 by
    have hz : |y| = 0 := aux y.natAbs |x| |y| (abs_nonneg _) (abs_nonneg _)
      (by simp) (by simpa [sq_abs] using h)
    have hz' := abs_eq_zero.mp hz
    exact ⟨by nlinarith, hz'⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b ha hb hn he
    by_contra hne
    have hp : 0 < b := by omega
    have lo : 8*b < a := by nlinarith
    have hi : 8*a < 69*b := by nlinarith
    have z := ih (a-8*b).toNat (by omega) (69*b-8*a) (a-8*b) (by omega) (by omega)
      (by omega) (by nlinarith)
    omega
private lemma square_ne_prime {p : ℕ} (hp : p.Prime) (a : ℤ) : a^2 ≠ (p:ℤ) := by
  intro he
  have hh : a.natAbs * a.natAbs = p := by
    simpa [pow_two,Int.natAbs_mul] using congrArg Int.natAbs he
  have hd : a.natAbs ∣ p := ⟨_,hh.symm⟩
  rcases (Nat.dvd_prime hp).mp hd with h|h
  · rw [h] at hh; have := hp.two_le; omega
  · rw [h] at hh; have := hp.two_le; nlinarith



private lemma triple {n r x y z : ℤ} (hr : 0<r) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hs : x+y+z=n) (hp : x*y*z=r*(r+1)*(r+2)) :
    sumWithProduct 3 n.toNat := by
  refine ⟨r.toNat,by omega,![x.toNat,y.toNat,z.toNat],?_,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> omega
  · simp [Fin.sum_univ_succ]; omega
  · simp [Fin.prod_univ_succ]
    zify
    simp [le_of_lt,hr,hx,hy,hz]
    nlinarith



set_option maxHeartbeats 2000000 in
private lemma short69 {p : ℕ} (hp : p.Prime) (m : ZMod p) (hm : m^2=69) :
    ∃ x y k : ℤ, x^2 - 69*y^2 = 4*k*p ∧ k ≠ 0 ∧ |k| ≤ 4 := by
  by_cases htwo : p = 2
  · subst p
    exact ⟨50, 6, 2, by norm_num⟩
  let : Fact p.Prime := ⟨hp⟩
  let s := (18*p).sqrt
  let t := (18*p/69).sqrt
  have hcard : p*2 < (s+1)*(t+1) := by
    have hs : 18*p < (s+1)*(s+1) := Nat.lt_succ_sqrt _
    have ht : 18*p < (t+1)*(t+1)*69 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 69)).mp (Nat.lt_succ_sqrt _)
    have hrect := Nat.mul_lt_mul_of_lt_of_le' hs ht.le
      (Nat.mul_pos (by decide : 0 < 18) hp.pos)
    by_contra! hsmall
    have hsq := Nat.mul_self_le_mul_self hsmall
    linarith only [hrect, hsq, Nat.zero_le (p*p)]
  let f : Fin (s+1) × Fin (t+1) → ZMod p × Fin 2 := fun z =>
    (z.1.val - m*z.2.val, ⟨(z.1.val + z.2.val) % 2, Nat.mod_lt _ (by decide)⟩)
  have card : Fintype.card (ZMod p × Fin 2) < Fintype.card (Fin (s+1) × Fin (t+1)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, ZMod.card] using hcard
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let x : ℤ := (a.1.val : ℤ) - b.1.val
  let y : ℤ := (a.2.val : ℤ) - b.2.val
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply hab
    apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at h <;> omega
  have hcast : (x : ZMod p) = m*(y : ZMod p) := by
    have heq := congrArg Prod.fst he
    dsimp [f] at heq
    dsimp [x,y]
    push_cast
    linear_combination heq
  have hd : (p : ℤ) ∣ x^2 - 69*y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hcast, mul_pow, hm]
    ring
  have hd4 : (4 : ℤ) ∣ x^2 - 69*y^2 := by
    have heq := congrArg Fin.val (congrArg Prod.snd he)
    change (a.1.val + a.2.val) % 2 = (b.1.val + b.2.val) % 2 at heq
    obtain ⟨z,hz⟩ : ∃ z : ℤ, x = y + 2*z := by
      refine ⟨(x-y)/2, ?_⟩
      dsimp [x,y]
      omega
    exact ⟨z^2 + z*y - 17*y^2, by rw [hz]; ring⟩
  have hp4 : ¬ (p : ℤ) ∣ 4 := by
    intro h
    have hh : p ∣ 4 := by exact_mod_cast h
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hh
    have hodd := hp.eq_two_or_odd.resolve_left htwo
    have hl := hp.two_le
    rw [show p = 3 by omega] at hh
    norm_num at hh
  obtain ⟨w,hw⟩ := hd4
  rw [hw] at hd
  obtain ⟨k,hk⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).resolve_left hp4
  have hnorm : x^2 - 69*y^2 = 4*k*p := by rw [hw,hk]; ring
  refine ⟨x,y,k,hnorm,?_,?_⟩
  · intro hk0
    obtain ⟨hx,hy⟩ := nonsq x y (by rw [hk0] at hnorm; linarith only [hnorm])
    exact hne.elim (· hx) (· hy)
  · have hx : -(s:ℤ) ≤ x ∧ x ≤ (s:ℤ) := by
      dsimp [x]; have := a.1.isLt; have := b.1.isLt; omega
    have hy : -(t:ℤ) ≤ y ∧ y ≤ (t:ℤ) := by
      dsimp [y]; have := a.2.isLt; have := b.2.isLt; omega
    have hs : (s:ℤ)*s ≤ 18*p := by
      exact_mod_cast (show s*s ≤ 18*p from Nat.sqrt_le _)
    have ht : (t:ℤ)*t*69 ≤ 18*p := by
      have h : t*t*69 ≤ 18*p :=
        (Nat.mul_le_mul_right 69 (Nat.sqrt_le (18*p/69))).trans (Nat.div_mul_le_self _ _)
      exact_mod_cast h
    have xx : x^2 ≤ 18*p := by
      linarith only [hs, mul_nonneg (by omega : 0 ≤ (s:ℤ)+x) (by omega : 0 ≤ (s:ℤ)-x)]
    have yy : 69*y^2 ≤ 18*p := by
      linarith only [ht, mul_nonneg (by omega : 0 ≤ (t:ℤ)+y) (by omega : 0 ≤ (t:ℤ)-y)]
    have pp : (0:ℤ) < p := by exact_mod_cast hp.pos
    rw [abs_le]
    constructor
    · by_contra! h
      have hk5 : k ≤ -5 := by omega
      linarith only [hnorm, yy, sq_nonneg x, pp, mul_le_mul_of_nonneg_right hk5 pp.le]
    · by_contra! h
      have hk5 : 5 ≤ k := by omega
      linarith only [hnorm, xx, sq_nonneg y, pp, mul_le_mul_of_nonneg_right hk5 pp.le]

private lemma norm69_res (x y m : ℤ) :
    (x^2 - 69*y^2) % m = ((x%m)^2 - 69*(y%m)^2) % m := by
  simp [pow_two, Int.sub_emod, Int.mul_emod]

set_option maxHeartbeats 2000000 in
private lemma norm69_forbidden (x y : ℤ) :
    (x^2 - 69*y^2)%3 ≠ 2 ∧ (x^2 - 69*y^2)%9 ≠ 6 ∧
      (x^2 - 69*y^2)%16 ≠ 8 := by
  constructor
  · rw [norm69_res]
    have hx : 0 ≤ x%3 ∧ x%3 < 3 := by omega
    have hy : 0 ≤ y%3 ∧ y%3 < 3 := by omega
    obtain ⟨hx0,hx1⟩ := hx
    obtain ⟨hy0,hy1⟩ := hy
    interval_cases x%3 <;> interval_cases y%3 <;> decide
  constructor
  · rw [norm69_res]
    have hx : 0 ≤ x%9 ∧ x%9 < 9 := by omega
    have hy : 0 ≤ y%9 ∧ y%9 < 9 := by omega
    obtain ⟨hx0,hx1⟩ := hx
    obtain ⟨hy0,hy1⟩ := hy
    interval_cases x%9 <;> interval_cases y%9 <;> decide
  · rw [norm69_res]
    have hx : 0 ≤ x%16 ∧ x%16 < 16 := by omega
    have hy : 0 ≤ y%16 ∧ y%16 < 16 := by omega
    obtain ⟨hx0,hx1⟩ := hx
    obtain ⟨hy0,hy1⟩ := hy
    interval_cases x%16 <;> interval_cases y%16 <;> decide

set_option maxHeartbeats 2000000 in
private lemma norm69_halves (x y : ℤ) (h : (x^2 - 69*y^2)%8 = 0) :
    2*(x/2) = x ∧ 2*(y/2) = y := by
  rw [norm69_res] at h
  have hx : 0 ≤ x%8 ∧ x%8 < 8 := by omega
  have hy : 0 ≤ y%8 ∧ y%8 < 8 := by omega
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hy0,hy1⟩ := hy
  interval_cases ex : x%8 <;> interval_cases ey : y%8 <;> norm_num at h <;> omega

set_option maxHeartbeats 2000000 in
private lemma norm69_sixths (x y : ℤ) (h : (x^2 - 69*y^2)%6 = 0) :
    6*((9*x-69*y)/6) = 9*x-69*y ∧ 6*((9*y-x)/6) = 9*y-x := by
  rw [norm69_res] at h
  have hx : 0 ≤ x%6 ∧ x%6 < 6 := by omega
  have hy : 0 ≤ y%6 ∧ y%6 < 6 := by omega
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hy0,hy1⟩ := hy
  interval_cases ex : x%6 <;> interval_cases ey : y%6 <;> norm_num at h <;> omega

set_option maxHeartbeats 2000000 in
private lemma shrink69 {p : ℕ} (hp : p.Prime) (h3 : p%3=1) (x y k : ℤ)
    (hn : x^2 - 69*y^2 = 4*k*p) (hk : k ≠ 0) (hl : |k| ≤ 4) :
    ∃ a b : ℤ, a^2 - 69*b^2 = 4*p := by
  have hpodd : p%2=1 := by
    rcases hp.eq_two_or_odd with h|h
    · omega
    · simpa [Nat.odd_iff] using h
  have hcases : k=1 ∨ k=3 ∨ k=4 := by
    obtain ⟨hm3,hm9,hm16⟩ := norm69_forbidden x y
    rw [hn] at hm3 hm9 hm16
    obtain ⟨hlow,hhigh⟩ := abs_le.mp hl
    interval_cases k <;> norm_num at * <;> omega
  rcases hcases with rfl|rfl|rfl
  · exact ⟨x,y,by simpa using hn⟩
  · have h : (x^2 - 69*y^2)%6=0 := by rw [hn]; omega
    obtain ⟨ha,hb⟩ := norm69_sixths x y h
    let a := (9*x-69*y)/6
    let b := (9*y-x)/6
    change 6*a = _ at ha
    change 6*b = _ at hb
    refine ⟨a,b,?_⟩
    have he : 36*(a^2-69*b^2) = 36*(4*(p:ℤ)) := calc
      _ = (6*a)^2-69*(6*b)^2 := by ring
      _ = (9*x-69*y)^2-69*(9*y-x)^2 := by rw [ha,hb]
      _ = 12*(x^2-69*y^2) := by ring
      _ = _ := by rw [hn]; ring
    linarith
  · have h : (x^2 - 69*y^2)%8=0 := by rw [hn]; omega
    obtain ⟨ha,hb⟩ := norm69_halves x y h
    refine ⟨x/2,y/2,?_⟩
    have he : 4*((x/2)^2-69*(y/2)^2) = 4*(4*(p:ℤ)) := calc
      _ = (2*(x/2))^2-69*(2*(y/2))^2 := by ring
      _ = x^2-69*y^2 := by rw [ha,hb]
      _ = _ := by rw [hn]; ring
    linarith

set_option maxHeartbeats 2000000 in
private lemma unit69 {p : ℕ} (hp : p.Prime) (h3 : p%3=1)
    (h : ∃ x y : ℤ, x^2 - 69*y^2=4*p) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+9*u*v+3*v^2=(p:ℤ) := by
  classical
  have hex : ∃ n : ℕ, ∃ z : ℤ, (n:ℤ)^2 - 69*z^2 = 4*p := by
    obtain ⟨a,b,hab⟩ := h
    refine ⟨a.natAbs,b,?_⟩
    rwa [Int.natCast_natAbs, sq_abs]
  obtain ⟨z,hz⟩ := Nat.find_spec hex
  let x : ℤ := Nat.find hex
  let y : ℤ := |z|
  have hx : 0 ≤ x := Int.natCast_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have he : x^2 - 69*y^2 = 4*p := by
    dsimp [x,y]
    rwa [sq_abs]
  have hd : (2:ℤ) ∣ (x-9*y)^2 :=
    ⟨2*(p:ℤ)+75*y^2-9*x*y, by linear_combination he⟩
  obtain ⟨u,hu⟩ := Int.prime_two.dvd_of_dvd_pow hd
  have hform : u^2 + 9*u*y + 3*y^2 = (p:ℤ) := by
    have he' := he
    rw [show x = 2*u+9*y by omega] at he'
    nlinarith only [he']
  refine ⟨u,y,?_,?_,hform⟩
  · rcases lt_trichotomy u 0 with hneg|hzero|hpos
    · -- Multiplication by (25 - 3√69)/2 reduces the first coordinate.
      have hl : 0 < 25*u+9*y := by
        by_contra! hle
        have hs : 0 ≤ (207*y-25*x)*(207*y+25*x) :=
          mul_nonneg (by omega) (by omega)
        have hp' : (0:ℤ) < p := by exact_mod_cast hp.pos
        nlinarith only [hs, he, hp', sq_nonneg y]
      have hnew : ∃ t : ℤ, ((25*u+9*y).toNat:ℤ)^2 - 69*t^2 = 4*p := by
        refine ⟨3*u+y,?_⟩
        rw [Int.toNat_of_nonneg hl.le]
        linear_combination 4 * hform
      have hmin : x ≤ ((25*u+9*y).toNat : ℤ) :=
        Int.ofNat_le.mpr (Nat.find_min' hex hnew)
      rw [Int.toNat_of_nonneg hl.le] at hmin
      omega
    · rw [hzero] at hform
      have hdiv : 3*y^2 = (p:ℤ) := by simpa using hform
      omega
    · exact hpos
  · by_contra! hle
    rw [le_antisymm hle hy] at hform
    exact square_ne_prime hp u (by simpa using hform)



private lemma norm69 {p : ℕ} (hp : p.Prime) (h3 : p%3=1) (m : ZMod p)
    (hm : m^2=69) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+9*u*v+3*v^2=(p:ℤ) := by
  obtain ⟨x,y,k,hn,hk,hl⟩ := short69 hp m hm
  exact unit69 hp h3 (shrink69 hp h3 x y k hn hk hl)



private lemma realize3 {n d e a b k : ℤ} (ho : (d = -1 ∧ e = 1) ∨ (d = 1 ∧ e = -1) ∨ (d = 1 ∧ e = 2))
    (ha : 0<a) (hb : 0<b) (hk : 0<k) (ht : 1<b*k)
    (hc : (3*a^2+9*a*b+b^2)*k = 3*a*(n-3*d)-b*e) :
    sumWithProduct 3 n.toNat := by
  let t := b*k
  let z := n-3*(t+d)-a*k
  have hz : 3*a*z = b*(t+e) := by
    dsimp [z,t]
    linear_combination -hc
  change 1<t at ht
  have hde : -1 ≤ d ∧ -1 ≤ e := by omega
  have hpos : 0<z := by
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 3*a)
    rw [hz]
    exact mul_pos hb (by omega)
  have hprod : 3*(t+d)*(a*k)*z = t*(t+d)*(t+e) := by
    calc
      _ = k*(t+d)*(3*a*z) := by ring
      _ = _ := by rw [hz]; dsimp [t]; ring
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply triple (r:=t-1) (x:=3*(t + -1)) (y:=a*k) (z:=z)
      (by omega) (by omega) (by positivity) hpos (by dsimp [z]; ring)
    rw [hprod]; ring
  · apply triple (r:=t-1) (x:=3*(t+1)) (y:=a*k) (z:=z)
      (by omega) (by omega) (by positivity) hpos (by dsimp [z]; ring)
    rw [hprod]; ring
  · apply triple (r:=t) (x:=3*(t+1)) (y:=a*k) (z:=z)
      (by omega) (by omega) (by positivity) hpos (by dsimp [z]; ring)
    rw [hprod]


private lemma criterion3 {n d e : ℤ} (hn : 24 ≤ n) (ho : (d = -1 ∧ e = 1) ∨ (d = 1 ∧ e = -1) ∨ (d = 1 ∧ e = 2))
    {p : ℕ} (hp : p.Prime) (h3 : p%3=1) (hb : (p:ℤ) ≤ 2*n-6)
    (hd : (p:ℤ) ∣ 3*(n-3*d)^2+9*e*(n-3*d)+e^2) :
    sumWithProduct 3 n.toNat := by
  let s := n-3*d
  change (p:ℤ) ∣ 3*s^2+9*e*s+e^2 at hd
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have root : ∃ m : ZMod p, m^2=69 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    have he : e=1 ∨ e= -1 ∨ e=2 := by omega
    rcases he with rfl|rfl|rfl
    · refine ⟨((6*s+9:ℤ) : ZMod p), ?_⟩
      push_cast at hz ⊢
      linear_combination 12*hz
    · refine ⟨((6*s-9:ℤ) : ZMod p), ?_⟩
      push_cast at hz ⊢
      linear_combination 12*hz
    · refine ⟨((3*s+9:ℤ) : ZMod p), ?_⟩
      push_cast at hz ⊢
      linear_combination 3*hz
  obtain ⟨m,hm⟩ := root
  obtain ⟨u,v,hu,hv,hq⟩ := norm69 hp h3 m hm
  have hs : n-3 ≤ s := by dsimp [s]; omega
  have he2 : e ≤ 2 := by omega
  have hbig : 4*(p:ℤ) < s^2 := by nlinarith
  have hu2 : 2*u < s := by nlinarith [mul_pos hu hv]
  have hv2 : 2*v < s := by nlinarith [mul_pos hu hv]
  have hf : (p:ℤ) ∣ (u*s-e*v)*(3*v*s-e*u) := by
    have id : (u*s-e*v)*(3*v*s-e*u) = u*v*(3*s^2+9*e*s+e^2)-(p:ℤ)*s*e := by
      rw [← hq]
      ring
    rw [id]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hf with h|h
  · obtain ⟨k,hk⟩ := h
    have hpos : 0<k := by
      apply pos_of_mul_pos_right _ pp.le
      rw [←hk]
      nlinarith [mul_le_mul_of_nonneg_right he2 hv.le,
        mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) (show 0 ≤ s by omega)]
    apply realize3 (a:=u) (b:=3*v) (k:=k) ho hu (by omega) hpos
    · nlinarith
    · change (3*u^2+9*u*(3*v)+(3*v)^2)*k = 3*u*s-(3*v)*e
      rw [← hq] at hk
      linear_combination -3*hk
  · obtain ⟨k,hk⟩ := h
    have hpos : 0<k := by
      apply pos_of_mul_pos_right _ pp.le
      rw [←hk]
      nlinarith [mul_le_mul_of_nonneg_right he2 hu.le,
        mul_le_mul_of_nonneg_right (show 1 ≤ v by omega) (show 0 ≤ s by omega)]
    apply realize3 (a:=v) (b:=u) (k:=k) ho hv hu hpos
    · by_contra! hle
      have hu1 : u=1 := by nlinarith
      have hk1 : k=1 := by nlinarith
      rw [hu1,hk1] at hk
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ v by omega) (show 0 ≤ s by omega)]
    · change (3*v^2+9*v*u+u^2)*k = 3*v*s-u*e
      rw [← hq] at hk
      linear_combination -hk


private lemma no_square (x y : ℤ) (h : x^2 = 2*y^2) : x=0 ∧ y=0 := by
  suffices aux : ∀ n : ℕ, ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → b = n → a^2 = 2*b^2 → b=0 by
    have hz : |y| = 0 := aux y.natAbs |x| |y| (abs_nonneg _) (abs_nonneg _)
      (by simp) (by simpa [sq_abs] using h)
    have hz' := abs_eq_zero.mp hz
    exact ⟨by nlinarith, hz'⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b ha hb hn he
    by_contra hne
    have hp : 0 < b := by omega
    have lo : b < a := by nlinarith
    have hi : a < 2*b := by nlinarith
    have z := ih (a-b).toNat (by omega) (2*b-a) (a-b) (by omega) (by omega)
      (by omega) (by nlinarith)
    omega

private lemma norm_two {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (m : ZMod p) (hm : m^2=2) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+4*u*v+2*v^2=(p:ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  let s := p.sqrt
  have hsq : s*s < p := by
    have h := Nat.sqrt_le p
    change s*s ≤ p at h
    by_contra! ht
    have eq : s*s=p := by omega
    exact square_ne_prime hp (s:ℤ) (by exact_mod_cast (show s^2=p by simpa [pow_two] using eq))
  let f : Fin (s+1) × Fin (s+1) → ZMod p := fun z => z.1.val-m*z.2.val
  have card : Fintype.card (ZMod p) < Fintype.card (Fin (s+1) × Fin (s+1)) := by
    simpa [s, Fintype.card_prod, ZMod.card] using Nat.lt_succ_sqrt p
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let x : ℤ := (a.1.val:ℤ)-b.1.val
  let y : ℤ := (a.2.val:ℤ)-b.2.val
  have hx : -(s:ℤ) ≤ x ∧ x ≤ (s:ℤ) := by dsimp [x]; have := a.1.isLt; have := b.1.isLt; omega
  have hy : -(s:ℤ) ≤ y ∧ y ≤ (s:ℤ) := by dsimp [y]; have := a.2.isLt; have := b.2.isLt; omega
  have hne : x≠0 ∨ y≠0 := by
    by_contra! h; apply hab; apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at h <;> omega
  have hcast : (x : ZMod p)=m*(y : ZMod p) := by
    dsimp [f] at he; dsimp [x,y]; push_cast; linear_combination he
  have hd : (p:ℤ) ∣ 2*y^2-x^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hcast, mul_pow, hm]
    ring
  obtain ⟨q,hq⟩ := hd
  have hs : (s:ℤ)*s < (p:ℤ) := by exact_mod_cast hsq
  have xx : x*x ≤ (s:ℤ)*s := by nlinarith [mul_nonneg (by linarith [hx.1] : 0≤(s:ℤ)+x) (by linarith [hx.2] : 0≤(s:ℤ)-x)]
  have yy : y*y ≤ (s:ℤ)*s := by nlinarith [mul_nonneg (by linarith [hy.1] : 0≤(s:ℤ)+y) (by linarith [hy.2] : 0≤(s:ℤ)-y)]
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have hh : q=1 := by
    have low : 0 ≤ q := by
      by_contra! h
      nlinarith [sq_nonneg y, mul_nonpos_of_nonneg_of_nonpos pp.le (show q+1≤0 by omega)]
    have high : q<2 := by
      by_contra! h
      nlinarith [sq_nonneg x, mul_nonneg pp.le (show 0≤q-2 by omega)]
    have nz : q≠0 := by
      intro h
      obtain ⟨hx0,hy0⟩ := no_square x y (by nlinarith)
      exact hne.elim (· hx0) (· hy0)
    omega
  rw [hh,mul_one] at hq
  have hx0 : x ≠ 0 := by
    intro h
    have hd2 : 2 ∣ p := by
      have h2 : (2:ℤ) ∣ (p:ℤ) := ⟨y^2,by nlinarith⟩
      exact_mod_cast h2
    exact hodd (hp.eq_two_or_odd.resolve_right (by omega))
  have hlt : |x| < |y| := by
    have hu : |x|^2 < |y|^2 := by rw [sq_abs,sq_abs]; nlinarith
    nlinarith [abs_nonneg x, abs_nonneg y]
  refine ⟨|x|,|y|-|x|,abs_pos.mpr hx0,sub_pos.mpr hlt,?_⟩
  nlinarith [sq_abs x, sq_abs y]


private lemma realize {n d e a b k : ℤ} (ho : (d = -1 ∧ e = 1) ∨ (d = 1 ∧ e = -1) ∨ (d = 1 ∧ e = 2))
    (ha : 0<a) (hb : 0<b) (hk : 0<k) (ht : 1<b*k)
    (hc : (2*a^2+4*a*b+b^2)*k = 2*a*(n-2*d)-b*e) :
    sumWithProduct 3 n.toNat := by
  let t := b*k
  let z := n-2*(t+d)-a*k
  have hz : 2*a*z = b*(t+e) := by
    dsimp [z,t]
    linear_combination -hc
  change 1<t at ht
  have hde : -1 ≤ d ∧ -1 ≤ e := by omega
  have hpos : 0<z := by
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 2*a)
    rw [hz]
    exact mul_pos hb (by omega)
  have hprod : 2*(t+d)*(a*k)*z = t*(t+d)*(t+e) := by
    calc
      _ = k*(t+d)*(2*a*z) := by ring
      _ = _ := by rw [hz]; dsimp [t]; ring
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply triple (r:=t-1) (x:=2*(t + -1)) (y:=a*k) (z:=z)
      (by omega) (by omega) (by positivity) hpos (by dsimp [z]; ring)
    rw [hprod]; ring
  · apply triple (r:=t-1) (x:=2*(t+1)) (y:=a*k) (z:=z)
      (by omega) (by omega) (by positivity) hpos (by dsimp [z]; ring)
    rw [hprod]; ring
  · apply triple (r:=t) (x:=2*(t+1)) (y:=a*k) (z:=z)
      (by omega) (by omega) (by positivity) hpos (by dsimp [z]; ring)
    rw [hprod]


private lemma criterion {n d e : ℤ} (hn : 20 ≤ n) (ho : (d = -1 ∧ e = 1) ∨ (d = 1 ∧ e = -1) ∨ (d = 1 ∧ e = 2))
    {p : ℕ} (hp : p.Prime) (hodd : p≠2) (hb : (p:ℤ) ≤ 2*n-7)
    (hd : (p:ℤ) ∣ 2*(n-2*d+e)^2-e^2) :
    sumWithProduct 3 n.toNat := by
  let s := n-2*d
  change (p:ℤ) ∣ 2*(s+e)^2-e^2 at hd
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have he : e^2=1 ∨ e=2 := by
    rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have root : ∃ m : ZMod p, m^2=2 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rcases he with h|h
    · refine ⟨((2*(s+e):ℤ) : ZMod p), ?_⟩
      rw [h] at hz
      push_cast at hz ⊢
      linear_combination 2*hz
    · subst e
      have : Fact p.Prime := ⟨hp⟩
      have h2 : (2:ZMod p) ≠ 0 := by
        have hp2 : 2<p := by have := hp.two_le; omega
        intro h
        have he : (↑(2:ℕ) : ZMod p) = 0 := by simpa using h
        exact (not_le.mpr hp2) (Nat.le_of_dvd (by decide)
          ((ZMod.natCast_eq_zero_iff _ _).mp he))
      refine ⟨((s+2:ℤ) : ZMod p), ?_⟩
      push_cast at hz ⊢
      apply mul_left_cancel₀ h2
      linear_combination hz
  obtain ⟨m,hm⟩ := root
  obtain ⟨u,v,hu,hv,hq⟩ := norm_two hp hodd m hm
  have hs : n-2 ≤ s := by dsimp [s]; omega
  have he2 : e ≤ 2 := by omega
  have hbig : 4*(p:ℤ) < s^2 := by nlinarith
  have hu2 : 2*u < s := by nlinarith [mul_pos hu hv]
  have hv2 : 2*v < s := by nlinarith [mul_pos hu hv]
  have hf : (p:ℤ) ∣ (u*s-e*v)*(2*v*s-e*u) := by
    have id : (u*s-e*v)*(2*v*s-e*u) = u*v*(2*(s+e)^2-e^2)-(p:ℤ)*s*e := by
      rw [← hq]
      ring
    rw [id]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hf with h|h
  · obtain ⟨k,hk⟩ := h
    have hpos : 0<k := by
      apply pos_of_mul_pos_right _ pp.le
      rw [←hk]
      nlinarith [mul_le_mul_of_nonneg_right he2 hv.le,
        mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) (show 0 ≤ s by omega)]
    apply realize (a:=u) (b:=2*v) (k:=k) ho hu (by omega) hpos
    · nlinarith
    · change (2*u^2+4*u*(2*v)+(2*v)^2)*k = 2*u*s-(2*v)*e
      rw [← hq] at hk
      linear_combination -2*hk
  · obtain ⟨k,hk⟩ := h
    have hpos : 0<k := by
      apply pos_of_mul_pos_right _ pp.le
      rw [←hk]
      nlinarith [mul_le_mul_of_nonneg_right he2 hu.le,
        mul_le_mul_of_nonneg_right (show 1 ≤ v by omega) (show 0 ≤ s by omega)]
    apply realize (a:=v) (b:=u) (k:=k) ho hv hu hpos
    · by_contra! hle
      have hu1 : u=1 := by nlinarith
      have hk1 : k=1 := by nlinarith
      rw [hu1,hk1] at hk
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ v by omega) (show 0 ≤ s by omega)]
    · change (2*v^2+4*v*u+u^2)*k = 2*v*s-u*e
      rw [← hq] at hk
      linear_combination -hk


private lemma doubled {n : ℕ} (hn : 24 ≤ n) (hgap : ¬ sumWithProduct 3 n) :
    (2*(n+3)^2-1).Prime ∧ (2*(n-3)^2-1).Prime ∧
      (if n%2=0 then (n^2-2)/2 else n^2-2).Prime := by
  have use {q : ℕ} (hq : 1 < q) (hodd : q%2=1) (hsmall : q ≤ 2*(n+3)^2)
      (d e : ℤ) (ho : (d = -1 ∧ e = 1) ∨ (d = 1 ∧ e = -1) ∨ (d = 1 ∧ e = 2))
      (hd : (q:ℤ) ∣ 2*((n:ℤ)-2*d+e)^2-e^2) : q.Prime := by
    by_contra hc
    let p := q.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hdq : p ∣ q := Nat.minFac_dvd q
    have hp2 : p ≠ 2 := by intro h; rw [h] at hdq; omega
    have hsq : p^2 ≤ q := Nat.minFac_sq_le_self (by omega) hc
    have hb : p+7 ≤ 2*n := by
      by_contra! hl
      nlinarith
    apply hgap
    have hh := criterion (n:=(n:ℤ)) (by omega) ho hp hp2 (by omega)
      (dvd_trans (by exact_mod_cast hdq : (p:ℤ) ∣ (q:ℤ)) hd)
    simpa using hh
  have hn2 : 4 ≤ n^2 := by nlinarith
  constructor
  · have h1 : 2 ≤ (n+3)^2 := by nlinarith
    apply use (by omega) (by omega) (by omega) (-1) 1 (by decide)
    rw [Nat.cast_sub (by omega : 1 ≤ 2*(n+3)^2)]
    push_cast
    exact dvd_of_eq (by ring)
  constructor
  · have h1 : 2 ≤ (n-3)^2 := by
      have : 21 ≤ n-3 := by omega
      nlinarith
    have h2 : (n-3)^2 ≤ (n+3)^2 := Nat.pow_le_pow_left (by omega) _
    apply use (by omega) (by omega) (by omega) 1 (-1) (by decide)
    rw [Nat.cast_sub (by omega : 1 ≤ 2*(n-3)^2),Nat.cast_mul,Nat.cast_pow,
      Nat.cast_sub (by omega : 3 ≤ n)]
    push_cast
    exact dvd_of_eq (by ring)
  · have h1 : 6 ≤ n^2 := by nlinarith
    have h2 : n^2 ≤ 2*(n+3)^2 := by nlinarith
    have h3 : n^2%4 = (n%4)^2%4 := by simp [pow_two,Nat.mul_mod]
    have h4 : n^2%4 = 0 ∧ n%2=0 ∨ n^2%4=1 ∧ n%2=1 := by
      have hl : n%4 < 4 := by omega
      interval_cases hx : n%4 <;> norm_num at h3 <;> omega
    have heq : 2*((n:ℤ)-2*1+2)^2-2^2=2*((↑(n^2-2:ℕ)):ℤ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ n^2)]
      push_cast
      ring
    split
    · apply use (by omega) (by omega) (by omega) 1 2 (by decide)
      rw [heq]
      apply dvd_mul_of_dvd_right
      exact_mod_cast (show (n^2-2)/2 ∣ n^2-2 from ⟨2,by omega⟩)
    · apply use (by omega) (by omega) (by omega) 1 2 (by decide)
      rw [heq]
      exact dvd_mul_left _ _


theorem tripled {n : ℕ} (hn : 24 ≤ n) (hgap : ¬ sumWithProduct 3 n) :
    ∀ p : ℕ, p.Prime → p%3=1 → p+6 ≤ 2*n →
      ¬ ((p:ℤ) ∣ 3*(n:ℤ)^2+27*n+55 ∨ (p:ℤ) ∣ 3*(n:ℤ)^2-27*n+55 ∨
         (p:ℤ) ∣ 3*(n:ℤ)^2-23) := by
  intro p hp h3 hb h
  apply hgap
  suffices h : sumWithProduct 3 (n:ℤ).toNat by simpa using h
  rcases h with h|h|h
  · apply criterion3 (d:= -1) (e:=1) (by omega) (by decide) hp h3 (by omega)
    convert h using 1
    ring
  · apply criterion3 (d:=1) (e:= -1) (by omega) (by decide) hp h3 (by omega)
    convert h using 1
    ring
  · apply criterion3 (d:=1) (e:=2) (by omega) (by decide) hp h3 (by omega)
    convert h using 1
    ring

end FurtherFilters

namespace Reciprocal

private theorem fromDivisor (n i j k u v a b : ℤ) (p : ℕ)
    (hp : p.Prime) (hpbound : 2 * (p : ℤ) ≤ n)
    (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) (hm : 1 < a * b)
    (hidx : (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 0 ∧ k = 2))
    (hq : (p : ℤ) = (a * b * a) * u ^ 2 + u * v + (a * b * b) * v ^ 2)
    (hd : (p : ℤ) ∣ v * (a * b * n - (j - i)) - (a * b * a) * u * (k - i)) :
    ∃ r x y z : ℤ, 0 < r ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      x + y + z = n ∧ x * y * z = r * (r + 1) * (r + 2) ∧ a * b * x = r + j := by
  let m := a * b
  let A := m * a
  let B := m * b
  let s := m * n - (j - i)
  let e := k - i
  change (p : ℤ) = A * u ^ 2 + u * v + B * v ^ 2 at hq
  have hm2 : 2 ≤ m := by omega
  have hAn : 0 ≤ A := by dsimp [A, m]; positivity
  have hBn : 0 ≤ B := by dsimp [B, m]; positivity
  have hA : 2 ≤ A := by
    dsimp [A]
    nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ a - 1 by omega)]
  have hB : 2 ≤ B := by
    dsimp [B]
    nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ b - 1 by omega)]
  have huu : u ≤ u ^ 2 := by nlinarith [mul_nonneg hu.le (show 0 ≤ u - 1 by omega)]
  have hvv : v ≤ v ^ 2 := by nlinarith [mul_nonneg hv.le (show 0 ≤ v - 1 by omega)]
  have hp' := Nat.prime_iff_prime_int.mp hp
  have huvbound : A * u < (p : ℤ) := by
    linarith only [hq, mul_le_mul_of_nonneg_left huu hAn,
      mul_pos hu hv, mul_nonneg hBn (sq_nonneg v)]
  have hp3 : 3 ≤ (p : ℤ) := by
    nlinarith [mul_nonneg hAn (show 0 ≤ u - 1 by omega)]
  have hvbound : v < (p : ℤ) := by
    have hBv : v ≤ B * v := by
      simpa using mul_le_mul_of_nonneg_right (show 1 ≤ B by omega) hv.le
    linarith only [hq, hBv, mul_le_mul_of_nonneg_left hvv hBn,
      mul_nonneg hAn (sq_nonneg u), mul_pos hu hv]
  have he : 1 ≤ e ∧ e ≤ 2 := by dsimp [e]; omega
  have hs : (p : ℤ) * 4 - 2 ≤ s := by
    dsimp [s]
    have hmn : 2 * n ≤ m * n := by
      exact mul_le_mul_of_nonneg_right hm2 (by omega)
    omega
  obtain ⟨h, hh⟩ := hd
  change v * s - A * u * e = (p : ℤ) * h at hh
  have hhpos : 1 < h := by
    by_contra! hlow
    have low : s ≤ v * s := by
      nlinarith [mul_nonneg (show 0 ≤ v - 1 by omega) (show 0 ≤ s by omega)]
    have high : A * u * e ≤ 2 * (p : ℤ) := by
      exact (mul_le_mul_of_nonneg_left he.2 (mul_nonneg hAn hu.le)).trans (by linarith)
    have hmax : (p : ℤ) * h ≤ (p : ℤ) := by
      simpa using mul_le_mul_of_nonneg_left hlow (show 0 ≤ (p : ℤ) by omega)
    omega
  have hprod : v * (u * s + e * (u + B * v)) = (p : ℤ) * (u * h + e) := by
    linear_combination u * hh - e * hq
  have hdiv : (p : ℤ) ∣ u * s + e * (u + B * v) := by
    rcases hp'.dvd_or_dvd (show (p : ℤ) ∣ v * (u * s + e * (u + B * v)) from
      ⟨_, hprod⟩) with hdv | hdl
    · exact False.elim ((not_le_of_gt hvbound) (Int.le_of_dvd hv hdv))
    · exact hdl
  obtain ⟨l, hl⟩ := hdiv
  have hl1 : v * l = u * h + e := by
    have cancel : (p : ℤ) * (v * l - (u * h + e)) = 0 := by
      linear_combination hprod - v * hl
    exact sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_left (by omega))
  have hlpos : 0 < l := by
    apply pos_of_mul_pos_right _ hv.le
    rw [hl1]
    nlinarith [mul_pos hu (show 0 < h by omega)]
  have hsum : (u + B * v) * h + A * u * l = s := by
    have cancel : v * ((u + B * v) * h + A * u * l - s) = 0 := by
      linear_combination A * u * hl1 - hh - h * hq
    exact sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_left hv.ne')
  let r := u * h - i
  let x := n - (b * v * h + a * u * l)
  have hmX : m * x = r + j := by
    dsimp [x, r, A, B, s] at hsum ⊢
    linear_combination -hsum
  have hr : 0 < r := by
    have huh : h ≤ u * h := by
      simpa using mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) (show 0 ≤ h by omega)
    dsimp [r]
    omega
  have hxpos : 0 < x := pos_of_mul_pos_right (by rw [hmX]; omega) (by omega)
  have hz1 : r + i = u * h := by dsimp [r]; ring
  have hz2 : r + k = v * l := by dsimp [r]; dsimp [e] at hl1; omega
  have hp1 : (r + i) * (r + j) * (r + k) = r * (r + 1) * (r + 2) := by
    rcases hidx with h | h | h <;>
      obtain ⟨hi, hj, hk⟩ := h <;> rw [hi, hj, hk] <;> ring
  refine ⟨r, x, b * v * h, a * u * l, hr, hxpos, ?_, by positivity,
    by dsimp [x]; ring, ?_, hmX⟩
  · exact mul_pos (mul_pos hb hv) (by omega)
  · rw [← hp1, hz1, hz2, ← hmX]
    dsimp [m]
    ring

theorem reciprocal_prime (n i j k u v m : ℤ) (p : ℕ)
    (hp : p.Prime) (hpbound : 2 * (p : ℤ) ≤ n)
    (hu : 0 < u) (hv : 0 < v) (hm : 1 < m)
    (hidx : (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 0 ∧ k = 2))
    (hq : (p : ℤ) = m * u ^ 2 + u * v + m ^ 2 * v ^ 2)
    (hd : let s := m * n - (j - i); let e := k - i
          (p : ℤ) ∣ s ^ 2 + e * s + m ^ 3 * e ^ 2) :
    ∃ r x y z : ℤ, 0 < r ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      x + y + z = n ∧ x * y * z = r * (r + 1) * (r + 2) ∧ m * x = r + j := by
  let s := m * n - (j - i)
  let e := k - i
  have hid : (v * s - m * u * e) * (u * s - m ^ 2 * v * e) =
      u * v * (s ^ 2 + e * s + m ^ 3 * e ^ 2) - (p : ℤ) * s * e := by
    rw [hq]
    ring
  have hdiv : (p : ℤ) ∣ (v * s - m * u * e) * (u * s - m ^ 2 * v * e) := by
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiv with hl | hr
  · have key := fromDivisor n i j k u v 1 m p hp hpbound hu hv (by omega) (by omega)
      (by omega) hidx (by simpa [pow_two] using hq) (by simpa [s, e] using hl)
    simpa using key
  · have key := fromDivisor n i j k v u m 1 p hp hpbound hv hu (by omega) (by omega)
      (by omega) hidx (by simpa [pow_two, mul_comm u v, add_comm, add_left_comm, add_assoc] using hq)
      (by simpa [s, e, pow_two] using hr)
    simpa using key

end Reciprocal

private theorem notModSeven (n : ℕ) (hn : 24 ≤ n) (hmod : n % 7 ≠ 0) :
    sumWithProduct 3 n := by
  let t : ℤ := (n / 7 : ℕ)
  have ht : 3 ≤ t := by dsimp [t]; omega
  have hn' : (n : ℤ) = 7 * t + (n % 7 : ℕ) := by dsimp [t]; omega
  have hlt : n % 7 < 7 := Nat.mod_lt _ (by decide)
  suffices sumWithProduct 3 (Int.toNat (n : ℤ)) by simpa using this
  interval_cases eq : n % 7
  · omega
  · apply FirstFilters.triple (r := 2*t-1) (x := 2*t-1) (y := t) (z := 4*t+2)
      (by omega) (by omega) (by omega) (by omega)
    · omega
    · ring
  · apply FirstFilters.triple (r := 2*t) (x := 4*t) (y := 2*t+1) (z := t+1)
      (by omega) (by omega) (by omega) (by omega)
    · omega
    · ring
  · apply FirstFilters.triple (r := 2*t) (x := 2*t) (y := 4*t+2) (z := t+1)
      (by omega) (by omega) (by omega) (by omega)
    · omega
    · ring
  · apply FirstFilters.triple (r := 2*t) (x := t) (y := 4*t+2) (z := 2*t+2)
      (by omega) (by omega) (by omega) (by omega)
    · omega
    · ring
  · apply FirstFilters.triple (r := 2*t) (x := t) (y := 2*t+1) (z := 4*t+4)
      (by omega) (by omega) (by omega) (by omega)
    · omega
    · ring
  · apply FirstFilters.triple (r := 2*t+1) (x := 4*t+2) (y := t+1) (z := 2*t+3)
      (by omega) (by omega) (by omega) (by omega)
    · omega
    · ring

end OneLeaf507228

open OMA.S_mo_507228 OMA.R_mo_507228_R3_H2_R1 OneLeaf507228

theorem OMA.solution : OMA.R_mo_507228_R3_H2_R1.H1 := by
  intro n hn h
  rcases h with h | h | h
  · exact notModSeven n hn h
  · by_contra hgap
    have hfirst :
        ((n - 2)^2 + (n - 2) + 1).Prime ∧ ((n + 1)^2 + (n + 1) + 1).Prime ∧
            (if n % 2 = 0 then n^2 + 3 else (n / 2)^2 + n / 2 + 1).Prime := by
      by_contra hnone
      exact hgap (FirstFilters.outside_prime_triple n (by omega) hnone)
    obtain ⟨hplus, hminus, hmid⟩ := FurtherFilters.doubled hn hgap
    exact h ⟨hfirst, hplus, hminus, hmid, FurtherFilters.tripled hn hgap⟩
  · obtain ⟨m,u,v,i,j,k,p,hm,hu,hv,hidx,hp,hpb,hq,hpd⟩ := h
    obtain ⟨r,x,y,z,hr,hx,hy,hz,hs,hprod,_⟩ :=
      Reciprocal.reciprocal_prime n i j k u v m p hp (by exact_mod_cast hpb) hu hv hm hidx hq hpd
    simpa using FirstFilters.triple hr hx hy hz hs hprod
