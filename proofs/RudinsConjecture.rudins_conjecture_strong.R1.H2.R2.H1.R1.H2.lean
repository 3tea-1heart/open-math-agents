import OMAReductions.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2_H1_R1_H2
open Finset
def P (j : ℕ) : ℕ :=
  if j % 2 = 0 then j/2 * (3*(j/2)+1) else (j/2+1) * (3*(j/2)+2)

def roots (q a : ℕ) : Finset ℕ :=
  (range q).filter fun x => q.Coprime x ∧ x*x ≡ a*a [MOD q]

def factorCap (p e : ℕ) : ℕ :=
  if p = 2 then min 4 (2^(e-1)) else 2

def cap (q : ℕ) : ℕ := q.factorization.prod factorCap

theorem cap_mul {u v : ℕ} (h : u.Coprime v) :
    cap (u*v) = cap u * cap v := by
  unfold cap
  rw [Nat.factorization_mul_of_coprime h, Finsupp.prod_add_index_of_disjoint]
  simpa using h.disjoint_primeFactors

theorem cap_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    cap (p^e) = factorCap p e := by
  simp [cap, Nat.Prime.factorization_pow hp, Finsupp.prod, Finsupp.support_single p he.ne']

theorem root_mul {u v a : ℕ} (hu : 0 < u) (hv : 0 < v) (h : u.Coprime v) :
    (roots (u*v) a).card ≤ (roots u a).card * (roots v a).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (x % u, x % v))
  · intro x hx
    have hm := (mem_filter.mp hx).2
    refine mem_product.mpr ⟨?_, ?_⟩
    · have hd : u ∣ u*v := dvd_mul_right _ _
      have hco := hm.1.of_dvd_left hd
      have he := (Nat.mod_modEq x u)
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hu),
        by
          change u.gcd (x%u) = 1
          rw [Nat.gcd_comm, ← Nat.gcd_rec]
          exact hco,
        (he.mul he).trans (hm.2.of_dvd hd)⟩
    · have hd : v ∣ u*v := dvd_mul_left _ _
      have hco := hm.1.of_dvd_left hd
      have he := (Nat.mod_modEq x v)
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hv),
        by
          change v.gcd (x%v) = 1
          rw [Nat.gcd_comm, ← Nat.gcd_rec]
          exact hco,
        (he.mul he).trans (hm.2.of_dvd hd)⟩
  · intro x hx y hy eq
    have heq : x ≡ y [MOD u*v] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp
      ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
    exact heq.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
      (mem_range.mp (mem_filter.mp hy).1)

theorem signed_residue {m a x : ℕ} (hm : 0 < m)
    (h : x ≡ a [MOD m] ∨ x+a ≡ 0 [MOD m]) :
    x % m ∈ ({a%m, (m-a%m)%m} : Finset ℕ) := by
  rcases h with h | h
  · exact mem_insert.mpr (Or.inl h)
  · apply mem_insert.mpr
    right
    rw [mem_singleton]
    have ha := Nat.mod_modEq a m
    have hy : (m-a%m)+a ≡ 0 [MOD m] := by
      have hh := (Nat.ModEq.refl (m-a%m)).add ha
      rw [Nat.sub_add_cancel (Nat.mod_lt a hm).le] at hh
      exact hh.symm.trans Nat.modulus_modEq_zero
    have hh := h.trans hy.symm
    exact Nat.ModEq.add_right_cancel' a hh

theorem signed_card {q a m l : ℕ} (hm : 0 < m) (hql : q = l*m)
    (h : ∀ x ∈ roots q a, x ≡ a [MOD m] ∨ x+a ≡ 0 [MOD m]) :
    (roots q a).card ≤ 2*l := by
  let T : Finset ℕ := {a%m, (m-a%m)%m}
  have ht : T.card ≤ 2 := by
    dsimp [T]
    exact (card_insert_le _ _).trans (by simp)
  have hc : (roots q a).card ≤ (T ×ˢ range l).card := by
    apply card_le_card_of_injOn (fun x => (x%m, x/m))
    · intro x hx
      have hlt := mem_range.mp (mem_filter.mp hx).1
      exact mem_product.mpr ⟨signed_residue hm (h x hx),
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (hql ▸ hlt))⟩
    · intro x _ y _ e
      exact Nat.ext_div_modEq (congrArg Prod.snd e) (congrArg Prod.fst e)
  rw [card_product, card_range] at hc
  exact hc.trans (Nat.mul_le_mul_right l ht)

theorem odd_sign {p e x a : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hco : p.Coprime x) (h : x*x ≡ a*a [MOD p^e]) :
    x ≡ a [MOD p^e] ∨ x+a ≡ 0 [MOD p^e] := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd := Nat.modEq_iff_dvd.mp h
  have hprod : (p : ℤ)^e ∣ ((a:ℤ)-x)*((a:ℤ)+x) := by
    have heq : ((a:ℤ)-x)*((a:ℤ)+x) = ((a*a:ℕ):ℤ) - ((x*x:ℕ):ℤ) := by
      push_cast
      ring
    rw [heq]
    exact_mod_cast hd
  by_cases hh : (p:ℤ) ∣ (a:ℤ)-x
  · have hn : ¬(p:ℤ) ∣ (a:ℤ)+x := by
      intro hh'
      have hh'' : (p:ℤ) ∣ (2:ℤ)*x := by
        rw [show (2:ℤ)*x = ((a:ℤ)+x)-((a:ℤ)-x) by ring]
        exact dvd_sub hh' hh
      have hn' : p ∣ 2*x := by exact_mod_cast hh''
      rcases hp.dvd_mul.mp hn' with he | he
      · have hle := Nat.le_of_dvd (by decide : 0 < 2) he
        exact hp2 (by have := hp.two_le; omega)
      · exact (hp.coprime_iff_not_dvd.mp hco) he
    left
    apply Nat.modEq_iff_dvd.mpr
    have res := hpz.pow_dvd_of_dvd_mul_right e hn hprod
    exact_mod_cast res
  · right
    apply Nat.modEq_zero_iff_dvd.mpr
    have res := hpz.pow_dvd_of_dvd_mul_left e hh hprod
    rw [add_comm]
    exact_mod_cast res

theorem even_sign_aux {e : ℕ} (u v : ℤ) (h : (2:ℤ)^(e+1) ∣ u*v)
    (hu : u % 4 = 2) : (2:ℤ)^e ∣ v := by
  have hp : Prime (2:ℤ) := by norm_num
  have heu : u = 2*(u/2) := by omega
  have hnu : ¬(2:ℤ) ∣ u/2 := by omega
  rw [pow_succ', heu, mul_assoc] at h
  exact hp.pow_dvd_of_dvd_mul_left e hnu ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp h)

theorem even_sign {e x a : ℕ} (hx : x % 2 = 1) (ha : a % 2 = 1)
    (h : x*x ≡ a*a [MOD 2^(e+1)]) :
    x ≡ a [MOD 2^e] ∨ x+a ≡ 0 [MOD 2^e] := by
  have hxi : (x:ℤ) % 2 = 1 := by exact_mod_cast hx
  have hai : (a:ℤ) % 2 = 1 := by exact_mod_cast ha
  have hd := Nat.modEq_iff_dvd.mp h
  have hprod : (2 : ℤ)^(e+1) ∣ ((a:ℤ)-x)*((a:ℤ)+x) := by
    have heq : ((a:ℤ)-x)*((a:ℤ)+x) = ((a*a:ℕ):ℤ) - ((x*x:ℕ):ℤ) := by push_cast; ring
    rw [heq]
    exact_mod_cast hd
  by_cases heu : ((a:ℤ)-x) % 4 = 2
  · right
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [add_comm]
    exact_mod_cast even_sign_aux _ _ hprod heu
  · left
    apply Nat.modEq_iff_dvd.mpr
    have hev : ((a:ℤ)+x) % 4 = 2 := by omega
    have res := even_sign_aux _ _ ((show (2:ℤ)^(e+1) ∣ ((a:ℤ)+x)*((a:ℤ)-x) by rw [mul_comm]; exact hprod)) hev
    exact_mod_cast res

theorem roots_prime {p e a : ℕ} (hp : p.Prime) (he : 0 < e) (ha : (p^e).Coprime a) :
    (roots (p^e) a).card ≤ factorCap p e := by
  by_cases h2 : p = 2
  · subst p
    have ha' : a % 2 = 1 := by
      have hco := ha.of_dvd_left (dvd_pow_self 2 he.ne')
      have hn := Nat.prime_two.coprime_iff_not_dvd.mp hco
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have odd (x) (hx : x ∈ roots (2^(j+1)) a) : x % 2 = 1 := by
      have hco := (mem_filter.mp hx).2.1.of_dvd_left (dvd_pow_self 2 (by omega))
      have hn := Nat.prime_two.coprime_iff_not_dvd.mp hco
      omega
    by_cases hsmall : j < 2
    · have hcard : (roots (2^(j+1)) a).card ≤ 2^j := by
        rw [← card_range (2^j)]
        apply card_le_card_of_injOn (fun x => x/2)
        · intro x hx
          have hx' := mem_range.mp (mem_filter.mp hx).1
          rw [pow_succ] at hx'
          exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx')
        · intro x hx y hy e
          exact Nat.ext_div_modEq e ((odd _ hx).trans (odd _ hy).symm)
      interval_cases j <;> simpa [factorCap] using hcard
    · have hh : 4 ≤ 2^j := by
        calc 4 = 2^2 := by decide
             _ ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
      simpa [factorCap, Nat.succ_sub_one, min_eq_left hh] using
        (signed_card (q := 2^(j+1)) (m := 2^j) (l := 2) (a := a) (by positivity)
          (pow_succ' _ _) (fun x hx => even_sign (odd _ hx) ha' (mem_filter.mp hx).2.2))
  · have hcard := signed_card (q := p^e) (m := p^e) (l := 1) (a := a) (pow_pos hp.pos _)
      (by simp) (fun x hx => odd_sign hp h2
        ((mem_filter.mp hx).2.1.of_dvd_left (dvd_pow_self p he.ne')) (mem_filter.mp hx).2.2)
    simpa [factorCap, h2] using hcard

theorem roots_cap (q a : ℕ) (ha : q.Coprime a) : (roots q a).card ≤ cap q := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    rw [cap_prime_pow hp he]
    exact roots_prime hp he ha
  | zero => simp [roots, cap]
  | one => simp [roots, cap, range_one, Nat.modEq_one]
  | coprime u v hu hv hc iu iv =>
    rw [cap_mul hc]
    exact (root_mul (by omega) (by omega) hc).trans
      (Nat.mul_le_mul (iu (ha.of_dvd_left (dvd_mul_right u v)))
        (iv (ha.of_dvd_left (dvd_mul_left v u))))


def periodGap (q : ℕ) := if 2 ∣ q then q.lcm 16 else q

theorem cop_mod {q x : ℕ} (h : q.Coprime x) : q.Coprime (x%q) := by
  change q.gcd (x%q) = 1
  rw [Nat.gcd_comm, ← Nat.gcd_rec]
  exact h

theorem packing {q a r b D : ℕ} {S : Finset ℕ}
    (geom : ∀ x ∈ S, r ≤ x ∧ x ≤ b ∧ q.Coprime x ∧ x*x ≡ a*a [MOD q])
    (hd : 0 < D) (div : D ∣ q) (ha : q.Coprime a) :
    S.card ≤ cap D * (1+(b-r)/D) := by
  have hh : S.card ≤ (roots D a ×ˢ range (1+(b-r)/D)).card := by
    apply card_le_card_of_injOn (fun x => (x%D, (x-r)/D))
    · intro x hx
      obtain ⟨_, hxb, hco, hsq⟩ := geom x hx
      have he := Nat.mod_modEq x D
      exact mem_product.mpr ⟨
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),
          cop_mod (hco.of_dvd_left div), (he.mul he).trans (hsq.of_dvd div)⟩,
        mem_range.mpr (by
          change (x-r)/D < 1+(b-r)/D
          have := Nat.div_le_div_right (c := D) (Nat.sub_le_sub_right hxb r)
          omega)⟩
    · intro x hx y hy e
      have h1 : x ≡ y [MOD D] := congrArg Prod.fst e
      rw [← Nat.sub_add_cancel (geom x hx).1, ← Nat.sub_add_cancel (geom y hy).1] at h1
      have he := Nat.ext_div_modEq (congrArg Prod.snd e) (Nat.ModEq.add_right_cancel' r h1)
      have hxr := (geom x hx).1
      have hyr := (geom y hy).1
      omega
  rw [card_product, card_range] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (roots_cap D a (ha.of_dvd_left div)))

theorem vandermonde_dvd {x y z q : ℕ} (xy : x < y) (yz : y < z)
    (hy : x*x ≡ y*y [MOD q]) (hz : x*x ≡ z*z [MOD q]) :
    q ∣ (y-x)*(z-y)*(z-x) := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le xy.le
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le yz.le
  subst z
  subst y
  have h1 := hy.dvd'
  have h2 := hz.dvd'
  rw [show (x+u)*(x+u)-x*x = u*(2*x+u) by
    apply Nat.sub_eq_of_eq_add
    ring] at h1
  rw [show (x+u+v)*(x+u+v)-x*x = (u+v)*(2*x+u+v) by
    apply Nat.sub_eq_of_eq_add
    ring] at h2
  have hd := Nat.dvd_sub (dvd_mul_of_dvd_right h2 u) (dvd_mul_of_dvd_right h1 (u+v))
  rw [show u*((u+v)*(2*x+u+v)) - (u+v)*(u*(2*x+u)) = u*v*(u+v) by
    apply Nat.sub_eq_of_eq_add
    ring] at hd
  have e1 : x+u-x = u := by omega
  have e2 : x+u+v-(x+u) = v := by omega
  have e3 : x+u+v-x = u+v := by omega
  rw [e1,e2,e3]
  exact hd

theorem even_product (u v : ℕ) : 2 ∣ u*v*(u+v) := by
  by_cases hu : 2 ∣ u
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu v) (u+v)
  by_cases hv : 2 ∣ v
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv u) (u+v)
  exact dvd_mul_of_dvd_right (by omega : 2 ∣ u+v) (u*v)

theorem triple_gap {x y z q : ℕ} (xy : x < y) (yz : y < z)
    (cx : q.Coprime x) (cy : q.Coprime y) (cz : q.Coprime z)
    (hy : x*x ≡ y*y [MOD q]) (hz : x*x ≡ z*z [MOD q]) :
    4*periodGap q ≤ (z-x)^3 := by
  let u := y-x
  let v := z-y
  have hq := vandermonde_dvd xy yz hy hz
  have he : z-x = u+v := by dsimp [u,v]; omega
  rw [he] at hq ⊢
  change q ∣ u*v*(u+v) at hq
  have hpos : 0 < u*v*(u+v) := by
    have hu : 0 < u := by dsimp [u]; omega
    have hv : 0 < v := by dsimp [v]; omega
    positivity
  have hd : periodGap q ∣ u*v*(u+v) := by
    unfold periodGap
    split
    next even =>
      have ho (n) (h : q.Coprime n) : n % 2 = 1 := by
        have hn := Nat.prime_two.coprime_iff_not_dvd.mp (h.of_dvd_left even)
        omega
      have eu : 2 ∣ u := by dsimp [u]; have := ho _ cx; have := ho _ cy; omega
      have ev : 2 ∣ v := by dsimp [v]; have := ho _ cy; have := ho _ cz; omega
      apply Nat.lcm_dvd hq
      obtain ⟨s, hs⟩ := eu
      obtain ⟨t, ht⟩ := ev
      obtain ⟨w, hw⟩ := even_product s t
      refine ⟨w, ?_⟩
      calc u*v*(u+v) = 8*(s*t*(s+t)) := by rw [hs, ht]; ring
        _ = 16*w := by rw [hw]; ring
    next => exact hq
  have hh := Nat.le_of_dvd hpos hd
  have hs : 4*(u*v) ≤ (u+v)^2 := by nlinarith [sq_nonneg ((u:ℤ)-v)]
  nlinarith [Nat.mul_le_mul_right (u+v) hs]

theorem spread {S : Finset ℕ} {r b Q : ℕ} (hs : 5 ≤ S.card)
    (geom : ∀ x ∈ S, r ≤ x ∧ x ≤ b)
    (triple : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → 4*Q ≤ (z-x)^3) :
    4*Q ≤ ((b-r)/((S.card-1)/2))^3 := by
  let m := (S.card-1)/2
  let L := (b-r)/m
  let f := S.orderEmbOfFin rfl
  by_contra! hf
  change L^3 < 4*Q at hf
  have core (i : ℕ) (hi : i ≤ m) : r+i*(L+1) ≤ f ⟨2*i, by dsimp [m] at hi; omega⟩ := by
    induction i with
    | zero =>
      simpa using (geom _ (S.orderEmbOfFin_mem rfl ⟨0, by omega⟩)).1
    | succ i ih =>
      have hi' : i ≤ m := by omega
      have hm : 2*(i+1) < S.card := by dsimp [m] at hi; omega
      let a : Fin S.card := ⟨2*i, by omega⟩
      let c : Fin S.card := ⟨2*i+1, by omega⟩
      let d : Fin S.card := ⟨2*(i+1), hm⟩
      have h1 : a < c := by change 2*i < 2*i+1; omega
      have h2 : c < d := by change 2*i+1 < 2*(i+1); omega
      have ht := triple (f a) (S.orderEmbOfFin_mem rfl a) (f c) (S.orderEmbOfFin_mem rfl c)
        (f d) (S.orderEmbOfFin_mem rfl d) (f.strictMono h1) (f.strictMono h2)
      have hg : L+1 ≤ f d-f a := by
        by_contra! hh
        exact (not_lt_of_ge ((Nat.pow_le_pow_left (by omega : f d-f a ≤ L) 3).trans' ht)) hf
      have hi'' : r+i*(L+1) ≤ f a := ih hi'
      change r+(i+1)*(L+1) ≤ f d
      have hfd : f a ≤ f d := (f.strictMono (h1.trans h2)).le
      rw [Nat.add_mul, one_mul]
      omega
  have hm : 0 < m := by dsimp [m]; omega
  have hb := (geom _ (S.orderEmbOfFin_mem rfl ⟨2*m, by dsimp [m]; omega⟩)).2
  have hh := core m le_rfl
  change f ⟨2*m, _⟩ ≤ b at hb
  have hb' : (L+1)*m ≤ b-r := by rw [mul_comm]; omega
  have hd : b-r < (L+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (by dsimp [L]; omega)
  exact (not_lt_of_ge hb') hd


theorem odd_cap (n : ℕ) (ho : ¬2 ∣ n) : cap n = 2^n.primeFactors.card := by
  unfold cap Finsupp.prod
  rw [Nat.support_factorization, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact ho (Nat.dvd_of_mem_primeFactors hp)
  simp [factorCap, hp2]

theorem odd_product_bound (n k : ℕ) (ho : ¬2 ∣ n) (hk : k = 4 ∨ k = 5)
    (ht : k ≤ n.primeFactors.card) :
    (if k = 4 then 1155 else 15015) * 8^(n.primeFactors.card-k) ≤ n := by
  let small : Finset ℕ := {3,5,7,11}
  let s := n.primeFactors.filter (fun p => p ∈ small)
  let t := n.primeFactors.filter (fun p => p ∉ small)
  have hs : s ⊆ small := fun p hp => (mem_filter.mp hp).2
  have hs4 : s.card ≤ 4 := (card_le_card hs).trans (by decide)
  have hst : s.card + t.card = n.primeFactors.card :=
    card_filter_add_card_filter_not _
  have ht13 : 13^t.card ≤ ∏ p ∈ t, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    obtain ⟨hp, hn⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have h2 := pp.two_le
    by_contra! h13
    have hne : p ≠ 2 := by
      intro e
      exact ho (e ▸ Nat.dvd_of_mem_primeFactors hp)
    interval_cases p <;> norm_num [small] at *
  have hsmall : ∀ u ∈ small.powerset,
      (if k = 4 then 1155 else 15015) ≤ (∏ p ∈ u, p) * 13^(k-u.card) := by
    rcases hk with rfl | rfl <;> decide +kernel
  have hk4 : 4 ≤ k := by omega
  have h0 := hsmall s (mem_powerset.mpr hs)
  have h1 : t.card = (k-s.card) + (n.primeFactors.card-k) := by omega
  have h2 : 8^(n.primeFactors.card-k) ≤ 13^(n.primeFactors.card-k) :=
    Nat.pow_le_pow_left (by decide) _
  have hn : 0 < n := by
    by_contra! hh
    have : n = 0 := by omega
    simp [this] at ht
    omega
  calc
    (if k = 4 then 1155 else 15015) * 8^(n.primeFactors.card-k) ≤
        ((∏ p ∈ s, p) * 13^(k-s.card)) * 13^(n.primeFactors.card-k) :=
      Nat.mul_le_mul h0 h2
    _ = (∏ p ∈ s, p) * 13^t.card := by rw [h1, pow_add, mul_assoc]
    _ ≤ (∏ p ∈ s, p) * (∏ p ∈ t, p) := Nat.mul_le_mul_left _ ht13
    _ = ∏ p ∈ n.primeFactors, p := prod_filter_mul_prod_filter_not _ _ _
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem odd_product (n : ℕ) (ho : ¬2 ∣ n) (ht : 5 ≤ n.primeFactors.card) :
    15015 * 8^(n.primeFactors.card-5) ≤ n := by
  simpa using odd_product_bound n 5 ho (Or.inr rfl) ht

theorem odd_product_four (n : ℕ) (ho : ¬2 ∣ n) (ht : 4 ≤ n.primeFactors.card) :
    1155 ≤ n := by
  have h := odd_product_bound n 4 ho (Or.inl rfl) ht
  have low : 1 ≤ 8^(n.primeFactors.card-4) := Nat.one_le_pow _ _ (by decide)
  exact (Nat.le_mul_of_pos_right _ low).trans h

theorem period_le (q : ℕ) : q ≤ periodGap q := by
  by_cases h : 2 ∣ q
  · rw [periodGap, if_pos h]
    by_cases hq : q = 0
    · simp [hq]
    exact Nat.le_of_dvd (Nat.lcm_pos (Nat.pos_of_ne_zero hq) (by decide)) (Nat.dvd_lcm_left _ _)
  · simp [periodGap, h]

theorem large_cap {q : ℕ} (hq : 0 < q) (hqbig : 30324 ≤ q) :
    (3*cap q+6)^3 ≤ 256*periodGap q := by
  obtain ⟨e, n, hn, hqn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq.ne' 2 (by decide)
  let t := n.primeFactors.card
  have hc : (2^e).Coprime n :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hn).pow_left _
  have hpow : cap (2^e) ≤ 4 := by
    cases e with
    | zero => simp [cap]
    | succ e =>
      rw [cap_prime_pow Nat.prime_two (by omega)]
      simp [factorCap]
  have hcap : cap q ≤ 4*2^t := by
    rw [hqn, cap_mul hc, odd_cap n hn]
    exact Nat.mul_le_mul_right _ hpow
  by_cases ht : 5 ≤ t
  · let w := 2^(t-5)
    have hw0 : 1 ≤ w := Nat.one_le_pow _ _ (by decide)
    have hwt : 2^t = 32*w := by
      dsimp [w]
      conv_lhs => rw [show t = 5+(t-5) by omega, pow_add]
      rfl
    have hw8 : w^3 = 8^(t-5) := by dsimp [w]; rw [← pow_mul, mul_comm, pow_mul]; rfl
    have hnlarge : 15015*w^3 ≤ n := by
      rw [hw8]
      exact odd_product n hn ht
    cases e with
    | zero =>
      have hqeq : q = n := by simpa using hqn
      rw [hqeq, odd_cap n hn, periodGap, if_neg hn]
      change (3*2^t+6)^3 ≤ 256*n
      rw [hwt]
      have hlin : 3*(32*w)+6 ≤ 102*w := by omega
      calc
        _ ≤ (102*w)^3 := Nat.pow_le_pow_left hlin _
        _ ≤ 256*n := by rw [mul_pow]; omega
    | succ e =>
      have he2 : 2 ∣ q := by rw [hqn]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have hcop : (16:ℕ).Coprime n := (Nat.prime_two.coprime_iff_not_dvd.mpr hn).pow_left 4
      have hqnpos : 0 < periodGap q := hq.trans_le (period_le q)
      have h16n : 16*n ≤ periodGap q := by
        apply Nat.le_of_dvd hqnpos
        rw [periodGap, if_pos he2]
        exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_right _ _)
          ((hqn.symm ▸ dvd_mul_left n (2^(e+1))).trans (Nat.dvd_lcm_left _ _))
      have hlin : 3*cap q+6 ≤ 390*w := by rw [hwt] at hcap; omega
      calc
        _ ≤ (390*w)^3 := Nat.pow_le_pow_left hlin _
        _ ≤ 256*periodGap q := by rw [mul_pow]; omega
  · have hh : 2^t ≤ 16 := Nat.pow_le_pow_right (by decide) (by omega : t ≤ 4)
    have hn : (3*cap q+6)^3 ≤ 198^3 := Nat.pow_le_pow_left (by omega) _
    have hl := period_le q
    exact hn.trans (by omega)

theorem not_eight_cap {q : ℕ} (hq : 0 < q) (hqlo : 616 ≤ q) (hqhi : q < 30324)
    (h8 : ¬8 ∣ q) : (3*cap q+6)^3 ≤ 256*periodGap q := by
  obtain ⟨e, n, hn, hqn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq.ne' 2 (by decide)
  let t := n.primeFactors.card
  have hc : (2^e).Coprime n :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hn).pow_left _
  have capEq : cap q = cap (2^e)*2^t := by rw [hqn, cap_mul hc, odd_cap n hn]
  have hqe : e ≤ 2 := by
    by_contra! he
    apply h8
    rw [hqn]
    apply dvd_mul_of_dvd_left
    exact pow_dvd_pow 2 (by omega : 3 ≤ e)
  have nle : n ≤ q := by
    rw [hqn]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have b4 : 4 ≤ t → 1155 ≤ n := odd_product_four n hn
  have b5 : 5 ≤ t → 15015 ≤ n := by
    intro hh
    have hp := odd_product n hn hh
    have h : 1 ≤ 8^(t-5) := Nat.one_le_pow _ _ (by decide)
    exact (Nat.le_mul_of_pos_right _ h).trans hp
  have b6 : 6 ≤ t → 120120 ≤ n := by
    intro hh
    have hp := odd_product n hn (by omega : 5 ≤ t)
    have h : 8 ≤ 8^(t-5) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 8) (by omega : 1 ≤ t-5)
    exact (Nat.mul_le_mul_left 15015 h).trans hp
  have hQ := period_le q
  by_cases hqmid : 4146 ≤ q
  · have h32 : cap q ≤ 32 := by
      interval_cases e
      · have ht : t ≤ 5 := by by_contra! hh; have := b6 hh; omega
        have hh : 2^t ≤ 32 := Nat.pow_le_pow_right (by decide) ht
        have hc0 : cap (2^0) = 1 := by decide +kernel
        rw [capEq, hc0, one_mul]
        exact hh
      · have ht : t ≤ 5 := by by_contra! hh; have := b6 hh; omega
        have hh : 2^t ≤ 32 := Nat.pow_le_pow_right (by decide) ht
        have hc1 : cap (2^1) = 1 := by decide +kernel
        rw [capEq, hc1, one_mul]
        exact hh
      · have ht : t ≤ 4 := by
          by_contra! hh
          have := b5 hh
          norm_num at hqn
          omega
        have hh : 2^t ≤ 16 := Nat.pow_le_pow_right (by decide) ht
        have hc2 : cap (2^2) = 2 := by decide +kernel
        rw [capEq, hc2]
        omega
    exact (Nat.pow_le_pow_left (show 3*cap q+6 ≤ 102 by omega) 3).trans (by omega)
  · have h16 : cap q ≤ 16 := by
      interval_cases e
      · have ht : t ≤ 4 := by by_contra! hh; have := b5 hh; omega
        have hh : 2^t ≤ 16 := Nat.pow_le_pow_right (by decide) ht
        have hc0 : cap (2^0) = 1 := by decide +kernel
        rw [capEq, hc0, one_mul]
        exact hh
      · have ht : t ≤ 4 := by by_contra! hh; have := b5 hh; omega
        have hh : 2^t ≤ 16 := Nat.pow_le_pow_right (by decide) ht
        have hc1 : cap (2^1) = 1 := by decide +kernel
        rw [capEq, hc1, one_mul]
        exact hh
      · have ht : t ≤ 3 := by
          by_contra! hh
          have := b4 hh
          norm_num at hqn
          omega
        have hh : 2^t ≤ 8 := Nat.pow_le_pow_right (by decide) ht
        have hc2 : cap (2^2) = 2 := by decide +kernel
        rw [capEq, hc2]
        omega
    exact (Nat.pow_le_pow_left (show 3*cap q+6 ≤ 54 by omega) 3).trans (by omega)

theorem P_linear {k C : ℕ} (hk : 5 ≤ k) (hc : k ≤ C) :
    2*P (k-1) ≤ ((k-1)/2)*(3*C+6) := by
  let m := (k-1)/2
  have hm2 : 2*m ≤ k-1 := by dsimp [m]; omega
  unfold P
  split
  · change 2*(m*(3*m+1)) ≤ m*(3*C+6)
    rw [mul_left_comm 2 m]
    exact Nat.mul_le_mul_left m (by omega)
  · change 2*((m+1)*(3*m+2)) ≤ m*(3*C+6)
    have hm : 2 ≤ m := by dsimp [m]; omega
    have hm' : 2*m+2 ≤ k := by dsimp [m]; omega
    nlinarith [Nat.mul_le_mul_left m (show 6*m+6 ≤ 3*C by omega)]

theorem gap_certificate {k C Q d : ℕ} (hk : 5 ≤ k) (hc : k ≤ C)
    (hbig : (3*C+6)^3 ≤ 256*Q) (hshort : 2*d < P (k-1)) :
    (d/((k-1)/2))^3 < 4*Q := by
  let m := (k-1)/2
  let L := d/m
  have hm : 0 < m := by dsimp [m]; omega
  have hl : m*L ≤ d := Nat.mul_div_le _ _
  have hP := P_linear hk hc
  change 2*P (k-1) ≤ m*(3*C+6) at hP
  have hh : 4*L < 3*C+6 := by
    apply Nat.lt_of_mul_lt_mul_left
    show m*(4*L) < m*(3*C+6)
    rw [← mul_left_comm 4]
    omega
  change L^3 < 4*Q
  have ht := Nat.pow_lt_pow_left hh (by decide : 3 ≠ 0)
  rw [mul_pow] at ht
  omega


def smallWindow (q a d : ℕ) : Finset ℕ :=
  (range (d+1)).filter (fun i => (a+i)*(a+i) ≡ a*a [MOD q])

theorem card_smallWindow {q r b : ℕ} {S : Finset ℕ}
    (geom : ∀ x ∈ S, r ≤ x ∧ x ≤ b ∧ q.Coprime x ∧ x*x ≡ r*r [MOD q])
    {d : ℕ} (hd : b-r ≤ d) : S.card ≤ (smallWindow q (r%q) d).card := by
  apply card_le_card_of_injOn (fun x => x-r)
  · intro x hx
    obtain ⟨hr, hb, _, hs⟩ := geom x hx
    have he := Nat.mod_modEq r q
    have hx' : r%q+(x-r) ≡ x [MOD q] := by
      have hh := he.add (Nat.ModEq.refl (x-r))
      rwa [Nat.add_sub_of_le hr] at hh
    exact mem_filter.mpr ⟨mem_range.mpr (by change x-r < d+1; omega),
      (hx'.mul hx').trans (hs.trans (he.mul he).symm)⟩
  · intro x hx y hy he
    change x-r = y-r at he
    have hxr := (geom x hx).1
    have hyr := (geom y hy).1
    omega

def exceptional (q k : ℕ) : Prop :=
  (q = 24 ∨ q = 48) ∧ k = 8 ∨ (q = 120 ∨ q = 240) ∧ k = 16

instance (q k : ℕ) : Decidable (exceptional q k) := by unfold exceptional; infer_instance

theorem check24 : ∀ a ∈ range 24, (smallWindow 24 a 19).card < 8 ∧
    (8 ≤ (smallWindow 24 a 21).card → 5 ≤ a) := by
  decide +kernel

theorem check48 : ∀ a ∈ range 48, (48:ℕ).Coprime a → (smallWindow 48 a 21).card < 8 := by
  decide +kernel

private theorem windows120Through63 : ∀ a ∈ Icc 0 63, (120:ℕ).Coprime a →
    (smallWindow 120 a 91).card < 16 := by
  decide +kernel

private theorem windows120Through119 : ∀ a ∈ Icc 64 119, (120:ℕ).Coprime a →
    (smallWindow 120 a 91).card < 16 := by
  decide +kernel

theorem check120 : ∀ a ∈ range 120, (120:ℕ).Coprime a →
    (smallWindow 120 a 91).card < 16 := by
  intro a ha
  have hlt := mem_range.mp ha
  by_cases h63 : a ≤ 63
  · exact windows120Through63 a (mem_Icc.mpr (by omega))
  exact windows120Through119 a (mem_Icc.mpr (by omega))

private theorem windows240Through63 : ∀ a ∈ Icc 0 63, (240:ℕ).Coprime a →
    (smallWindow 240 a 91).card < 16 := by
  decide +kernel

private theorem windows240Through127 : ∀ a ∈ Icc 64 127, (240:ℕ).Coprime a →
    (smallWindow 240 a 91).card < 16 := by
  decide +kernel

private theorem windows240Through191 : ∀ a ∈ Icc 128 191, (240:ℕ).Coprime a →
    (smallWindow 240 a 91).card < 16 := by
  decide +kernel

private theorem windows240Through239 : ∀ a ∈ Icc 192 239, (240:ℕ).Coprime a →
    (smallWindow 240 a 91).card < 16 := by
  decide +kernel

theorem check240 : ∀ a ∈ range 240, (240:ℕ).Coprime a →
    (smallWindow 240 a 91).card < 16 := by
  intro a ha
  have hlt := mem_range.mp ha
  by_cases h63 : a ≤ 63
  · exact windows240Through63 a (mem_Icc.mpr (by omega))
  by_cases h127 : a ≤ 127
  · exact windows240Through127 a (mem_Icc.mpr (by omega))
  by_cases h191 : a ≤ 191
  · exact windows240Through191 a (mem_Icc.mpr (by omega))
  exact windows240Through239 a (mem_Icc.mpr (by omega))

theorem exceptions_closed {q r b : ℕ} {S : Finset ℕ}
    (geom : ∀ x ∈ S, r ≤ x ∧ x ≤ b ∧ q.Coprime x ∧ x*x ≡ r*r [MOD q])
    (hrs : r ∈ S) (hrb : r ≤ b)
    (ex : exceptional q S.card)
    (hshort : 2*(b-r) < P (S.card-1)) :
    q*P (S.card-1) ≤ 2*(b-r)*(b+r) := by
  have hr := (geom _ hrs).2.2.1
  have hm (q : ℕ) (hq : 0 < q) : r%q ∈ range q := mem_range.mpr (Nat.mod_lt _ hq)
  unfold exceptional at ex
  rcases ex with ⟨rfl | rfl, hk⟩ | ⟨rfl | rfl, hk⟩
  · have hval : P (S.card-1) = 44 := by rw [hk]; decide
    have h21 : b-r ≤ 21 := by omega
    have c21 := card_smallWindow geom h21
    have c := check24 (r%24) (hm 24 (by decide))
    have h5 : 5 ≤ r%24 := c.2 (hk ▸ c21)
    have h20 : 20 ≤ b-r := by
      by_contra! hn
      have c19 := card_smallWindow geom (by omega : b-r ≤ 19)
      omega
    have hrr : 5 ≤ r := h5.trans (Nat.mod_le _ _)
    rw [hval]
    nlinarith [Nat.mul_le_mul (show 40 ≤ 2*(b-r) by omega) (show 30 ≤ b+r by omega)]
  · have hval : P (S.card-1) = 44 := by rw [hk]; decide
    have h21 : b-r ≤ 21 := by omega
    have c21 := card_smallWindow geom h21
    have c := check48 (r%48) (hm 48 (by decide)) (cop_mod hr)
    omega
  · have hval : P (S.card-1) = 184 := by rw [hk]; decide
    have h91 : b-r ≤ 91 := by omega
    have c91 := card_smallWindow geom h91
    have c := check120 (r%120) (hm 120 (by decide)) (cop_mod hr)
    omega
  · have hval : P (S.card-1) = 184 := by rw [hk]; decide
    have h91 : b-r ≤ 91 := by omega
    have c91 := card_smallWindow geom h91
    have c := check240 (r%240) (hm 240 (by decide)) (cop_mod hr)
    omega


def SmallOK (q : ℕ) : Prop :=
  (3*cap q+6)^3 ≤ 256*periodGap q ∨
  ∀ k ∈ Icc 5 (cap q),
    let d := (P (k-1)-1)/2
    (d/((k-1)/2))^3 < 4*periodGap q ∨
      (∃ v ∈ q.divisors, cap v * (1+d/v) < k) ∨ exceptional q k

instance (q : ℕ) : Decidable (SmallOK q) := by unfold SmallOK; infer_instance

theorem far (small : ∀ q, 0 < q → q < 30324 → SmallOK q)
    (q r b : ℕ) (S : Finset ℕ) (hq : 0 < q) (hrs : r ∈ S) (hbs : b ∈ S)
    (hs : 5 ≤ S.card)
    (geom : ∀ x ∈ S, r ≤ x ∧ x ≤ b ∧ q.Coprime x ∧ x*x ≡ r*r [MOD q])
    (hwidth : b < r+q) (hfar : q ≤ r+b) :
    q*P (S.card-1) ≤ 2*(b*b-r*r) := by
  have hrc := (geom _ hrs).2.2.1
  have hrb := (geom _ hbs).1
  have hfact : b*b-r*r = (b-r)*(b+r) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrb
    rw [Nat.add_sub_cancel_left]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [hfact, ← mul_assoc]
  by_contra! hfail
  let d := b-r
  let k := S.card
  let m := (k-1)/2
  let p := P (k-1)
  change 2*d*(b+r) < q*p at hfail
  have hshort : 2*d < p := by
    apply Nat.lt_of_mul_lt_mul_left
    calc
      q*(2*d) = (2*d)*q := mul_comm _ _
      _ ≤ (2*d)*(b+r) := Nat.mul_le_mul_left _ (by omega)
      _ < q*p := hfail
  have hc : k ≤ cap q := by
    have hpack := packing geom hq (dvd_refl q) hrc
    have hdiv : (b-r)/q = 0 := Nat.div_eq_of_lt (by omega)
    simpa [hdiv] using hpack
  have hspread : 4*periodGap q ≤ (d/m)^3 :=
    spread hs (fun x hx => ⟨(geom x hx).1, (geom x hx).2.1⟩)
      (fun x hx y hy z hz xy yz => triple_gap xy yz (geom x hx).2.2.1
        (geom y hy).2.2.1 (geom z hz).2.2.1
        ((geom x hx).2.2.2.trans (geom y hy).2.2.2.symm)
        ((geom x hx).2.2.2.trans (geom z hz).2.2.2.symm))
  by_cases hqbig : 30324 ≤ q
  · exact (not_lt_of_ge hspread) (gap_certificate hs hc (large_cap hq hqbig) hshort)
  · have sm := small q hq (by omega)
    unfold SmallOK at sm
    rcases sm with hbig | hcases
    · exact (not_lt_of_ge hspread) (gap_certificate hs hc hbig hshort)
    · let D := (p-1)/2
      have hd : d ≤ D := by dsimp [D]; omega
      have hh := hcases k (mem_Icc.mpr ⟨hs, hc⟩)
      change (D/m)^3 < 4*periodGap q ∨
        (∃ v ∈ q.divisors, cap v * (1+D/v) < k) ∨ exceptional q k at hh
      rcases hh with hgap | ⟨v, hv, hpack⟩ | he
      · have hh : (d/m)^3 ≤ (D/m)^3 :=
          Nat.pow_le_pow_left (Nat.div_le_div_right hd) _
        exact (not_lt_of_ge (hspread.trans hh)) hgap
      · have hv' := Nat.mem_divisors.mp hv
        have hvpos : 0 < v := by
          by_contra! hv0
          have hz : v = 0 := by omega
          simp [hz, hq.ne'] at hv'
        have hcount := packing geom hvpos hv'.1 hrc
        have hdiv : (b-r)/v ≤ D/v := Nat.div_le_div_right hd
        exact (not_lt_of_ge (hcount.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hdiv 1)))) hpack
      · exact (not_lt_of_ge (exceptions_closed geom hrs hrb he hshort)) hfail


-- Moduli below 616 and multiples of eight are the remaining numerical cases.
-- Each range contains at most 64 inputs to the same kernel-checked test.
private theorem joinSmall (f : ℕ → ℕ) {lo mid hi : ℕ}
    (h₁ : ∀ q ∈ Icc lo mid, SmallOK (f q))
    (h₂ : ∀ q ∈ Icc (mid+1) hi, SmallOK (f q)) :
    ∀ q ∈ Icc lo hi, SmallOK (f q) := by
  intro q hq
  obtain ⟨hl, hh⟩ := mem_Icc.mp hq
  by_cases hm : q ≤ mid
  · exact h₁ q (mem_Icc.mpr ⟨hl, hm⟩)
  · exact h₂ q (mem_Icc.mpr ⟨by omega, hh⟩)

private theorem smallThrough64 : ∀ i ∈ Icc 1 64, SmallOK i := by
  decide +kernel

private theorem smallThrough128 : ∀ i ∈ Icc 65 128, SmallOK i := by
  decide +kernel

private theorem smallThrough192 : ∀ i ∈ Icc 129 192, SmallOK i := by
  decide +kernel

private theorem smallThrough256 : ∀ i ∈ Icc 193 256, SmallOK i := by
  decide +kernel

private theorem smallThrough320 : ∀ i ∈ Icc 257 320, SmallOK i := by
  decide +kernel

private theorem smallThrough384 : ∀ i ∈ Icc 321 384, SmallOK i := by
  decide +kernel

private theorem smallThrough448 : ∀ i ∈ Icc 385 448, SmallOK i := by
  decide +kernel

private theorem smallThrough512 : ∀ i ∈ Icc 449 512, SmallOK i := by
  decide +kernel

private theorem smallThrough576 : ∀ i ∈ Icc 513 576, SmallOK i := by
  decide +kernel

private theorem smallThrough615 : ∀ i ∈ Icc 577 615, SmallOK i := by
  decide +kernel

private theorem smallCerts : ∀ i ∈ Icc 1 615, SmallOK i :=
  (joinSmall id
    (joinSmall id
      (joinSmall id
        smallThrough64
        smallThrough128)
      (joinSmall id
        smallThrough192
        (joinSmall id
          smallThrough256
          smallThrough320)))
    (joinSmall id
      (joinSmall id
        smallThrough384
        smallThrough448)
      (joinSmall id
        smallThrough512
        (joinSmall id
          smallThrough576
          smallThrough615))))

private theorem eightThrough140 : ∀ i ∈ Icc 77 140, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough204 : ∀ i ∈ Icc 141 204, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough268 : ∀ i ∈ Icc 205 268, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough332 : ∀ i ∈ Icc 269 332, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough396 : ∀ i ∈ Icc 333 396, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough460 : ∀ i ∈ Icc 397 460, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough524 : ∀ i ∈ Icc 461 524, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough588 : ∀ i ∈ Icc 525 588, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough652 : ∀ i ∈ Icc 589 652, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough716 : ∀ i ∈ Icc 653 716, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough780 : ∀ i ∈ Icc 717 780, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough844 : ∀ i ∈ Icc 781 844, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough908 : ∀ i ∈ Icc 845 908, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough972 : ∀ i ∈ Icc 909 972, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1036 : ∀ i ∈ Icc 973 1036, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1100 : ∀ i ∈ Icc 1037 1100, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1164 : ∀ i ∈ Icc 1101 1164, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1228 : ∀ i ∈ Icc 1165 1228, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1292 : ∀ i ∈ Icc 1229 1292, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1356 : ∀ i ∈ Icc 1293 1356, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1420 : ∀ i ∈ Icc 1357 1420, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1484 : ∀ i ∈ Icc 1421 1484, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1548 : ∀ i ∈ Icc 1485 1548, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1612 : ∀ i ∈ Icc 1549 1612, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1676 : ∀ i ∈ Icc 1613 1676, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1740 : ∀ i ∈ Icc 1677 1740, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1804 : ∀ i ∈ Icc 1741 1804, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1868 : ∀ i ∈ Icc 1805 1868, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1932 : ∀ i ∈ Icc 1869 1932, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough1996 : ∀ i ∈ Icc 1933 1996, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2060 : ∀ i ∈ Icc 1997 2060, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2124 : ∀ i ∈ Icc 2061 2124, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2188 : ∀ i ∈ Icc 2125 2188, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2252 : ∀ i ∈ Icc 2189 2252, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2316 : ∀ i ∈ Icc 2253 2316, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2380 : ∀ i ∈ Icc 2317 2380, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2444 : ∀ i ∈ Icc 2381 2444, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2508 : ∀ i ∈ Icc 2445 2508, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2572 : ∀ i ∈ Icc 2509 2572, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2636 : ∀ i ∈ Icc 2573 2636, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2700 : ∀ i ∈ Icc 2637 2700, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2764 : ∀ i ∈ Icc 2701 2764, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2828 : ∀ i ∈ Icc 2765 2828, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2892 : ∀ i ∈ Icc 2829 2892, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough2956 : ∀ i ∈ Icc 2893 2956, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough3020 : ∀ i ∈ Icc 2957 3020, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough3084 : ∀ i ∈ Icc 3021 3084, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough3148 : ∀ i ∈ Icc 3085 3148, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough3212 : ∀ i ∈ Icc 3149 3212, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough3276 : ∀ i ∈ Icc 3213 3276, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough3340 : ∀ i ∈ Icc 3277 3340, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough3404 : ∀ i ∈ Icc 3341 3404, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough3468 : ∀ i ∈ Icc 3405 3468, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough3532 : ∀ i ∈ Icc 3469 3532, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough3596 : ∀ i ∈ Icc 3533 3596, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough3660 : ∀ i ∈ Icc 3597 3660, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough3724 : ∀ i ∈ Icc 3661 3724, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough3788 : ∀ i ∈ Icc 3725 3788, SmallOK (8*i) := by
  decide +kernel

private theorem eightThrough3790 : ∀ i ∈ Icc 3789 3790, SmallOK (8*i) := by
  decide +kernel

private theorem eightCerts : ∀ i ∈ Icc 77 3790, SmallOK (8*i) :=
  (joinSmall (fun i => 8*i)
    (joinSmall (fun i => 8*i)
      (joinSmall (fun i => 8*i)
        (joinSmall (fun i => 8*i)
          (joinSmall (fun i => 8*i)
            eightThrough140
            (joinSmall (fun i => 8*i)
              eightThrough204
              eightThrough268))
          (joinSmall (fun i => 8*i)
            (joinSmall (fun i => 8*i)
              eightThrough332
              eightThrough396)
            (joinSmall (fun i => 8*i)
              eightThrough460
              eightThrough524)))
        (joinSmall (fun i => 8*i)
          (joinSmall (fun i => 8*i)
            eightThrough588
            (joinSmall (fun i => 8*i)
              eightThrough652
              eightThrough716))
          (joinSmall (fun i => 8*i)
            (joinSmall (fun i => 8*i)
              eightThrough780
              eightThrough844)
            (joinSmall (fun i => 8*i)
              eightThrough908
              eightThrough972))))
      (joinSmall (fun i => 8*i)
        (joinSmall (fun i => 8*i)
          (joinSmall (fun i => 8*i)
            eightThrough1036
            (joinSmall (fun i => 8*i)
              eightThrough1100
              eightThrough1164))
          (joinSmall (fun i => 8*i)
            (joinSmall (fun i => 8*i)
              eightThrough1228
              eightThrough1292)
            (joinSmall (fun i => 8*i)
              eightThrough1356
              eightThrough1420)))
        (joinSmall (fun i => 8*i)
          (joinSmall (fun i => 8*i)
            (joinSmall (fun i => 8*i)
              eightThrough1484
              eightThrough1548)
            (joinSmall (fun i => 8*i)
              eightThrough1612
              eightThrough1676))
          (joinSmall (fun i => 8*i)
            (joinSmall (fun i => 8*i)
              eightThrough1740
              eightThrough1804)
            (joinSmall (fun i => 8*i)
              eightThrough1868
              eightThrough1932)))))
    (joinSmall (fun i => 8*i)
      (joinSmall (fun i => 8*i)
        (joinSmall (fun i => 8*i)
          (joinSmall (fun i => 8*i)
            eightThrough1996
            (joinSmall (fun i => 8*i)
              eightThrough2060
              eightThrough2124))
          (joinSmall (fun i => 8*i)
            (joinSmall (fun i => 8*i)
              eightThrough2188
              eightThrough2252)
            (joinSmall (fun i => 8*i)
              eightThrough2316
              eightThrough2380)))
        (joinSmall (fun i => 8*i)
          (joinSmall (fun i => 8*i)
            (joinSmall (fun i => 8*i)
              eightThrough2444
              eightThrough2508)
            (joinSmall (fun i => 8*i)
              eightThrough2572
              eightThrough2636))
          (joinSmall (fun i => 8*i)
            (joinSmall (fun i => 8*i)
              eightThrough2700
              eightThrough2764)
            (joinSmall (fun i => 8*i)
              eightThrough2828
              eightThrough2892))))
      (joinSmall (fun i => 8*i)
        (joinSmall (fun i => 8*i)
          (joinSmall (fun i => 8*i)
            eightThrough2956
            (joinSmall (fun i => 8*i)
              eightThrough3020
              eightThrough3084))
          (joinSmall (fun i => 8*i)
            (joinSmall (fun i => 8*i)
              eightThrough3148
              eightThrough3212)
            (joinSmall (fun i => 8*i)
              eightThrough3276
              eightThrough3340)))
        (joinSmall (fun i => 8*i)
          (joinSmall (fun i => 8*i)
            (joinSmall (fun i => 8*i)
              eightThrough3404
              eightThrough3468)
            (joinSmall (fun i => 8*i)
              eightThrough3532
              eightThrough3596))
          (joinSmall (fun i => 8*i)
            (joinSmall (fun i => 8*i)
              eightThrough3660
              eightThrough3724)
            (joinSmall (fun i => 8*i)
              eightThrough3788
              eightThrough3790))))))
 
private theorem small_certificates {q : ℕ} (hq : 0 < q) (hb : q < 30324) : SmallOK q := by
  by_cases hlow : q ≤ 615
  · exact smallCerts q (mem_Icc.mpr (by omega))
  by_cases h8 : 8 ∣ q
  · obtain ⟨i, rfl⟩ := h8
    exact eightCerts i (mem_Icc.mpr (by omega))
  · exact Or.inl (not_eight_cap hq (by omega) hb h8)

end OMA.P_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2_H1_R1_H2

open OMA.P_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2_H1_R1_H2 in
theorem OMA.solution : OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2_H1_R1.H2 := by
  unfold OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2_H1_R1.H2
  intro P₀ q r b S hq _ hrs hbs hs geom hwidth hfar
  exact far (fun _ hq hb => small_certificates hq hb) q r b S hq hrs hbs hs geom hwidth hfar
