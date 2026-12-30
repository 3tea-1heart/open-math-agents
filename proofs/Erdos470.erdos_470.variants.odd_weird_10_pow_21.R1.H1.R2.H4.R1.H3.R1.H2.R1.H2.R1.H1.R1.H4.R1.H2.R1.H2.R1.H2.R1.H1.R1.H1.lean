import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @para1lel
-- Source: https://arxiv.org/abs/2207.12906 (background on the parent bound)

/-! Split at the next occurring primes, using the hypotheses whenever
possible. Three branches remain, all with 17 and 23 present.

For repeated 23 the divisor mask covers the necessary multiples of
42 outright. With repeated 29 or with 31 present after 29, Bernoulli
bounds first force the remaining prime powers to be single primes.
Lift a cover of multiples of six through these primes and exclude the
small exceptions by checking residues of partial products. -/

open Finset

private lemma decomp (ys : List (ℕ × ℕ)) (l : ℕ)
    (hy : (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p =>
      p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1+2))
      (fun _ => True) l)) :
    ∃ s : Finset ℕ, s.card = ys.length ∧ (∀ p ∈ s, p.Prime ∧ l ≤ p) ∧
      ∃ k : ℕ, 0 < k ∧ (k = 1 ∨ l ≤ k) ∧
        (ys.map (fun (p,e) => p^e)).prod = k * ∏ p ∈ s, p := by
  induction ys generalizing l with
  | nil => exact ⟨∅,rfl,by simp,1,by decide,Or.inl rfl,by simp⟩
  | cons x ys ih =>
    rcases x with ⟨p,e⟩
    obtain ⟨hl,hp,hpr,_,he,ht⟩ := hy
    change 0 < e at he
    change l ≤ p at hl
    change 2 < p at hp
    change Nat.Prime p at hpr
    obtain ⟨s,hc,hs,k,hk,hd,hy'⟩ := ih (p+2) ht
    have hnot : p ∉ s := fun h => by have := (hs p h).2;omega
    refine ⟨insert p s,by rw [card_insert_of_notMem hnot,hc,List.length_cons],?_,
      p^(e-1)*k, Nat.mul_pos (pow_pos hpr.pos _) hk,?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|h
      · exact ⟨hpr,hl⟩
      exact ⟨(hs q h).1,by have := (hs q h).2;omega⟩
    · by_cases e1 : e = 1
      · rw [e1,Nat.sub_self,pow_zero,one_mul]
        exact hd.imp_right fun h => by omega
      right
      exact hl.trans ((show p ≤ p^(e-1) by
        simpa using Nat.pow_le_pow_right hpr.pos (by omega : 1 ≤ e-1)).trans
          (Nat.le_mul_of_pos_right _ hk))
    · simp only [List.map_cons,List.prod_cons,hy',prod_insert hnot]
      rw [show p^e = p^(e-1)*p by rw [← pow_succ,Nat.sub_add_cancel he]]
      ring

private def sums : List ℕ → ℕ
  | [] => 1
  | a :: l => sums l ||| (sums l <<< a)

private lemma realize (l : List ℕ) (hl : l.Nodup) (t : ℕ)
    (ht : (sums l).testBit t = true) :
    ∃ u ⊆ l.toFinset, ∑ x ∈ u, x = t := by
  induction l generalizing t with
  | nil =>
    cases t with
    | zero => exact ⟨∅,empty_subset _,sum_empty⟩
    | succ t => simp [sums,Nat.testBit_succ] at ht
  | cons a l ih =>
    obtain ⟨ha,hl'⟩ := List.nodup_cons.mp hl
    rw [sums,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at ht
    rw [List.toFinset_cons]
    rcases ht with ht | ⟨hle,ht⟩
    · obtain ⟨u,hu,he⟩ := ih hl' t ht
      exact ⟨u,hu.trans (subset_insert _ _),he⟩
    · obtain ⟨u,hu,he⟩ := ih hl' (t-a) ht
      have hnot : a ∉ u := fun h => ha (List.mem_toFinset.mp (hu h))
      exact ⟨insert a u,insert_subset_insert a hu,by rw [sum_insert hnot,he];omega⟩

private lemma tangent (b p : ℕ) (hb : 0 < b) (hp : 0 < p) :
    (b+1)^(b+1) * p^b ≤ b^b * (p+1)^(b+1) := by
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  have hp' : 0 < (p : ℚ) := by exact_mod_cast hp
  let a := ((b:ℚ)/p - 1) / (b+1)
  have ha : -2 ≤ a := by
    unfold a
    rw [le_div_iff₀ (by positivity)]
    linarith [show 0 ≤ (b:ℚ)/p by positivity]
  have h := one_add_mul_le_pow ha (b+1)
  have he : 1 + (↑(b+1:ℕ) : ℚ) * a = (b:ℚ)/p := by unfold a; push_cast; field_simp; ring
  have hf : 1 + a = (b:ℚ)*(p+1)/(p*(b+1)) := by unfold a; field_simp; ring
  rw [he,hf,div_pow,div_le_div_iff₀ hp' (by positivity),mul_comm _ (p:ℚ)] at h
  have hh : b * (p*(b+1))^(b+1) ≤ p * (b*(p+1))^(b+1) := by exact_mod_cast h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hb hp)
  calc
    _ = b * (p*(b+1))^(b+1) := by rw [mul_pow, pow_succ p]; ring
    _ ≤ _ := hh
    _ = _ := by rw [mul_pow, pow_succ b b]; ring

private lemma tail_sum (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ d ∈ (∏ p ∈ s, p).divisors, d) = ∏ p ∈ s, (p+1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hnot ih =>
    have hp := hs p (mem_insert_self p s)
    have ht : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hc : p.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp (ht r hr)).mpr fun he => hnot (he ▸ hr)
    rw [prod_insert hnot,prod_insert hnot,hc.sum_divisors_mul,ih ht,
      Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hp,add_comm 1 p]

namespace Case23

private lemma coprime {p : ℕ} (hp : p.Prime) (hl : 25 ≤ p) : ¬p ∣ 2077383 := by
  intro hd
  rw [show (2077383:ℕ) = 3*7*11*17*23^2 by decide] at hd
  rcases hp.dvd_mul.mp hd with hd|h
  · rcases hp.dvd_mul.mp hd with hd|h
    · rcases hp.dvd_mul.mp hd with hd|h
      · rcases hp.dvd_mul.mp hd with hd|h
        · have := Nat.le_of_dvd (by decide : 0 < 3) hd
          omega
        · have := Nat.le_of_dvd (by decide : 0 < 7) h
          omega
      · have := Nat.le_of_dvd (by decide : 0 < 11) h
        omega
    · have := Nat.le_of_dvd (by decide : 0 < 17) h
      omega
  · have := Nat.le_of_dvd (by decide : 0 < 23) (hp.dvd_of_dvd_pow h)
    omega

private def covers (d c : ℕ) :=
  ∀ k : ℕ, 1 ≤ k → k ≤ c → ∃ s ⊆ d.properDivisors, ∑ x ∈ s, x = 42*k

private lemma core : covers 2077383 900 := by
  intro k hk hk'
  let L : List ℕ := [1,3,7,11,17,21,23,33,51,69,77,119,161,187,231,253,357,391,483,529,561,759,1173,1309,1587,1771,2737,3703,3927,4301,5313,5819,8211]
  have h : ((sums L ||| (2^42-1)) &&& (2^37801-1)) = 2^37801-1 := by
    unfold L
    decide +kernel
  have hbit := congrArg (fun n : ℕ => n.testBit (42*k)) h
  have hu : 42*k < 37801 := by omega
  have hl : ¬42*k < 42 := by omega
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
    decide_eq_true hu,decide_eq_false hl,Bool.or_false,Bool.and_true] at hbit
  obtain ⟨s,hs,he⟩ := realize L (by unfold L;decide) _ hbit
  have hdiv : ∀ x ∈ L.toFinset, x ∣ 2077383 ∧ x < 2077383 := by unfold L; decide +kernel
  exact ⟨s,fun x hx => Nat.mem_properDivisors.mpr (hdiv x (hs hx)),he⟩

private lemma grow (d c p : ℕ) (hp : 0 < p) (hne : ¬p ∣ d)
    (hcap : 1*p+1 ≤ c) (hc : covers d c) :
    covers (d*p) (c*p) := by
  intro k hk hk'
  have hsub : d.properDivisors ⊆ (d*p).properDivisors := by
    intro x hx
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd _,
      hl.trans_le (Nat.le_mul_of_pos_right _ hp)⟩
  by_cases low : k ≤ c
  · obtain ⟨s,hs,he⟩ := hc k hk low
    exact ⟨s,hs.trans hsub,he⟩
  let q := (k-1)/p
  let r := (k-1)%p
  have hr : r < p := Nat.mod_lt _ hp
  have he : r+p*q = k-1 := Nat.mod_add_div _ _
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hq' : q ≤ c := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_comm p c]
    omega
  obtain ⟨u,hu,hu'⟩ := hc (r+1) (by omega) (by omega)
  obtain ⟨v,hv,hv'⟩ := hc q hq hq'
  have hdis : Disjoint u (v.image (p*·)) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact hne ((Nat.dvd_mul_right p y).trans (Nat.mem_properDivisors.mp (hu hx)).1)
  refine ⟨u ∪ v.image (p*·),union_subset (hu.trans hsub) ?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (hv hy)
    rw [mul_comm p]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right hd p,Nat.mul_lt_mul_of_pos_right hl hp⟩
  · rw [sum_union hdis,sum_image (fun a _ b _ hh => Nat.mul_left_cancel hp hh),
      hu',← Finset.mul_sum,hv',mul_left_comm p 42]
    omega

private lemma grow_rest (A C : ℕ) (hC : 22500 ≤ C) (hbase : covers A C) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 25 ≤ p ∧ p ≤ 3619 ∧ ¬p ∣ A) :
    covers (A*(∏ p ∈ s, p)) (C*(∏ p ∈ s, p)) := by
  induction s using Finset.induction_on with
  | empty => simpa using hbase
  | @insert p s hnot ih =>
    obtain ⟨hp,_,hhi,hne⟩ := hs p (mem_insert_self _ _)
    have ht := fun q hq => hs q (mem_insert_of_mem hq)
    have hcp : p.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp (ht r hr).1).mpr fun he => hnot (he ▸ hr)
    have hnd : ¬p ∣ A*(∏ r ∈ s, r) :=
      hp.coprime_iff_not_dvd.mp ((hp.coprime_iff_not_dvd.mpr hne).mul_right hcp)
    have hpos : 0 < ∏ p ∈ s, p := prod_pos fun p h => (ht p h).1.pos
    rw [prod_insert hnot,mul_comm p,← mul_assoc,← mul_assoc]
    exact grow _ _ _ hp.pos hnd (by
      have := Nat.mul_le_mul_right (∏ p ∈ s, p) hC
      omega) (ih ht)

private lemma grow_all (s : Finset ℕ) (hc : s.card = 7)
    (hn : 2077383*(∏ p ∈ s, p) < 10^21)
    (hs : ∀ p ∈ s, p.Prime ∧ 25 ≤ p ∧ p ≤ 3619 ∧ ¬p ∣ 2077383) :
    covers (2077383*(∏ p ∈ s, p)) (900*(∏ p ∈ s, p)) := by
  let p := s.min' (card_pos.mp (by omega))
  have hps : p ∈ s := s.min'_mem _
  obtain ⟨hp,hlo,_,hnd⟩ := hs p hps
  have hcap : 1*p+1 ≤ 900 := by
    by_contra! h
    have hprod : (∏ _x ∈ s, 900) ≤ ∏ x ∈ s, x :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun x hx =>
        le_trans (by omega : 900 ≤ p) (s.min'_le x hx))
    rw [prod_const,hc] at hprod
    omega
  have hbase := grow _ _ p hp.pos hnd hcap core
  rw [← mul_prod_erase _ (fun q => q) hps,← mul_assoc,← mul_assoc]
  apply grow_rest _ _ (by omega) hbase
  intro q hq
  obtain ⟨hne,hq'⟩ := mem_erase.mp hq
  obtain ⟨hqpr,hqlo,hqhi,hqd⟩ := hs q hq'
  exact ⟨hqpr,hqlo,hqhi,hqpr.coprime_iff_not_dvd.mp
    ((hqpr.coprime_iff_not_dvd.mpr hqd).mul_right ((Nat.coprime_primes hqpr hp).mpr hne))⟩

private lemma prune (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (b A B q : ℕ)
    (hb : 0 < b) (hq : 0 < q)
    (hsize : q * (∏ p ∈ s, p) ≤ 481374883687793)
    (hdef : A * (∏ p ∈ s, (p+1)) < B * (∏ p ∈ s, p)) :
    q * (b+1)^((b+1)*s.card) * A^(b+1) < 481374883687793 * b^(b*s.card) * B^(b+1) := by
  let P := ∏ p ∈ s, p
  let D := ∏ p ∈ s, (p+1)
  have ht : (∏ p ∈ s, (b+1)^(b+1) * p^b) ≤ ∏ p ∈ s, b^b * (p+1)^(b+1) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => tangent b p hb (hs p hp).pos)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, prod_pow, prod_pow,
    ← pow_mul, ← pow_mul] at ht
  apply Nat.lt_of_mul_lt_mul_left (a:=P^b)
  calc
    _ = q * A^(b+1) * ((b+1)^((b+1)*s.card) * P^b) := by ring
    _ ≤ q * A^(b+1) * (b^(b*s.card)*D^(b+1)) := Nat.mul_le_mul_left _ ht
    _ = q * b^(b*s.card) * (A * D)^(b+1) := by rw [mul_pow]; ring
    _ < q * b^(b*s.card) * (B * P)^(b+1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hdef (by omega)) (by positivity)
    _ = P^b * ((q * P) * b^(b*s.card) * B^(b+1)) := by rw [mul_pow, pow_succ P]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsize))

private lemma sum_full : (∑ i ∈ (2077383:ℕ).divisors, i) = 3822336 := by
  rw [show (2077383:ℕ) = 3*7*11*17*529 by decide,
    (by decide : Nat.Coprime (3*7*11*17) 529).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7*11) 17).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7) 11).sum_divisors_mul,
    (by decide : Nat.Coprime 3 7).sum_divisors_mul]
  decide +kernel

private lemma sum_short : (∑ i ∈ (90321:ℕ).divisors, i) = 165888 := by
  rw [show (90321:ℕ) = 3*7*11*17*23 by decide,
    (by decide : Nat.Coprime (3*7*11*17) 23).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7*11) 17).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7) 11).sum_divisors_mul,
    (by decide : Nat.Coprime 3 7).sum_divisors_mul]
  decide +kernel

private lemma deficit (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 25 ≤ p)
    (hdef : (2077383 * ∏ p ∈ s, p).Deficient) :
    3822336 * (∏ p ∈ s, (p+1)) < 4154766 * (∏ p ∈ s, p) := by
  have hcop : Nat.Coprime 2077383 (∏ p ∈ s, p) :=
    Nat.Coprime.prod_right fun p hp =>
      ((hs p hp).1.coprime_iff_not_dvd.mpr (coprime (hs p hp).1 (hs p hp).2)).symm
  rw [← sum_full,← tail_sum s (fun p hp => (hs p hp).1),← hcop.sum_divisors_mul,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hdef
  omega

private lemma no_spare (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 25 ≤ p) (hc : s.card = 7)
    (r : ℕ) (hr : 23 ≤ r)
    (hn : 2077383*(r * ∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (2077383*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  let P := ∏ p ∈ s, p
  have hP : 0 < P := prod_pos fun p hp => (hs p hp).1.pos
  have hlt : P < r*P := by
    have := Nat.mul_le_mul_right P hr
    omega
  have hdef := hd (2077383*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left _ _),Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune s (fun p hp => (hs p hp).1) 83 3822336 4154766 r (by decide)
    (by omega) (by omega) (deficit s hs hdef)
  rw [hc] at h
  have c : 481374883687793 * 83^(83*7) * 4154766^(83+1) ≤
      (23:ℕ) * (83+1)^((83+1)*7) * 3822336^(83+1) := by decide +kernel
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)))

private lemma bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 25 ≤ p) (hc : s.card = 7)
    (hn : 2077383*(∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (2077383*(∏ p ∈ s, p)).properDivisors, d.Deficient)
    (p : ℕ) (hp : p ∈ s) : p ≤ 3619 := by
  let t := s.erase p
  let P := ∏ x ∈ t, x
  have ht : ∀ x ∈ t, x.Prime ∧ 25 ≤ x := fun x hx => hs x (mem_of_mem_erase hx)
  have hP : 0 < P := prod_pos fun x hx => (ht x hx).1.pos
  have heq : p*P = ∏ x ∈ s, x := mul_prod_erase _ (fun x => x) hp
  have hlt : P < ∏ x ∈ s, x := by
    rw [← heq]
    have := Nat.mul_le_mul_right P (hs p hp).2
    omega
  have hdef := hd (2077383*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (by rw [← heq];exact Nat.dvd_mul_left _ _),
      Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune t (fun x hx => (ht x hx).1) 71 3822336 4154766 p (by decide)
    (hs p hp).1.pos (show p*P ≤ _ by omega) (deficit t ht hdef)
  rw [show t.card = 6 by unfold t;rw [card_erase_of_mem hp,hc]] at h
  have c : 481374883687793 * 71^(71*6) * 4154766^(71+1) ≤
      (3620:ℕ) * (71+1)^((71+1)*6) * 3822336^(71+1) := by decide +kernel
  by_contra! hlt'
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlt')))

private lemma finish (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 25 ≤ p)
    (hc : s.card = 7) (r : ℕ) (hr : 0 < r) (hge : r = 1 ∨ 23 ≤ r)
    (hn : 2077383*(r * ∏ p ∈ s, p) < 10^21)
    (hw : (2077383*(r * ∏ p ∈ s, p)).Weird)
    (hd : ∀ d ∈ (2077383*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  rcases hge with rfl|h19
  case inr => exact no_spare s hs hc r h19 hn hd
  rw [one_mul] at hn hw hd
  obtain ⟨ha,hnot⟩ := hw
  let P := ∏ p ∈ s, p
  let D := ∏ p ∈ s, (p+1)
  have hb := bound s hs hc hn hd
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => (hs p hp).1
  have hcop : Nat.Coprime 2077383 P :=
    Nat.Coprime.prod_right fun p hp =>
      ((hpr p hp).coprime_iff_not_dvd.mpr (coprime (hpr p hp) (hs p hp).2)).symm
  have hP : 25 ≤ P := by
    have h : (∏ _p ∈ s, 25) ≤ P :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).2)
    rw [prod_const,hc] at h
    omega
  have heq : (∑ i ∈ (2077383*P).properDivisors, i) + 2077383*P = 3822336*D := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self,hcop.sum_divisors_mul,sum_full]
    exact congrArg (3822336*·) (tail_sum s hpr)
  unfold Nat.Abundant at ha
  change 2077383*P < (∑ i ∈ (2077383*P).properDivisors, i) at ha
  let E := 3822336*D - 4154766*P
  have hlow : 4154766*P < 3822336*D := by omega
  have hsmall : 1 ≤ E/42 := by unfold E;omega
  have hshort : 165888*D < 180642*P := by
    have hcp : Nat.Coprime 90321 P := hcop.of_dvd_left (by decide)
    have hdef := hd (90321*P) (Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right (by decide) P,by change 90321*P < 2077383*P; omega⟩)
    unfold Nat.Deficient at hdef
    unfold D
    rw [← tail_sum s hpr,← sum_short,← hcp.sum_divisors_mul,
      Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hbig : E/42 ≤ 900*P := by unfold E;omega
  obtain ⟨u,hu,hue⟩ := grow_all s hc hn (fun p hp =>
    ⟨hpr p hp,(hs p hp).2,hb p hp,coprime (hpr p hp) (hs p hp).2⟩) (E/42) hsmall hbig
  change u ⊆ (2077383*P).properDivisors at hu
  apply hnot
  refine ⟨show 0 < 2077383*P by omega,(2077383*P).properDivisors \ u,sdiff_subset,?_⟩
  have hsum := sum_sdiff (f:=fun x => x) hu
  unfold E at hue
  omega

private lemma box : 
  let fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
  let closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closed ([(3,1,true),(7,1,true),(11,1,true),(17,1,true),(23,2,false)],25,7) := by
  intro fitsBox closed xs ys hbox _ n hn hw hd
  obtain ⟨hx,hy,hc⟩ := hbox
  cases hx with
  | cons h1 tail =>
    cases tail with
    | cons h2 tail =>
      cases tail with
      | cons h3 tail =>
        cases tail with
        | cons h4 tail =>
          cases tail with
          | cons h5 tail =>
            cases tail
            rename_i a b c d e hpair
            obtain ⟨s,hs,hp,k,hk,hsk,hy'⟩ := decomp ys 25 hy
            let r := 23^(e.2-2)*k
            have hr : 0 < r := Nat.mul_pos (pow_pos (by decide) _) hk
            have hge : r = 1 ∨ 23 ≤ r := by
              by_cases h : e.2 = 2
              · unfold r
                rw [h,Nat.sub_self,pow_zero,one_mul]
                exact hsk.imp_right fun h => by omega
              have he : 2 ≤ e.2 := h5.2.2.1
              right
              exact le_trans (show 23 ≤ 23^(e.2-2) by
                simpa using Nat.pow_le_pow_right (by decide : 0 < 23) (by omega : 1 ≤ e.2-2))
                  (Nat.le_mul_of_pos_right _ hk)
            have eq : n = 2077383 * (r * ∏ p ∈ s, p) := by
              unfold n r
              simp only [List.cons_append,List.nil_append,List.map_cons,List.prod_cons,hy']
              rw [← h1.2.1,← h1.2.2.2 rfl,
                ← h2.2.1,← h2.2.2.2 rfl,
                ← h3.2.1,← h3.2.2.2 rfl,
                ← h4.2.1,← h4.2.2.2 rfl,
                ← h5.2.1]
              rw [show 23^e.2 = 23^(e.2-2)*23^2 by rw [← pow_add,Nat.sub_add_cancel h5.2.2.1]]
              ring
            rw [eq] at hn hw hd
            exact finish s hp (hs.trans hc) r hr hge hn hw hd

end Case23

namespace Case29

private lemma coprime {p : ℕ} (hp : p.Prime) (hl : 31 ≤ p) : ¬p ∣ 75959961 := by
  intro hd
  rw [show (75959961:ℕ) = 3*7*11*17*23*29^2 by decide] at hd
  rcases hp.dvd_mul.mp hd with hd|h
  · rcases hp.dvd_mul.mp hd with hd|h
    · rcases hp.dvd_mul.mp hd with hd|h
      · rcases hp.dvd_mul.mp hd with hd|h
        · rcases hp.dvd_mul.mp hd with hd|h
          · have := Nat.le_of_dvd (by decide : 0 < 3) hd
            omega
          · have := Nat.le_of_dvd (by decide : 0 < 7) h
            omega
        · have := Nat.le_of_dvd (by decide : 0 < 11) h
          omega
      · have := Nat.le_of_dvd (by decide : 0 < 17) h
        omega
    · have := Nat.le_of_dvd (by decide : 0 < 23) h
      omega
  · have := Nat.le_of_dvd (by decide : 0 < 29) (hp.dvd_of_dvd_pow h)
    omega

private def covers (d c : ℕ) :=
  ∀ k : ℕ, 3 ≤ k → k ≤ c → ∃ s ⊆ d.properDivisors, ∑ x ∈ s, x = 6*k

private lemma core : covers 75959961 29200 := by
  intro k hk hk'
  let L : List ℕ := [1,3,7,11,17,21,23,29,33,51,69,77,87,119,161,187,203,231,253,319,357,391,483,493,561,609,667,759,841,957,1173,1309,1479,1771,2001,2233,2523,2737,3451,3927,4301,4669,5313,5423,5887,6699,7337,8211,9251,10353,11339,12903,14007,14297,16269,17661]
  have h : ((sums L ||| (2^18-1)) &&& (2^175201-1)) = 2^175201-1 := by
    unfold L
    decide +kernel
  have hbit := congrArg (fun n : ℕ => n.testBit (6*k)) h
  have hu : 6*k < 175201 := by omega
  have hl : ¬6*k < 18 := by omega
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
    decide_eq_true hu,decide_eq_false hl,Bool.or_false,Bool.and_true] at hbit
  obtain ⟨s,hs,he⟩ := realize L (by unfold L;decide) _ hbit
  have hdiv : ∀ x ∈ L.toFinset, x ∣ 75959961 ∧ x < 75959961 := by unfold L; decide +kernel
  exact ⟨s,fun x hx => Nat.mem_properDivisors.mpr (hdiv x (hs hx)),he⟩

private lemma grow (d c p : ℕ) (hp : 0 < p) (hne : ¬p ∣ d)
    (hcap : 3*p+3 ≤ c) (hc : covers d c) :
    covers (d*p) (c*p) := by
  intro k hk hk'
  have hsub : d.properDivisors ⊆ (d*p).properDivisors := by
    intro x hx
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd _,
      hl.trans_le (Nat.le_mul_of_pos_right _ hp)⟩
  by_cases low : k ≤ c
  · obtain ⟨s,hs,he⟩ := hc k hk low
    exact ⟨s,hs.trans hsub,he⟩
  let q := (k-3)/p
  let r := (k-3)%p
  have hr : r < p := Nat.mod_lt _ hp
  have he : r+p*q = k-3 := Nat.mod_add_div _ _
  have hq : 3 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hq' : q ≤ c := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_comm p c]
    omega
  obtain ⟨u,hu,hu'⟩ := hc (r+3) (by omega) (by omega)
  obtain ⟨v,hv,hv'⟩ := hc q hq hq'
  have hdis : Disjoint u (v.image (p*·)) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact hne ((Nat.dvd_mul_right p y).trans (Nat.mem_properDivisors.mp (hu hx)).1)
  refine ⟨u ∪ v.image (p*·),union_subset (hu.trans hsub) ?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (hv hy)
    rw [mul_comm p]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right hd p,Nat.mul_lt_mul_of_pos_right hl hp⟩
  · rw [sum_union hdis,sum_image (fun a _ b _ hh => Nat.mul_left_cancel hp hh),
      hu',← Finset.mul_sum,hv',mul_left_comm p 6]
    omega

private lemma grow_rest (A C : ℕ) (hC : 905200 ≤ C) (hbase : covers A C) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 31 ≤ p ∧ p ≤ 1371 ∧ ¬p ∣ A) :
    covers (A*(∏ p ∈ s, p)) (C*(∏ p ∈ s, p)) := by
  induction s using Finset.induction_on with
  | empty => simpa using hbase
  | @insert p s hnot ih =>
    obtain ⟨hp,_,hhi,hne⟩ := hs p (mem_insert_self _ _)
    have ht := fun q hq => hs q (mem_insert_of_mem hq)
    have hcp : p.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp (ht r hr).1).mpr fun he => hnot (he ▸ hr)
    have hnd : ¬p ∣ A*(∏ r ∈ s, r) :=
      hp.coprime_iff_not_dvd.mp ((hp.coprime_iff_not_dvd.mpr hne).mul_right hcp)
    have hpos : 0 < ∏ p ∈ s, p := prod_pos fun p h => (ht p h).1.pos
    rw [prod_insert hnot,mul_comm p,← mul_assoc,← mul_assoc]
    exact grow _ _ _ hp.pos hnd (by
      have := Nat.mul_le_mul_right (∏ p ∈ s, p) hC
      omega) (ih ht)

private lemma grow_all (s : Finset ℕ) (hc : s.card = 6)
    (_hn : 75959961*(∏ p ∈ s, p) < 10^21)
    (hs : ∀ p ∈ s, p.Prime ∧ 31 ≤ p ∧ p ≤ 1371 ∧ ¬p ∣ 75959961) :
    covers (75959961*(∏ p ∈ s, p)) (29200*(∏ p ∈ s, p)) := by
  let p := s.min' (card_pos.mp (by omega))
  have hps : p ∈ s := s.min'_mem _
  obtain ⟨hp,hlo,_,hnd⟩ := hs p hps
  have hcap : 3*p+3 ≤ 29200 := by
    by_contra! h
    have hprod : (∏ _x ∈ s, 9733) ≤ ∏ x ∈ s, x :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun x hx =>
        le_trans (by omega : 9733 ≤ p) (s.min'_le x hx))
    rw [prod_const,hc] at hprod
    omega
  have hbase := grow _ _ p hp.pos hnd hcap core
  rw [← mul_prod_erase _ (fun q => q) hps,← mul_assoc,← mul_assoc]
  apply grow_rest _ _ (by omega) hbase
  intro q hq
  obtain ⟨hne,hq'⟩ := mem_erase.mp hq
  obtain ⟨hqpr,hqlo,hqhi,hqd⟩ := hs q hq'
  exact ⟨hqpr,hqlo,hqhi,hqpr.coprime_iff_not_dvd.mp
    ((hqpr.coprime_iff_not_dvd.mpr hqd).mul_right ((Nat.coprime_primes hqpr hp).mpr hne))⟩

private def blocked (A B q : ℕ) : Bool :=
  if A.gcd B ≠ 1 then true else
    let z := ((-B.gcdA A) % (A:ℤ)).toNat
    decide (A ∣ B*z+1 ∧ 13164830350557 < q*(z%A))

private lemma admissible (A B q D P : ℕ) (hk : q*P ≤ 13164830350557)
    (he : A*D = B*P+1) : blocked A B q = false := by
  have hd : A ∣ B*P+1 := ⟨D,he.symm⟩
  have hcp : A.gcd B = 1 :=
    Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right A B) _)).mp
      ((Nat.gcd_dvd_left A B).trans hd))
  rw [blocked,if_neg (not_not.mpr hcp),decide_eq_false_iff_not]
  let z := ((-B.gcdA A) % (A:ℤ)).toNat
  rintro ⟨hz,ht⟩
  have hz' : B*z + 1 ≡ B*P + 1 [MOD A] :=
    (Nat.modEq_zero_iff_dvd.mpr hz).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
  have hm : z%A = P%A := Nat.ModEq.cancel_left_of_coprime hcp (Nat.ModEq.add_right_cancel' _ hz')
  change 13164830350557 < q*(z%A) at ht
  rw [hm] at ht
  exact ht.not_ge ((Nat.mul_le_mul_left _ (Nat.mod_le P A)).trans hk)

private lemma even_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) :
    2^s.card ∣ ∏ p ∈ s, (p+1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hnot ih =>
    obtain ⟨hp,hl⟩ := hs p (mem_insert_self _ _)
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    rw [card_insert_of_notMem hnot,pow_succ',prod_insert hnot]
    exact Nat.mul_dvd_mul (by omega) (ih fun q hq => hs q (mem_insert_of_mem hq))

private def closes : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, q, h =>
    decide (24081408*h ≠ 25319987*q + 1)
  | m+1, l, q, h =>
    if blocked (24081408*h*2^(m+1)) (25319987*q) q ∨ 13164830350557 < q ∨ 25319988*q ≤ 24081408*h then true
    else if 0 < m ∧ 13164830350557 * 123^(123*(m+1)) * (25319988*q)^124 ≤
        q * 124^(124*(m+1)) * (24081408*h)^124 then true
    else
      let lo := max l (24081408*h / (25319988*q - 24081408*h) + 1)
      let hi := if 24081408*h < 25319987*q then min 1371 (25319987*q*(m+1)/(25319987*q - 24081408*h)) else 1371
      let first := lo + (lo+1)%2
      let last := if m = 1 then min hi (Nat.sqrt (13164830350557/q)) else hi
      (List.range' first ((last+2-first)/2) 2).all fun p =>
        if q*p^(m+1) ≤ 13164830350557 ∧
            ((p ≤ 97 ∧ p.Prime) ∨ p.Coprime (Nat.factorial 97))
        then closes m (p+1) (q*p) (h*(p+1))
        else true

private lemma prune (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (b A B q : ℕ)
    (hb : 0 < b) (hq : 0 < q)
    (hsize : q * (∏ p ∈ s, p) ≤ 13164830350557)
    (hdef : A * (∏ p ∈ s, (p+1)) < B * (∏ p ∈ s, p)) :
    q * (b+1)^((b+1)*s.card) * A^(b+1) < 13164830350557 * b^(b*s.card) * B^(b+1) := by
  let P := ∏ p ∈ s, p
  let D := ∏ p ∈ s, (p+1)
  have ht : (∏ p ∈ s, (b+1)^(b+1) * p^b) ≤ ∏ p ∈ s, b^b * (p+1)^(b+1) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => tangent b p hb (hs p hp).pos)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, prod_pow, prod_pow,
    ← pow_mul, ← pow_mul] at ht
  apply Nat.lt_of_mul_lt_mul_left (a:=P^b)
  calc
    _ = q * A^(b+1) * ((b+1)^((b+1)*s.card) * P^b) := by ring
    _ ≤ q * A^(b+1) * (b^(b*s.card)*D^(b+1)) := Nat.mul_le_mul_left _ ht
    _ = q * b^(b*s.card) * (A * D)^(b+1) := by rw [mul_pow]; ring
    _ < q * b^(b*s.card) * (B * P)^(b+1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hdef (by omega)) (by positivity)
    _ = P^b * ((q * P) * b^(b*s.card) * B^(b+1)) := by rw [mul_pow, pow_succ P]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsize))

private lemma tail_control (s : Finset ℕ) (p : ℕ) (hl : ∀ x ∈ s, p ≤ x) :
    p * (∏ x ∈ s, (x+1)) ≤ p * (∏ x ∈ s, x) + s.card * (∏ x ∈ s, (x+1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h := ih (fun r hr => hl r (mem_insert_of_mem hr))
    rw [prod_insert hx,prod_insert hx,card_insert_of_notMem hx]
    let D := ∏ y ∈ s, (y+1)
    let P := ∏ y ∈ s, y
    calc
      _ = x * (p * D) + p * D := by ring
      _ ≤ x * (p * P + s.card * D) + x * D :=
        Nat.add_le_add (Nat.mul_le_mul_left x h)
          (Nat.mul_le_mul_right _ (hl x (mem_insert_self _ _)))
      _ ≤ _ := by unfold D P; nlinarith [Nat.zero_le (∏ y ∈ s, (y+1)), Nat.zero_le (s.card * (∏ y ∈ s, (y+1)))]

private lemma upper (s : Finset ℕ) (p q h : ℕ) (hp : 0 < p)
    (hl : ∀ x ∈ s, p ≤ x)
    (ha : 25319987*q*(∏ x ∈ s, x) < 24081408*h*(∏ x ∈ s, (x+1))) (hcap : p ≤ 1371) :
    p ≤ if 24081408*h < 25319987*q then min 1371 (25319987*q*s.card/(25319987*q-24081408*h)) else 1371 := by
  split
  · rename_i ht
    apply le_min hcap
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 25319987*q-24081408*h)).mpr
    let D := ∏ y ∈ s, (y+1)
    let P := ∏ y ∈ s, y
    have hb : 25319987*q*(p*D) ≤ 25319987*q*(p*P+s.card*D) := Nat.mul_le_mul_left _ (tail_control s p hl)
    have he : p * (25319987*q-24081408*h) + p * (24081408*h) = p * (25319987*q) := by
      rw [← Nat.mul_add,Nat.sub_add_cancel ht.le]
    have hltd : p*(25319987*q*P) < p*(24081408*h*D) := Nat.mul_lt_mul_of_pos_left ha hp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < D from prod_pos fun _ _ => Nat.succ_pos _)
    have hz := congrArg (· * D) he
    nlinarith only [hb,hltd,hz]
  · exact hcap

private lemma search (m : ℕ) (q h l : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ l ≤ p ∧ p ≤ 1371)
    (hc : s.card = m) (hl5 : 5 ≤ l) (hq : 0 < q)
    (hk : q * (∏ p ∈ s, p) ≤ 13164830350557)
    (ha : 25319987*q*(∏ x ∈ s, x) < 24081408*h*(∏ x ∈ s, (x+1)))
    (hd : 24081408*h*(∏ x ∈ s, (x+1)) < 25319988*q*(∏ x ∈ s, x))
    (he : 24081408*h*(∏ x ∈ s, (x+1)) = 25319987*q*(∏ x ∈ s, x) + 1)
    (ht : closes m l q h = true) :
    False := by
  induction m generalizing q h l s with
  | zero =>
    have heq := card_eq_zero.mp hc
    rw [closes,decide_eq_true_eq] at ht
    subst s
    simp only [prod_empty,mul_one] at hk ha hd he
    exact ht he
  | succ m ih =>
    let p := s.min' (card_pos.mp (by omega))
    have hps : p ∈ s := s.min'_mem _
    have hl : ∀ r ∈ s, p ≤ r := fun r hr => s.min'_le r hr
    obtain ⟨hp,hpl,hpu⟩ := hs p hps
    have hpr : ∀ x ∈ s, x.Prime := fun x hx => (hs x hx).1
    have hqp := prune s hpr 123 (24081408*h) (25319988*q) q (by decide) hq hk hd
    rw [hc] at hqp
    let t := s.erase p
    let P := ∏ x ∈ t, x
    let D := ∏ x ∈ t, (x+1)
    have ep : (∏ x ∈ s, x) = p*P := (mul_prod_erase s (fun x => x) hps).symm
    have ed : (∏ x ∈ s, (x+1)) = (p+1)*D := (mul_prod_erase s (fun x => x+1) hps).symm
    have hP : 0 < P := prod_pos fun x hx => (hpr x (mem_erase.mp hx).2).pos
    have hPD : P ≤ D := prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.le_succ _
    have hsmall : 24081408*h*(p+1) < 25319988*q*p := by
      apply Nat.lt_of_mul_lt_mul_right (a:=P)
      rw [ed,ep,← mul_assoc,← mul_assoc] at hd
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hPD) hd
    have hsep : 24081408*h < 25319988*q := by
      apply Nat.lt_of_mul_lt_mul_right (a:=p)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ p)) hsmall
    have hlo : max l (24081408*h / (25319988*q - 24081408*h) + 1) ≤ p := by
      apply max_le hpl
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 25319988*q - 24081408*h)).mpr
      rw [Nat.mul_sub, Nat.lt_sub_iff_add_lt]
      nlinarith only [hsmall]
    have hhi := upper s p q h hp.pos hl ha hpu
    rw [hc] at hhi
    have hkq : q * p^(m+1) ≤ 13164830350557 := by
      have hpw : (∏ _x ∈ s, p) ≤ ∏ x ∈ s, x :=
        prod_le_prod (fun _ _ => Nat.zero_le _) hl
      rw [prod_const,hc] at hpw
      exact (Nat.mul_le_mul_left q hpw).trans hk
    have hq' : q ≤ 13164830350557 :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)) hkq
    obtain ⟨D',hD'⟩ := even_prod s (fun x hx => ⟨hpr x hx,hl5.trans (hs x hx).2.1⟩)
    rw [hc] at hD'
    have he' := he
    rw [hD',← mul_assoc] at he'
    rw [closes,admissible _ _ _ _ _ hk he',if_neg (not_or.mpr ⟨by decide,not_or.mpr ⟨not_lt.mpr hq',not_le.mpr hsep⟩⟩),
      if_neg (fun h => hqp.not_ge h.2)] at ht
    have hit := List.all_eq_true.mp ht p
    have htest : (p ≤ 97 ∧ p.Prime) ∨ p.Coprime (Nat.factorial 97) := by
      by_cases hu : p ≤ 97
      · exact Or.inl ⟨hu,hp⟩
      exact Or.inr (hp.coprime_iff_not_dvd.mpr (fun hf => hu (hp.dvd_factorial.mp hf)))
    let lo := max l (24081408*h / (25319988*q - 24081408*h) + 1)
    have hod := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hh : m = 1 → p ≤ Nat.sqrt (13164830350557 / q) := by
      intro hm
      apply Nat.le_sqrt.mpr
      apply (Nat.le_div_iff_mul_le hq).mpr
      rw [mul_comm q] at hkq
      rw [← sq]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))) hkq
    specialize hit (List.mem_range'.mpr ⟨(p - (lo + (lo+1)%2))/2, by
      unfold lo
      split <;> omega, by unfold lo; omega⟩)
    rw [if_pos (And.intro hkq htest)] at hit
    rw [ep] at hk
    rw [ep,ed] at hd ha he
    apply ih (q*p) (h*(p+1)) (p+1) t _ _ (by omega) (Nat.mul_pos hq hp.pos) _ _ _ _ hit
    · intro x hx
      obtain ⟨hne,hsx⟩ := mem_erase.mp hx
      exact ⟨hpr x hsx, lt_of_le_of_ne (hl x hsx) (Ne.symm hne), (hs x hsx).2.2⟩
    · unfold t; rw [card_erase_of_mem hps]; omega
    · simpa only [mul_assoc] using hk
    · simpa only [mul_assoc] using ha
    · simpa only [mul_assoc] using hd
    · simpa only [mul_assoc] using he

private lemma sum_full : (∑ i ∈ (75959961:ℕ).divisors, i) = 144488448 := by
  rw [show (75959961:ℕ) = 3*7*11*17*23*841 by decide,
    (by decide : Nat.Coprime (3*7*11*17*23) 841).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7*11*17) 23).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7*11) 17).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7) 11).sum_divisors_mul,
    (by decide : Nat.Coprime 3 7).sum_divisors_mul]
  decide +kernel

private lemma sum_short : (∑ i ∈ (2619309:ℕ).divisors, i) = 4976640 := by
  rw [show (2619309:ℕ) = 3*7*11*17*23*29 by decide,
    (by decide : Nat.Coprime (3*7*11*17*23) 29).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7*11*17) 23).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7*11) 17).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7) 11).sum_divisors_mul,
    (by decide : Nat.Coprime 3 7).sum_divisors_mul]
  decide +kernel

private lemma deficit (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 31 ≤ p)
    (hdef : (75959961 * ∏ p ∈ s, p).Deficient) :
    144488448 * (∏ p ∈ s, (p+1)) < 151919922 * (∏ p ∈ s, p) := by
  have hcop : Nat.Coprime 75959961 (∏ p ∈ s, p) :=
    Nat.Coprime.prod_right fun p hp =>
      ((hs p hp).1.coprime_iff_not_dvd.mpr (coprime (hs p hp).1 (hs p hp).2)).symm
  rw [← sum_full,← tail_sum s (fun p hp => (hs p hp).1),← hcop.sum_divisors_mul,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hdef
  omega

private lemma no_spare (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 31 ≤ p) (hc : s.card = 6)
    (r : ℕ) (hr : 29 ≤ r)
    (hn : 75959961*(r * ∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (75959961*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  let P := ∏ p ∈ s, p
  have hP : 0 < P := prod_pos fun p hp => (hs p hp).1.pos
  have hlt : P < r*P := by
    have := Nat.mul_le_mul_right P hr
    omega
  have hdef := hd (75959961*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left _ _),Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune s (fun p hp => (hs p hp).1) 119 144488448 151919922 r (by decide)
    (by omega) (by omega) (deficit s hs hdef)
  rw [hc] at h
  have c : 13164830350557 * 119^(119*6) * 151919922^(119+1) ≤
      (29:ℕ) * (119+1)^((119+1)*6) * 144488448^(119+1) := by decide +kernel
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)))

private lemma bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 31 ≤ p) (hc : s.card = 6)
    (hn : 75959961*(∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (75959961*(∏ p ∈ s, p)).properDivisors, d.Deficient)
    (p : ℕ) (hp : p ∈ s) : p ≤ 1371 := by
  let t := s.erase p
  let P := ∏ x ∈ t, x
  have ht : ∀ x ∈ t, x.Prime ∧ 31 ≤ x := fun x hx => hs x (mem_of_mem_erase hx)
  have hP : 0 < P := prod_pos fun x hx => (ht x hx).1.pos
  have heq : p*P = ∏ x ∈ s, x := mul_prod_erase _ (fun x => x) hp
  have hlt : P < ∏ x ∈ s, x := by
    rw [← heq]
    have := Nat.mul_le_mul_right P (hs p hp).2
    omega
  have hdef := hd (75959961*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (by rw [← heq];exact Nat.dvd_mul_left _ _),
      Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune t (fun x hx => (ht x hx).1) 99 144488448 151919922 p (by decide)
    (hs p hp).1.pos (show p*P ≤ _ by omega) (deficit t ht hdef)
  rw [show t.card = 5 by unfold t;rw [card_erase_of_mem hp,hc]] at h
  have c : 13164830350557 * 99^(99*5) * 151919922^(99+1) ≤
      (1372:ℕ) * (99+1)^((99+1)*5) * 144488448^(99+1) := by decide +kernel
  by_contra! hlt'
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlt')))

private lemma finite_check : closes 6 31 1 1 = true := by
  rw [closes]
  split
  · rfl
  split
  · rfl
  apply List.all_eq_true.mpr
  intro p hp
  change p ∈ List.range' 31 46 2 at hp
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hp
  interval_cases i <;> decide +kernel

private lemma strict_upper {A B P D : ℕ} (he : A*D = B*P + 1) (hP : 1 < P) :
    A*D < (B+1)*P := by
  rw [he, Nat.succ_mul]
  omega

private lemma gap_one {x y : ℕ} (h : y < x) (he : x-y < 2) : x = y+1 := by omega

private lemma finish (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 31 ≤ p)
    (hc : s.card = 6) (r : ℕ) (hr : 0 < r) (hge : r = 1 ∨ 29 ≤ r)
    (hn : 75959961*(r * ∏ p ∈ s, p) < 10^21)
    (hw : (75959961*(r * ∏ p ∈ s, p)).Weird)
    (hd : ∀ d ∈ (75959961*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  rcases hge with rfl|h19
  case inr => exact no_spare s hs hc r h19 hn hd
  rw [one_mul] at hn hw hd
  obtain ⟨ha,hnot⟩ := hw
  let P := ∏ p ∈ s, p
  let D := ∏ p ∈ s, (p+1)
  have hb := bound s hs hc hn hd
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => (hs p hp).1
  have hcop : Nat.Coprime 75959961 P :=
    Nat.Coprime.prod_right fun p hp =>
      ((hpr p hp).coprime_iff_not_dvd.mpr (coprime (hpr p hp) (hs p hp).2)).symm
  have hP : 31 ≤ P := by
    have h : (∏ _p ∈ s, 31) ≤ P :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).2)
    rw [prod_const,hc] at h
    omega
  have heq : (∑ i ∈ (75959961*P).properDivisors, i) + 75959961*P = 144488448*D := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self,hcop.sum_divisors_mul,sum_full]
    exact congrArg (144488448*·) (tail_sum s hpr)
  unfold Nat.Abundant at ha
  change 75959961*P < (∑ i ∈ (75959961*P).properDivisors, i) at ha
  let E := 24081408*D - 25319987*P
  have hlow : 25319987*P < 24081408*D := by omega
  have hcap : P ≤ 13164830350557 := by omega
  have hsmall : 2 ≤ E := by
    by_contra! bad
    have he := gap_one hlow bad
    exact search 6 1 1 31 s (fun p hp => ⟨hpr p hp,(hs p hp).2,hb p hp⟩)
      hc (by decide) (by decide) (by rw [one_mul]; exact hcap) hlow
      (strict_upper he (lt_of_lt_of_le (by decide : 1 < 31) hP)) he finite_check
  have hodd : ¬ 2 ∣ P :=
    Nat.prime_two.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes Nat.prime_two (hpr p hp)).mpr (by have := (hs p hp).2;omega))
  have heo : ¬ 2 ∣ E := by
    intro he
    have hsum : E + 25319987*P = 24081408*D := Nat.sub_add_cancel hlow.le
    apply hodd
    apply (by decide : Nat.Coprime 2 25319987).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_right he).mp
    rw [hsum]
    exact dvd_mul_of_dvd_left (by decide) _
  have hshort : 4976640*D < 5238618*P := by
    have hcp : Nat.Coprime 2619309 P := hcop.of_dvd_left (by decide)
    have hdef := hd (2619309*P) (Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right (by decide) P,by change 2619309*P < 75959961*P; omega⟩)
    unfold Nat.Deficient at hdef
    unfold D
    rw [← tail_sum s hpr,← sum_short,← hcp.sum_divisors_mul,
      Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hbig : E ≤ 29200*P := by unfold E;omega
  obtain ⟨u,hu,hue⟩ := grow_all s hc hn (fun p hp =>
    ⟨hpr p hp,(hs p hp).2,hb p hp,coprime (hpr p hp) (hs p hp).2⟩) E (by omega) hbig
  change u ⊆ (75959961*P).properDivisors at hu
  apply hnot
  refine ⟨show 0 < 75959961*P by omega,(75959961*P).properDivisors \ u,sdiff_subset,?_⟩
  have hsum := sum_sdiff (f:=fun x => x) hu
  unfold E at hue
  omega

private lemma box : 
  let fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
  let closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closed ([(3,1,true),(7,1,true),(11,1,true),(17,1,true),(23,1,true),(29,2,false)],31,6) := by
  intro fitsBox closed xs ys hbox _ n hn hw hd
  obtain ⟨hx,hy,hc⟩ := hbox
  cases hx with
  | cons h1 tail =>
    cases tail with
    | cons h2 tail =>
      cases tail with
      | cons h3 tail =>
        cases tail with
        | cons h4 tail =>
          cases tail with
          | cons h5 tail =>
            cases tail with
            | cons h6 tail =>
              cases tail
              rename_i a b c d e f hpair
              obtain ⟨s,hs,hp,k,hk,hsk,hy'⟩ := decomp ys 31 hy
              let r := 29^(f.2-2)*k
              have hr : 0 < r := Nat.mul_pos (pow_pos (by decide) _) hk
              have hge : r = 1 ∨ 29 ≤ r := by
                by_cases h : f.2 = 2
                · unfold r
                  rw [h,Nat.sub_self,pow_zero,one_mul]
                  exact hsk.imp_right fun h => by omega
                have he : 2 ≤ f.2 := h6.2.2.1
                right
                exact le_trans (show 29 ≤ 29^(f.2-2) by
                  simpa using Nat.pow_le_pow_right (by decide : 0 < 29) (by omega : 1 ≤ f.2-2))
                    (Nat.le_mul_of_pos_right _ hk)
              have eq : n = 75959961 * (r * ∏ p ∈ s, p) := by
                unfold n r
                simp only [List.cons_append,List.nil_append,List.map_cons,List.prod_cons,hy']
                rw [← h1.2.1,← h1.2.2.2 rfl,
                  ← h2.2.1,← h2.2.2.2 rfl,
                  ← h3.2.1,← h3.2.2.2 rfl,
                  ← h4.2.1,← h4.2.2.2 rfl,
                  ← h5.2.1,← h5.2.2.2 rfl,
                  ← h6.2.1]
                rw [show 29^f.2 = 29^(f.2-2)*29^2 by rw [← pow_add,Nat.sub_add_cancel h6.2.2.1]]
                ring
              rw [eq] at hn hw hd
              exact finish s hp (hs.trans hc) r hr hge hn hw hd

end Case29

namespace Case31

private lemma coprime {p : ℕ} (hp : p.Prime) (hl : 33 ≤ p) : ¬p ∣ 81198579 := by
  intro hd
  rw [show (81198579:ℕ) = 3*7*11*17*23*29*31 by decide] at hd
  rcases hp.dvd_mul.mp hd with hd|h
  · rcases hp.dvd_mul.mp hd with hd|h
    · rcases hp.dvd_mul.mp hd with hd|h
      · rcases hp.dvd_mul.mp hd with hd|h
        · rcases hp.dvd_mul.mp hd with hd|h
          · rcases hp.dvd_mul.mp hd with hd|h
            · have := Nat.le_of_dvd (by decide : 0 < 3) hd
              omega
            · have := Nat.le_of_dvd (by decide : 0 < 7) h
              omega
          · have := Nat.le_of_dvd (by decide : 0 < 11) h
            omega
        · have := Nat.le_of_dvd (by decide : 0 < 17) h
          omega
      · have := Nat.le_of_dvd (by decide : 0 < 23) h
        omega
    · have := Nat.le_of_dvd (by decide : 0 < 29) h
      omega
  · have := Nat.le_of_dvd (by decide : 0 < 31) h
    omega

private def covers (d c : ℕ) :=
  ∀ k : ℕ, 3 ≤ k → k ≤ c → ∃ s ⊆ d.properDivisors, ∑ x ∈ s, x = 6*k

private lemma core : covers 81198579 873200 := by
  intro k hk hk'
  let L : List ℕ := [1,3,7,11,17,21,23,29,31,33,51,69,77,87,93,119,161,187,203,217,231,253,319,341,357,391,483,493,527,561,609,651,667,713,759,899,957,1023,1173,1309,1479,1581,1771,2001,2139,2233,2387,2697,2737,3451,3689,3927,4301,4669,4991,5313,5423,5797,6293,6699,7161,7337,7843,8211,9889,10353,11067,11339,12121,12903,14007,14973,15283,16269,17391,18879,20677,22011,23529,29667,30107,34017,36363,37961,40579,45849,51359,54901,62031,69223,79373,84847,90321,106981,113883,121737,124729,133331,144739,154077,164703,168113,207669,227447,238119,254541,320943,351509,374187,399993,434217,504339]
  have h : ((sums L ||| (2^18-1)) &&& (2^5239201-1)) = 2^5239201-1 := by
    unfold L
    decide +kernel
  have hbit := congrArg (fun n : ℕ => n.testBit (6*k)) h
  have hu : 6*k < 5239201 := by omega
  have hl : ¬6*k < 18 := by omega
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
    decide_eq_true hu,decide_eq_false hl,Bool.or_false,Bool.and_true] at hbit
  obtain ⟨s,hs,he⟩ := realize L (by unfold L;decide) _ hbit
  have hdiv : ∀ x ∈ L.toFinset, x ∣ 81198579 ∧ x < 81198579 := by unfold L; decide +kernel
  exact ⟨s,fun x hx => Nat.mem_properDivisors.mpr (hdiv x (hs hx)),he⟩

private lemma grow (d c p : ℕ) (hp : 0 < p) (hne : ¬p ∣ d)
    (hcap : 3*p+3 ≤ c) (hc : covers d c) :
    covers (d*p) (c*p) := by
  intro k hk hk'
  have hsub : d.properDivisors ⊆ (d*p).properDivisors := by
    intro x hx
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd _,
      hl.trans_le (Nat.le_mul_of_pos_right _ hp)⟩
  by_cases low : k ≤ c
  · obtain ⟨s,hs,he⟩ := hc k hk low
    exact ⟨s,hs.trans hsub,he⟩
  let q := (k-3)/p
  let r := (k-3)%p
  have hr : r < p := Nat.mod_lt _ hp
  have he : r+p*q = k-3 := Nat.mod_add_div _ _
  have hq : 3 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hq' : q ≤ c := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_comm p c]
    omega
  obtain ⟨u,hu,hu'⟩ := hc (r+3) (by omega) (by omega)
  obtain ⟨v,hv,hv'⟩ := hc q hq hq'
  have hdis : Disjoint u (v.image (p*·)) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact hne ((Nat.dvd_mul_right p y).trans (Nat.mem_properDivisors.mp (hu hx)).1)
  refine ⟨u ∪ v.image (p*·),union_subset (hu.trans hsub) ?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (hv hy)
    rw [mul_comm p]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right hd p,Nat.mul_lt_mul_of_pos_right hl hp⟩
  · rw [sum_union hdis,sum_image (fun a _ b _ hh => Nat.mul_left_cancel hp hh),
      hu',← Finset.mul_sum,hv',mul_left_comm p 6]
    omega

private lemma grow_rest (A C : ℕ) (hC : 28815600 ≤ C) (hbase : covers A C) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 33 ≤ p ∧ p ≤ 7103 ∧ ¬p ∣ A) :
    covers (A*(∏ p ∈ s, p)) (C*(∏ p ∈ s, p)) := by
  induction s using Finset.induction_on with
  | empty => simpa using hbase
  | @insert p s hnot ih =>
    obtain ⟨hp,_,hhi,hne⟩ := hs p (mem_insert_self _ _)
    have ht := fun q hq => hs q (mem_insert_of_mem hq)
    have hcp : p.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp (ht r hr).1).mpr fun he => hnot (he ▸ hr)
    have hnd : ¬p ∣ A*(∏ r ∈ s, r) :=
      hp.coprime_iff_not_dvd.mp ((hp.coprime_iff_not_dvd.mpr hne).mul_right hcp)
    have hpos : 0 < ∏ p ∈ s, p := prod_pos fun p h => (ht p h).1.pos
    rw [prod_insert hnot,mul_comm p,← mul_assoc,← mul_assoc]
    exact grow _ _ _ hp.pos hnd (by
      have := Nat.mul_le_mul_right (∏ p ∈ s, p) hC
      omega) (ih ht)

private lemma grow_all (s : Finset ℕ) (hc : s.card = 5)
    (_hn : 81198579*(∏ p ∈ s, p) < 10^21)
    (hs : ∀ p ∈ s, p.Prime ∧ 33 ≤ p ∧ p ≤ 7103 ∧ ¬p ∣ 81198579) :
    covers (81198579*(∏ p ∈ s, p)) (873200*(∏ p ∈ s, p)) := by
  let p := s.min' (card_pos.mp (by omega))
  have hps : p ∈ s := s.min'_mem _
  obtain ⟨hp,hlo,_,hnd⟩ := hs p hps
  have hcap : 3*p+3 ≤ 873200 := by
    by_contra! h
    have hprod : (∏ _x ∈ s, 291066) ≤ ∏ x ∈ s, x :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun x hx =>
        le_trans (by omega : 291066 ≤ p) (s.min'_le x hx))
    rw [prod_const,hc] at hprod
    omega
  have hbase := grow _ _ p hp.pos hnd hcap core
  rw [← mul_prod_erase _ (fun q => q) hps,← mul_assoc,← mul_assoc]
  apply grow_rest _ _ (by omega) hbase
  intro q hq
  obtain ⟨hne,hq'⟩ := mem_erase.mp hq
  obtain ⟨hqpr,hqlo,hqhi,hqd⟩ := hs q hq'
  exact ⟨hqpr,hqlo,hqhi,hqpr.coprime_iff_not_dvd.mp
    ((hqpr.coprime_iff_not_dvd.mpr hqd).mul_right ((Nat.coprime_primes hqpr hp).mpr hne))⟩

private def blocked (A B q : ℕ) : Bool :=
  if A.gcd B ≠ 1 then true else
    let z := ((-B.gcdA A) % (A:ℤ)).toNat
    decide (A ∣ B*z+1 ∧ 12315486456973 < q*(z%A))

private lemma admissible (A B q D P : ℕ) (hk : q*P ≤ 12315486456973)
    (he : A*D = B*P+1) : blocked A B q = false := by
  have hd : A ∣ B*P+1 := ⟨D,he.symm⟩
  have hcp : A.gcd B = 1 :=
    Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right A B) _)).mp
      ((Nat.gcd_dvd_left A B).trans hd))
  rw [blocked,if_neg (not_not.mpr hcp),decide_eq_false_iff_not]
  let z := ((-B.gcdA A) % (A:ℤ)).toNat
  rintro ⟨hz,ht⟩
  have hz' : B*z + 1 ≡ B*P + 1 [MOD A] :=
    (Nat.modEq_zero_iff_dvd.mpr hz).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
  have hm : z%A = P%A := Nat.ModEq.cancel_left_of_coprime hcp (Nat.ModEq.add_right_cancel' _ hz')
  change 12315486456973 < q*(z%A) at ht
  rw [hm] at ht
  exact ht.not_ge ((Nat.mul_le_mul_left _ (Nat.mod_le P A)).trans hk)

private lemma even_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) :
    2^s.card ∣ ∏ p ∈ s, (p+1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hnot ih =>
    obtain ⟨hp,hl⟩ := hs p (mem_insert_self _ _)
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    rw [card_insert_of_notMem hnot,pow_succ',prod_insert hnot]
    exact Nat.mul_dvd_mul (by omega) (ih fun q hq => hs q (mem_insert_of_mem hq))

private def closes : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, q, h =>
    decide (26542080*h ≠ 27066193*q + 1)
  | m+1, l, q, h =>
    if blocked (26542080*h*2^(m+1)) (27066193*q) q ∨ 12315486456973 < q ∨ 27066194*q ≤ 26542080*h then true
    else if 0 < m ∧ 12315486456973 * 123^(123*(m+1)) * (27066194*q)^124 ≤
        q * 124^(124*(m+1)) * (26542080*h)^124 then true
    else
      let lo := max l (26542080*h / (27066194*q - 26542080*h) + 1)
      let hi := if 26542080*h < 27066193*q then min 7103 (27066193*q*(m+1)/(27066193*q - 26542080*h)) else 7103
      let first := lo + (lo+1)%2
      let last := if m = 1 then min hi (Nat.sqrt (12315486456973/q)) else hi
      (List.range' first ((last+2-first)/2) 2).all fun p =>
        if q*p^(m+1) ≤ 12315486456973 ∧
            ((p ≤ 97 ∧ p.Prime) ∨ p.Coprime (Nat.factorial 97))
        then closes m (p+1) (q*p) (h*(p+1))
        else true

private lemma prune (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (b A B q : ℕ)
    (hb : 0 < b) (hq : 0 < q)
    (hsize : q * (∏ p ∈ s, p) ≤ 12315486456973)
    (hdef : A * (∏ p ∈ s, (p+1)) < B * (∏ p ∈ s, p)) :
    q * (b+1)^((b+1)*s.card) * A^(b+1) < 12315486456973 * b^(b*s.card) * B^(b+1) := by
  let P := ∏ p ∈ s, p
  let D := ∏ p ∈ s, (p+1)
  have ht : (∏ p ∈ s, (b+1)^(b+1) * p^b) ≤ ∏ p ∈ s, b^b * (p+1)^(b+1) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => tangent b p hb (hs p hp).pos)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, prod_pow, prod_pow,
    ← pow_mul, ← pow_mul] at ht
  apply Nat.lt_of_mul_lt_mul_left (a:=P^b)
  calc
    _ = q * A^(b+1) * ((b+1)^((b+1)*s.card) * P^b) := by ring
    _ ≤ q * A^(b+1) * (b^(b*s.card)*D^(b+1)) := Nat.mul_le_mul_left _ ht
    _ = q * b^(b*s.card) * (A * D)^(b+1) := by rw [mul_pow]; ring
    _ < q * b^(b*s.card) * (B * P)^(b+1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hdef (by omega)) (by positivity)
    _ = P^b * ((q * P) * b^(b*s.card) * B^(b+1)) := by rw [mul_pow, pow_succ P]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsize))

private lemma tail_control (s : Finset ℕ) (p : ℕ) (hl : ∀ x ∈ s, p ≤ x) :
    p * (∏ x ∈ s, (x+1)) ≤ p * (∏ x ∈ s, x) + s.card * (∏ x ∈ s, (x+1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h := ih (fun r hr => hl r (mem_insert_of_mem hr))
    rw [prod_insert hx,prod_insert hx,card_insert_of_notMem hx]
    let D := ∏ y ∈ s, (y+1)
    let P := ∏ y ∈ s, y
    calc
      _ = x * (p * D) + p * D := by ring
      _ ≤ x * (p * P + s.card * D) + x * D :=
        Nat.add_le_add (Nat.mul_le_mul_left x h)
          (Nat.mul_le_mul_right _ (hl x (mem_insert_self _ _)))
      _ ≤ _ := by unfold D P; nlinarith [Nat.zero_le (∏ y ∈ s, (y+1)), Nat.zero_le (s.card * (∏ y ∈ s, (y+1)))]

private lemma upper (s : Finset ℕ) (p q h : ℕ) (hp : 0 < p)
    (hl : ∀ x ∈ s, p ≤ x)
    (ha : 27066193*q*(∏ x ∈ s, x) < 26542080*h*(∏ x ∈ s, (x+1))) (hcap : p ≤ 7103) :
    p ≤ if 26542080*h < 27066193*q then min 7103 (27066193*q*s.card/(27066193*q-26542080*h)) else 7103 := by
  split
  · rename_i ht
    apply le_min hcap
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 27066193*q-26542080*h)).mpr
    let D := ∏ y ∈ s, (y+1)
    let P := ∏ y ∈ s, y
    have hb : 27066193*q*(p*D) ≤ 27066193*q*(p*P+s.card*D) := Nat.mul_le_mul_left _ (tail_control s p hl)
    have he : p * (27066193*q-26542080*h) + p * (26542080*h) = p * (27066193*q) := by
      rw [← Nat.mul_add,Nat.sub_add_cancel ht.le]
    have hltd : p*(27066193*q*P) < p*(26542080*h*D) := Nat.mul_lt_mul_of_pos_left ha hp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < D from prod_pos fun _ _ => Nat.succ_pos _)
    have hz := congrArg (· * D) he
    nlinarith only [hb,hltd,hz]
  · exact hcap

private lemma search (m : ℕ) (q h l : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ l ≤ p ∧ p ≤ 7103)
    (hc : s.card = m) (hl5 : 5 ≤ l) (hq : 0 < q)
    (hk : q * (∏ p ∈ s, p) ≤ 12315486456973)
    (ha : 27066193*q*(∏ x ∈ s, x) < 26542080*h*(∏ x ∈ s, (x+1)))
    (hd : 26542080*h*(∏ x ∈ s, (x+1)) < 27066194*q*(∏ x ∈ s, x))
    (he : 26542080*h*(∏ x ∈ s, (x+1)) = 27066193*q*(∏ x ∈ s, x) + 1)
    (ht : closes m l q h = true) :
    False := by
  induction m generalizing q h l s with
  | zero =>
    have heq := card_eq_zero.mp hc
    rw [closes,decide_eq_true_eq] at ht
    subst s
    simp only [prod_empty,mul_one] at hk ha hd he
    exact ht he
  | succ m ih =>
    let p := s.min' (card_pos.mp (by omega))
    have hps : p ∈ s := s.min'_mem _
    have hl : ∀ r ∈ s, p ≤ r := fun r hr => s.min'_le r hr
    obtain ⟨hp,hpl,hpu⟩ := hs p hps
    have hpr : ∀ x ∈ s, x.Prime := fun x hx => (hs x hx).1
    have hqp := prune s hpr 123 (26542080*h) (27066194*q) q (by decide) hq hk hd
    rw [hc] at hqp
    let t := s.erase p
    let P := ∏ x ∈ t, x
    let D := ∏ x ∈ t, (x+1)
    have ep : (∏ x ∈ s, x) = p*P := (mul_prod_erase s (fun x => x) hps).symm
    have ed : (∏ x ∈ s, (x+1)) = (p+1)*D := (mul_prod_erase s (fun x => x+1) hps).symm
    have hP : 0 < P := prod_pos fun x hx => (hpr x (mem_erase.mp hx).2).pos
    have hPD : P ≤ D := prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.le_succ _
    have hsmall : 26542080*h*(p+1) < 27066194*q*p := by
      apply Nat.lt_of_mul_lt_mul_right (a:=P)
      rw [ed,ep,← mul_assoc,← mul_assoc] at hd
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hPD) hd
    have hsep : 26542080*h < 27066194*q := by
      apply Nat.lt_of_mul_lt_mul_right (a:=p)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ p)) hsmall
    have hlo : max l (26542080*h / (27066194*q - 26542080*h) + 1) ≤ p := by
      apply max_le hpl
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 27066194*q - 26542080*h)).mpr
      rw [Nat.mul_sub, Nat.lt_sub_iff_add_lt]
      nlinarith only [hsmall]
    have hhi := upper s p q h hp.pos hl ha hpu
    rw [hc] at hhi
    have hkq : q * p^(m+1) ≤ 12315486456973 := by
      have hpw : (∏ _x ∈ s, p) ≤ ∏ x ∈ s, x :=
        prod_le_prod (fun _ _ => Nat.zero_le _) hl
      rw [prod_const,hc] at hpw
      exact (Nat.mul_le_mul_left q hpw).trans hk
    have hq' : q ≤ 12315486456973 :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)) hkq
    obtain ⟨D',hD'⟩ := even_prod s (fun x hx => ⟨hpr x hx,hl5.trans (hs x hx).2.1⟩)
    rw [hc] at hD'
    have he' := he
    rw [hD',← mul_assoc] at he'
    rw [closes,admissible _ _ _ _ _ hk he',if_neg (not_or.mpr ⟨by decide,not_or.mpr ⟨not_lt.mpr hq',not_le.mpr hsep⟩⟩),
      if_neg (fun h => hqp.not_ge h.2)] at ht
    have hit := List.all_eq_true.mp ht p
    have htest : (p ≤ 97 ∧ p.Prime) ∨ p.Coprime (Nat.factorial 97) := by
      by_cases hu : p ≤ 97
      · exact Or.inl ⟨hu,hp⟩
      exact Or.inr (hp.coprime_iff_not_dvd.mpr (fun hf => hu (hp.dvd_factorial.mp hf)))
    let lo := max l (26542080*h / (27066194*q - 26542080*h) + 1)
    have hod := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hh : m = 1 → p ≤ Nat.sqrt (12315486456973 / q) := by
      intro hm
      apply Nat.le_sqrt.mpr
      apply (Nat.le_div_iff_mul_le hq).mpr
      rw [mul_comm q] at hkq
      rw [← sq]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))) hkq
    specialize hit (List.mem_range'.mpr ⟨(p - (lo + (lo+1)%2))/2, by
      unfold lo
      split <;> omega, by unfold lo; omega⟩)
    rw [if_pos (And.intro hkq htest)] at hit
    rw [ep] at hk
    rw [ep,ed] at hd ha he
    apply ih (q*p) (h*(p+1)) (p+1) t _ _ (by omega) (Nat.mul_pos hq hp.pos) _ _ _ _ hit
    · intro x hx
      obtain ⟨hne,hsx⟩ := mem_erase.mp hx
      exact ⟨hpr x hsx, lt_of_le_of_ne (hl x hsx) (Ne.symm hne), (hs x hsx).2.2⟩
    · unfold t; rw [card_erase_of_mem hps]; omega
    · simpa only [mul_assoc] using hk
    · simpa only [mul_assoc] using ha
    · simpa only [mul_assoc] using hd
    · simpa only [mul_assoc] using he

private lemma sum_full : (∑ i ∈ (81198579:ℕ).divisors, i) = 159252480 := by
  rw [show (81198579:ℕ) = 3*7*11*17*23*29*31 by decide,
    (by decide : Nat.Coprime (3*7*11*17*23*29) 31).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7*11*17*23) 29).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7*11*17) 23).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7*11) 17).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7) 11).sum_divisors_mul,
    (by decide : Nat.Coprime 3 7).sum_divisors_mul]
  decide +kernel

private lemma sum_short : (∑ i ∈ (2619309:ℕ).divisors, i) = 4976640 := by
  rw [show (2619309:ℕ) = 3*7*11*17*23*29 by decide,
    (by decide : Nat.Coprime (3*7*11*17*23) 29).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7*11*17) 23).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7*11) 17).sum_divisors_mul,
    (by decide : Nat.Coprime (3*7) 11).sum_divisors_mul,
    (by decide : Nat.Coprime 3 7).sum_divisors_mul]
  decide +kernel

private lemma deficit (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 33 ≤ p)
    (hdef : (81198579 * ∏ p ∈ s, p).Deficient) :
    159252480 * (∏ p ∈ s, (p+1)) < 162397158 * (∏ p ∈ s, p) := by
  have hcop : Nat.Coprime 81198579 (∏ p ∈ s, p) :=
    Nat.Coprime.prod_right fun p hp =>
      ((hs p hp).1.coprime_iff_not_dvd.mpr (coprime (hs p hp).1 (hs p hp).2)).symm
  rw [← sum_full,← tail_sum s (fun p hp => (hs p hp).1),← hcop.sum_divisors_mul,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hdef
  omega

private lemma no_spare (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 33 ≤ p) (hc : s.card = 5)
    (r : ℕ) (hr : 31 ≤ r)
    (hn : 81198579*(r * ∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (81198579*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  let P := ∏ p ∈ s, p
  have hP : 0 < P := prod_pos fun p hp => (hs p hp).1.pos
  have hlt : P < r*P := by
    have := Nat.mul_le_mul_right P hr
    omega
  have hdef := hd (81198579*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left _ _),Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune s (fun p hp => (hs p hp).1) 255 159252480 162397158 r (by decide)
    (by omega) (by omega) (deficit s hs hdef)
  rw [hc] at h
  have c : 12315486456973 * 255^(255*5) * 162397158^(255+1) ≤
      (31:ℕ) * (255+1)^((255+1)*5) * 159252480^(255+1) := by decide +kernel
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)))

private lemma bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 33 ≤ p) (hc : s.card = 5)
    (hn : 81198579*(∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (81198579*(∏ p ∈ s, p)).properDivisors, d.Deficient)
    (p : ℕ) (hp : p ∈ s) : p ≤ 7103 := by
  let t := s.erase p
  let P := ∏ x ∈ t, x
  have ht : ∀ x ∈ t, x.Prime ∧ 33 ≤ x := fun x hx => hs x (mem_of_mem_erase hx)
  have hP : 0 < P := prod_pos fun x hx => (ht x hx).1.pos
  have heq : p*P = ∏ x ∈ s, x := mul_prod_erase _ (fun x => x) hp
  have hlt : P < ∏ x ∈ s, x := by
    rw [← heq]
    have := Nat.mul_le_mul_right P (hs p hp).2
    omega
  have hdef := hd (81198579*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (by rw [← heq];exact Nat.dvd_mul_left _ _),
      Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune t (fun x hx => (ht x hx).1) 204 159252480 162397158 p (by decide)
    (hs p hp).1.pos (show p*P ≤ _ by omega) (deficit t ht hdef)
  rw [show t.card = 4 by unfold t;rw [card_erase_of_mem hp,hc]] at h
  have c : 12315486456973 * 204^(204*4) * 162397158^(204+1) ≤
      (7104:ℕ) * (204+1)^((204+1)*4) * 159252480^(204+1) := by decide +kernel
  by_contra! hlt'
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlt')))

private lemma finite_check : closes 5 33 1 1 = true := by
  rw [closes]
  split
  · rfl
  split
  · rfl
  apply List.all_eq_true.mpr
  intro p hp
  change p ∈ List.range' 51 104 2 at hp
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hp
  interval_cases i <;> decide +kernel

private lemma strict_upper {A B P D : ℕ} (he : A*D = B*P + 1) (hP : 1 < P) :
    A*D < (B+1)*P := by
  rw [he, Nat.succ_mul]
  omega

private lemma gap_one {x y : ℕ} (h : y < x) (he : x-y < 2) : x = y+1 := by omega

private lemma finish (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 33 ≤ p)
    (hc : s.card = 5) (r : ℕ) (hr : 0 < r) (hge : r = 1 ∨ 31 ≤ r)
    (hn : 81198579*(r * ∏ p ∈ s, p) < 10^21)
    (hw : (81198579*(r * ∏ p ∈ s, p)).Weird)
    (hd : ∀ d ∈ (81198579*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  rcases hge with rfl|h19
  case inr => exact no_spare s hs hc r h19 hn hd
  rw [one_mul] at hn hw hd
  obtain ⟨ha,hnot⟩ := hw
  let P := ∏ p ∈ s, p
  let D := ∏ p ∈ s, (p+1)
  have hb := bound s hs hc hn hd
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => (hs p hp).1
  have hcop : Nat.Coprime 81198579 P :=
    Nat.Coprime.prod_right fun p hp =>
      ((hpr p hp).coprime_iff_not_dvd.mpr (coprime (hpr p hp) (hs p hp).2)).symm
  have hP : 33 ≤ P := by
    have h : (∏ _p ∈ s, 33) ≤ P :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).2)
    rw [prod_const,hc] at h
    omega
  have heq : (∑ i ∈ (81198579*P).properDivisors, i) + 81198579*P = 159252480*D := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self,hcop.sum_divisors_mul,sum_full]
    exact congrArg (159252480*·) (tail_sum s hpr)
  unfold Nat.Abundant at ha
  change 81198579*P < (∑ i ∈ (81198579*P).properDivisors, i) at ha
  let E := 26542080*D - 27066193*P
  have hlow : 27066193*P < 26542080*D := by omega
  have hcap : P ≤ 12315486456973 := by omega
  have hsmall : 2 ≤ E := by
    by_contra! bad
    have he := gap_one hlow bad
    exact search 5 1 1 33 s (fun p hp => ⟨hpr p hp,(hs p hp).2,hb p hp⟩)
      hc (by decide) (by decide) (by rw [one_mul]; exact hcap) hlow
      (strict_upper he (lt_of_lt_of_le (by decide : 1 < 33) hP)) he finite_check
  have hodd : ¬ 2 ∣ P :=
    Nat.prime_two.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes Nat.prime_two (hpr p hp)).mpr (by have := (hs p hp).2;omega))
  have heo : ¬ 2 ∣ E := by
    intro he
    have hsum : E + 27066193*P = 26542080*D := Nat.sub_add_cancel hlow.le
    apply hodd
    apply (by decide : Nat.Coprime 2 27066193).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_right he).mp
    rw [hsum]
    exact dvd_mul_of_dvd_left (by decide) _
  have hshort : 4976640*D < 5238618*P := by
    have hcp : Nat.Coprime 2619309 P := hcop.of_dvd_left (by decide)
    have hdef := hd (2619309*P) (Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right (by decide) P,by change 2619309*P < 81198579*P; omega⟩)
    unfold Nat.Deficient at hdef
    unfold D
    rw [← tail_sum s hpr,← sum_short,← hcp.sum_divisors_mul,
      Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hbig : E ≤ 873200*P := by unfold E;omega
  obtain ⟨u,hu,hue⟩ := grow_all s hc hn (fun p hp =>
    ⟨hpr p hp,(hs p hp).2,hb p hp,coprime (hpr p hp) (hs p hp).2⟩) E (by omega) hbig
  change u ⊆ (81198579*P).properDivisors at hu
  apply hnot
  refine ⟨show 0 < 81198579*P by omega,(81198579*P).properDivisors \ u,sdiff_subset,?_⟩
  have hsum := sum_sdiff (f:=fun x => x) hu
  unfold E at hue
  omega

private lemma box : 
  let fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
  let closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closed ([(3,1,true),(7,1,true),(11,1,true),(17,1,true),(23,1,true),(29,1,true),(31,1,false)],33,5) := by
  intro fitsBox closed xs ys hbox _ n hn hw hd
  obtain ⟨hx,hy,hc⟩ := hbox
  cases hx with
  | cons h1 tail =>
    cases tail with
    | cons h2 tail =>
      cases tail with
      | cons h3 tail =>
        cases tail with
        | cons h4 tail =>
          cases tail with
          | cons h5 tail =>
            cases tail with
            | cons h6 tail =>
              cases tail with
              | cons h7 tail =>
                cases tail
                rename_i a b c d e f g hpair
                obtain ⟨s,hs,hp,k,hk,hsk,hy'⟩ := decomp ys 33 hy
                let r := 31^(g.2-1)*k
                have hr : 0 < r := Nat.mul_pos (pow_pos (by decide) _) hk
                have hge : r = 1 ∨ 31 ≤ r := by
                  by_cases h : g.2 = 1
                  · unfold r
                    rw [h,Nat.sub_self,pow_zero,one_mul]
                    exact hsk.imp_right fun h => by omega
                  have he : 1 ≤ g.2 := h7.2.2.1
                  right
                  exact le_trans (show 31 ≤ 31^(g.2-1) by
                    simpa using Nat.pow_le_pow_right (by decide : 0 < 31) (by omega : 1 ≤ g.2-1))
                      (Nat.le_mul_of_pos_right _ hk)
                have eq : n = 81198579 * (r * ∏ p ∈ s, p) := by
                  unfold n r
                  simp only [List.cons_append,List.nil_append,List.map_cons,List.prod_cons,hy']
                  rw [← h1.2.1,← h1.2.2.2 rfl,
                    ← h2.2.1,← h2.2.2.2 rfl,
                    ← h3.2.1,← h3.2.2.2 rfl,
                    ← h4.2.1,← h4.2.2.2 rfl,
                    ← h5.2.1,← h5.2.2.2 rfl,
                    ← h6.2.1,← h6.2.2.2 rfl,
                    ← h7.2.1]
                  rw [show 31^g.2 = 31^(g.2-1)*31^1 by rw [← pow_add,Nat.sub_add_cancel h7.2.2.1]]
                  ring
                rw [eq] at hn hw hd
                exact finish s hp (hs.trans hc) r hr hge hn hw hd

end Case31

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1
  intro fitsBox closed h19single h19many h29 h31 h25 h17many h19 xs ys hbox hpair n hn hw hd
  obtain ⟨hx,hy,hc⟩ := hbox
  change ys.length = 9 at hc
  cases hx with
  | cons h1 tail1 =>
    cases tail1 with
    | cons h2 tail2 =>
      cases tail2 with
      | cons h3 tail3 =>
        cases tail3
        rename_i a b c
        cases ys with
        | nil => simp at hc
        | cons d ys =>
          obtain ⟨hlod,hgtd,hprd,hodd,hed,taild⟩ := hy
          change 15 ≤ d.1 at hlod
          change 0 < d.2 at hed
          rw [List.length_cons] at hc
          by_cases highd : 19 ≤ d.1
          case pos =>
            apply h19 [a,b,c] (d::ys) _ hpair hn hw hd
            refine ⟨?_, ⟨highd,hgtd,hprd,hodd,hed,taild⟩, ?_⟩
            · exact (.cons h1 (.cons h2 (.cons h3 .nil)))
            · change (d::ys).length = 9;rw [List.length_cons];omega
          have altd : d.1 = 17 := by
            have test : ∀ p ∈ Icc 15 18, Nat.Prime p → p = 17 := by decide
            exact test d.1 (mem_Icc.mpr ⟨hlod,by omega⟩) hprd
          have eq17 := altd
          · rw [eq17] at taild
            by_cases one17 : d.2 = 1
            case neg =>
              apply h17many [a,b,c,d] ys _ hpair hn hw hd
              refine ⟨?_, taild, ?_⟩
              · exact (.cons h1 (.cons h2 (.cons h3 (.cons ⟨hprd,eq17.symm,by change 2 ≤ d.2;omega,by simp⟩ .nil))))
              · change ys.length = 8
                omega
            cases ys with
            | nil => simp at hc
            | cons e ys =>
              obtain ⟨hloe,hgte,hpre,hode,hee,taile⟩ := taild
              change 19 ≤ e.1 at hloe
              change 0 < e.2 at hee
              rw [List.length_cons] at hc
              by_cases highe : 25 ≤ e.1
              case pos =>
                apply h25 [a,b,c,d] (e::ys) _ hpair hn hw hd
                refine ⟨?_, ⟨highe,hgte,hpre,hode,hee,taile⟩, ?_⟩
                · exact (.cons h1 (.cons h2 (.cons h3 (.cons ⟨hprd,eq17.symm,hed,fun _ => one17.symm⟩ .nil))))
                · change (e::ys).length = 8;rw [List.length_cons];omega
              have alte : e.1 = 19 ∨ e.1 = 23 := by
                have test : ∀ p ∈ Icc 19 24, Nat.Prime p → p = 19 ∨ p = 23 := by decide
                exact test e.1 (mem_Icc.mpr ⟨hloe,by omega⟩) hpre
              rcases alte with eq19|eq23
              · rw [eq19] at taile
                by_cases one19 : e.2 = 1
                case neg =>
                  apply h19many [a,b,c,d,e] ys _ hpair hn hw hd
                  refine ⟨?_, taile, ?_⟩
                  · exact (.cons h1 (.cons h2 (.cons h3 (.cons ⟨hprd,eq17.symm,hed,fun _ => one17.symm⟩ (.cons ⟨hpre,eq19.symm,by change 2 ≤ e.2;omega,by simp⟩ .nil)))))
                  · change ys.length = 7
                    omega
                apply h19single [a,b,c,d,e] ys _ hpair hn hw hd
                refine ⟨?_, taile, ?_⟩
                · exact (.cons h1 (.cons h2 (.cons h3 (.cons ⟨hprd,eq17.symm,hed,fun _ => one17.symm⟩ (.cons ⟨hpre,eq19.symm,hee,fun _ => one19.symm⟩ .nil)))))
                · change ys.length = 7
                  omega
              · rw [eq23] at taile
                by_cases one23 : e.2 = 1
                case neg =>
                  apply Case23.box [a,b,c,d,e] ys _ hpair hn hw hd
                  refine ⟨?_, taile, ?_⟩
                  · exact (.cons h1 (.cons h2 (.cons h3 (.cons ⟨hprd,eq17.symm,hed,fun _ => one17.symm⟩ (.cons ⟨hpre,eq23.symm,by change 2 ≤ e.2;omega,by simp⟩ .nil)))))
                  · change ys.length = 7
                    omega
                cases ys with
                | nil => simp at hc
                | cons f ys =>
                  obtain ⟨hlof,hgtf,hprf,hodf,hef,tailf⟩ := taile
                  change 25 ≤ f.1 at hlof
                  change 0 < f.2 at hef
                  rw [List.length_cons] at hc
                  by_cases highf : 31 ≤ f.1
                  case pos =>
                    apply h31 [a,b,c,d,e] (f::ys) _ hpair hn hw hd
                    refine ⟨?_, ⟨highf,hgtf,hprf,hodf,hef,tailf⟩, ?_⟩
                    · exact (.cons h1 (.cons h2 (.cons h3 (.cons ⟨hprd,eq17.symm,hed,fun _ => one17.symm⟩ (.cons ⟨hpre,eq23.symm,hee,fun _ => one23.symm⟩ .nil)))))
                    · change (f::ys).length = 7;rw [List.length_cons];omega
                  have altf : f.1 = 29 := by
                    have test : ∀ p ∈ Icc 25 30, Nat.Prime p → p = 29 := by decide
                    exact test f.1 (mem_Icc.mpr ⟨hlof,by omega⟩) hprf
                  have eq29 := altf
                  · rw [eq29] at tailf
                    by_cases one29 : f.2 = 1
                    case neg =>
                      apply Case29.box [a,b,c,d,e,f] ys _ hpair hn hw hd
                      refine ⟨?_, tailf, ?_⟩
                      · exact (.cons h1 (.cons h2 (.cons h3 (.cons ⟨hprd,eq17.symm,hed,fun _ => one17.symm⟩ (.cons ⟨hpre,eq23.symm,hee,fun _ => one23.symm⟩ (.cons ⟨hprf,eq29.symm,by change 2 ≤ f.2;omega,by simp⟩ .nil))))))
                      · change ys.length = 6
                        omega
                    cases ys with
                    | nil => simp at hc
                    | cons g ys =>
                      obtain ⟨hlog,hgtg,hprg,hodg,heg,tailg⟩ := tailf
                      change 31 ≤ g.1 at hlog
                      change 0 < g.2 at heg
                      rw [List.length_cons] at hc
                      by_cases highg : 33 ≤ g.1
                      case pos =>
                        apply h29 [a,b,c,d,e,f] (g::ys) _ hpair hn hw hd
                        refine ⟨?_, ⟨highg,hgtg,hprg,hodg,heg,tailg⟩, ?_⟩
                        · exact (.cons h1 (.cons h2 (.cons h3 (.cons ⟨hprd,eq17.symm,hed,fun _ => one17.symm⟩ (.cons ⟨hpre,eq23.symm,hee,fun _ => one23.symm⟩ (.cons ⟨hprf,eq29.symm,hef,fun _ => one29.symm⟩ .nil))))))
                        · change (g::ys).length = 6;rw [List.length_cons];omega
                      have altg : g.1 = 31 := by
                        have test : ∀ p ∈ Icc 31 32, Nat.Prime p → p = 31 := by decide
                        exact test g.1 (mem_Icc.mpr ⟨hlog,by omega⟩) hprg
                      have eq31 := altg
                      · rw [eq31] at tailg
                        apply Case31.box [a,b,c,d,e,f,g] ys _ hpair hn hw hd
                        refine ⟨?_, tailg, ?_⟩
                        · exact (.cons h1 (.cons h2 (.cons h3 (.cons ⟨hprd,eq17.symm,hed,fun _ => one17.symm⟩ (.cons ⟨hpre,eq23.symm,hee,fun _ => one23.symm⟩ (.cons ⟨hprf,eq29.symm,hef,fun _ => one29.symm⟩ (.cons ⟨hprg,eq31.symm,heg,by simp⟩ .nil)))))))
                        · change ys.length = 5
                          omega
