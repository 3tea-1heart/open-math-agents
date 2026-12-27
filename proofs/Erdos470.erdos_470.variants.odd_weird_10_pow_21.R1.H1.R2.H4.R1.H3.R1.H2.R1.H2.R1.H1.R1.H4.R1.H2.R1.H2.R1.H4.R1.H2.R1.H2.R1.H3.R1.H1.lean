import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

-- Credit: @para1lel
-- Source: https://arxiv.org/abs/2207.12906 (background on the parent bound)

/-! Use the assumptions when 11 is absent and when it occurs once and
the next prime is 17 or 19. For the remaining three cases control extra
powers and individual primes by Bernoulli bounds.

With repeated 11 or with 11 followed by 13, a cover of multiples of
14 or of 42 suffices. When every prime after 11 is at least 23 use
the core 11319. A divisor mask and a quotient carry cover multiples of
six apart from indices 1, 5, 26. The even index is impossible and the
two odd gaps are excluded by checking residues of products. -/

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

namespace Case11

private lemma coprime {p : ℕ} (hp : p.Prime) (hl : 13 ≤ p) : ¬p ∣ 124509 := by
  intro hd
  rw [show (124509:ℕ) = 3*7^3*11^2 by decide] at hd
  rcases hp.dvd_mul.mp hd with hd|h
  · rcases hp.dvd_mul.mp hd with hd|h
    · have := Nat.le_of_dvd (by decide : 0 < 3) hd
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 7) (hp.dvd_of_dvd_pow h)
      omega
  · have := Nat.le_of_dvd (by decide : 0 < 11) (hp.dvd_of_dvd_pow h)
    omega

private def covers (d c : ℕ) :=
  ∀ k : ℕ, 1 ≤ k → k ≤ c → ∃ s ⊆ d.properDivisors, ∑ x ∈ s, x = 14*k

private lemma core : covers 124509 900 := by
  intro k hk hk'
  let L : List ℕ := [1,3,7,11,21,33,49,77,121,147,231,343,363,539,847,1029,1617,2541,3773,5929]
  have hbit : (sums L).testBit (14*k) = true := by
    by_cases low : k < 10
    · have h : ∀ t ∈ Icc 1 9, (sums L).testBit (14*t) = true := by unfold L; decide +kernel
      exact h k (mem_Icc.mpr ⟨hk,by omega⟩)
    have h : ((sums L ||| (2^140-1)) &&& (2^12601-1)) = 2^12601-1 := by
      unfold L
      decide +kernel
    have hbit := congrArg (fun n : ℕ => n.testBit (14*k)) h
    have hu : 14*k < 12601 := by omega
    have hl : ¬14*k < 140 := by omega
    simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
      decide_eq_true hu,decide_eq_false hl,Bool.or_false,Bool.and_true] at hbit
    exact hbit
  obtain ⟨s,hs,he⟩ := realize L (by unfold L;decide) _ hbit
  have hdiv : ∀ x ∈ L.toFinset, x ∣ 124509 ∧ x < 124509 := by unfold L; decide +kernel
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
      hu',← Finset.mul_sum,hv',mul_left_comm p 14]
    omega

private lemma grow_rest (A C : ℕ) (hC : 11700 ≤ C) (hbase : covers A C) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 13 ≤ p ∧ p ≤ 193 ∧ ¬p ∣ A) :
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

private lemma grow_all (s : Finset ℕ) (hc : s.card = 9)
    (hn : 124509*(∏ p ∈ s, p) < 10^21)
    (hs : ∀ p ∈ s, p.Prime ∧ 13 ≤ p ∧ p ≤ 193 ∧ ¬p ∣ 124509) :
    covers (124509*(∏ p ∈ s, p)) (900*(∏ p ∈ s, p)) := by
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
    (hsize : q * (∏ p ∈ s, p) ≤ 8031547920230666)
    (hdef : A * (∏ p ∈ s, (p+1)) < B * (∏ p ∈ s, p)) :
    q * (b+1)^((b+1)*s.card) * A^(b+1) < 8031547920230666 * b^(b*s.card) * B^(b+1) := by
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

private lemma sum_full : (∑ i ∈ (124509:ℕ).divisors, i) = 212800 := by
  rw [show (124509:ℕ) = 3*343*121 by decide,
    (by decide : Nat.Coprime (3*343) 121).sum_divisors_mul,
    (by decide : Nat.Coprime 3 343).sum_divisors_mul]
  decide +kernel

private lemma sum_short : (∑ i ∈ (11319:ℕ).divisors, i) = 19200 := by
  rw [show (11319:ℕ) = 3*343*11 by decide,
    (by decide : Nat.Coprime (3*343) 11).sum_divisors_mul,
    (by decide : Nat.Coprime 3 343).sum_divisors_mul]
  decide +kernel

private lemma deficit (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 13 ≤ p)
    (hdef : (124509 * ∏ p ∈ s, p).Deficient) :
    212800 * (∏ p ∈ s, (p+1)) < 249018 * (∏ p ∈ s, p) := by
  have hcop : Nat.Coprime 124509 (∏ p ∈ s, p) :=
    Nat.Coprime.prod_right fun p hp =>
      ((hs p hp).1.coprime_iff_not_dvd.mpr (coprime (hs p hp).1 (hs p hp).2)).symm
  rw [← sum_full,← tail_sum s (fun p hp => (hs p hp).1),← hcop.sum_divisors_mul,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hdef
  omega

private lemma no_spare (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 13 ≤ p) (hc : s.card = 9)
    (r : ℕ) (hr : 11 ≤ r)
    (hn : 124509*(r * ∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (124509*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  let P := ∏ p ∈ s, p
  have hP : 0 < P := prod_pos fun p hp => (hs p hp).1.pos
  have hlt : P < r*P := by
    have := Nat.mul_le_mul_right P hr
    omega
  have hdef := hd (124509*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left _ _),Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune s (fun p hp => (hs p hp).1) 57 212800 249018 r (by decide)
    (by omega) (by omega) (deficit s hs hdef)
  rw [hc] at h
  have c : 8031547920230666 * 57^(57*9) * 249018^(57+1) ≤
      (11:ℕ) * (57+1)^((57+1)*9) * 212800^(57+1) := by decide +kernel
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)))

private lemma bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 13 ≤ p) (hc : s.card = 9)
    (hn : 124509*(∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (124509*(∏ p ∈ s, p)).properDivisors, d.Deficient)
    (p : ℕ) (hp : p ∈ s) : p ≤ 193 := by
  let t := s.erase p
  let P := ∏ x ∈ t, x
  have ht : ∀ x ∈ t, x.Prime ∧ 13 ≤ x := fun x hx => hs x (mem_of_mem_erase hx)
  have hP : 0 < P := prod_pos fun x hx => (ht x hx).1.pos
  have heq : p*P = ∏ x ∈ s, x := mul_prod_erase _ (fun x => x) hp
  have hlt : P < ∏ x ∈ s, x := by
    rw [← heq]
    have := Nat.mul_le_mul_right P (hs p hp).2
    omega
  have hdef := hd (124509*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (by rw [← heq];exact Nat.dvd_mul_left _ _),
      Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune t (fun x hx => (ht x hx).1) 50 212800 249018 p (by decide)
    (hs p hp).1.pos (show p*P ≤ _ by omega) (deficit t ht hdef)
  rw [show t.card = 8 by unfold t;rw [card_erase_of_mem hp,hc]] at h
  have c : 8031547920230666 * 50^(50*8) * 249018^(50+1) ≤
      (194:ℕ) * (50+1)^((50+1)*8) * 212800^(50+1) := by decide +kernel
  by_contra! hlt'
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlt')))

private lemma finish (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 13 ≤ p)
    (hc : s.card = 9) (r : ℕ) (hr : 0 < r) (hge : r = 1 ∨ 11 ≤ r)
    (hn : 124509*(r * ∏ p ∈ s, p) < 10^21)
    (hw : (124509*(r * ∏ p ∈ s, p)).Weird)
    (hd : ∀ d ∈ (124509*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  rcases hge with rfl|h19
  case inr => exact no_spare s hs hc r h19 hn hd
  rw [one_mul] at hn hw hd
  obtain ⟨ha,hnot⟩ := hw
  let P := ∏ p ∈ s, p
  let D := ∏ p ∈ s, (p+1)
  have hb := bound s hs hc hn hd
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => (hs p hp).1
  have hcop : Nat.Coprime 124509 P :=
    Nat.Coprime.prod_right fun p hp =>
      ((hpr p hp).coprime_iff_not_dvd.mpr (coprime (hpr p hp) (hs p hp).2)).symm
  have hP : 13 ≤ P := by
    have h : (∏ _p ∈ s, 13) ≤ P :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).2)
    rw [prod_const,hc] at h
    omega
  have heq : (∑ i ∈ (124509*P).properDivisors, i) + 124509*P = 212800*D := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self,hcop.sum_divisors_mul,sum_full]
    exact congrArg (212800*·) (tail_sum s hpr)
  unfold Nat.Abundant at ha
  change 124509*P < (∑ i ∈ (124509*P).properDivisors, i) at ha
  let E := 212800*D - 249018*P
  have hlow : 249018*P < 212800*D := by omega
  have hsmall : 1 ≤ E/14 := by unfold E;omega
  have hshort : 19200*D < 22638*P := by
    have hcp : Nat.Coprime 11319 P := hcop.of_dvd_left (by decide)
    have hdef := hd (11319*P) (Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right (by decide) P,by change 11319*P < 124509*P; omega⟩)
    unfold Nat.Deficient at hdef
    unfold D
    rw [← tail_sum s hpr,← sum_short,← hcp.sum_divisors_mul,
      Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hbig : E/14 ≤ 900*P := by unfold E;omega
  obtain ⟨u,hu,hue⟩ := grow_all s hc hn (fun p hp =>
    ⟨hpr p hp,(hs p hp).2,hb p hp,coprime (hpr p hp) (hs p hp).2⟩) (E/14) hsmall hbig
  change u ⊆ (124509*P).properDivisors at hu
  apply hnot
  refine ⟨show 0 < 124509*P by omega,(124509*P).properDivisors \ u,sdiff_subset,?_⟩
  have hsum := sum_sdiff (f:=fun x => x) hu
  unfold E at hue
  omega

private lemma box : 
  let fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
  let closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closed ([(3,1,true),(7,3,true),(11,2,false)],13,9) := by
  intro fitsBox closed xs ys hbox _ n hn hw hd
  obtain ⟨hx,hy,hc⟩ := hbox
  cases hx with
  | cons h1 tail =>
    cases tail with
    | cons h2 tail =>
      cases tail with
      | cons h3 tail =>
        cases tail
        rename_i a b c hpair
        obtain ⟨s,hs,hp,k,hk,hsk,hy'⟩ := decomp ys 13 hy
        let r := 11^(c.2-2)*k
        have hr : 0 < r := Nat.mul_pos (pow_pos (by decide) _) hk
        have hge : r = 1 ∨ 11 ≤ r := by
          by_cases h : c.2 = 2
          · unfold r
            rw [h,Nat.sub_self,pow_zero,one_mul]
            exact hsk.imp_right fun h => by omega
          have he : 2 ≤ c.2 := h3.2.2.1
          right
          exact le_trans (show 11 ≤ 11^(c.2-2) by
            simpa using Nat.pow_le_pow_right (by decide : 0 < 11) (by omega : 1 ≤ c.2-2))
              (Nat.le_mul_of_pos_right _ hk)
        have eq : n = 124509 * (r * ∏ p ∈ s, p) := by
          unfold n r
          simp only [List.cons_append,List.nil_append,List.map_cons,List.prod_cons,hy']
          rw [← h1.2.1,← h1.2.2.2 rfl,
            ← h2.2.1,← h2.2.2.2 rfl,
            ← h3.2.1]
          rw [show 11^c.2 = 11^(c.2-2)*11^2 by rw [← pow_add,Nat.sub_add_cancel h3.2.2.1]]
          ring
        rw [eq] at hn hw hd
        exact finish s hp (hs.trans hc) r hr hge hn hw hd

end Case11

namespace Case13

private lemma coprime {p : ℕ} (hp : p.Prime) (hl : 15 ≤ p) : ¬p ∣ 147147 := by
  intro hd
  rw [show (147147:ℕ) = 3*7^3*11*13 by decide] at hd
  rcases hp.dvd_mul.mp hd with hd|h
  · rcases hp.dvd_mul.mp hd with hd|h
    · rcases hp.dvd_mul.mp hd with hd|h
      · have := Nat.le_of_dvd (by decide : 0 < 3) hd
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 7) (hp.dvd_of_dvd_pow h)
        omega
    · have := Nat.le_of_dvd (by decide : 0 < 11) h
      omega
  · have := Nat.le_of_dvd (by decide : 0 < 13) h
    omega

private def covers (d c : ℕ) :=
  ∀ k : ℕ, 1 ≤ k → k ≤ c → ∃ s ⊆ d.properDivisors, ∑ x ∈ s, x = 42*k

private lemma core : covers 147147 900 := by
  intro k hk hk'
  let L : List ℕ := [1,3,7,11,13,21,33,39,49,77,91,143,147,231,273,343,429,539,637,1001,1029,1617,1911,3003,3773,4459,7007,11319]
  have h : ((sums L ||| (2^42-1)) &&& (2^37801-1)) = 2^37801-1 := by
    unfold L
    decide +kernel
  have hbit := congrArg (fun n : ℕ => n.testBit (42*k)) h
  have hu : 42*k < 37801 := by omega
  have hl : ¬42*k < 42 := by omega
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
    decide_eq_true hu,decide_eq_false hl,Bool.or_false,Bool.and_true] at hbit
  obtain ⟨s,hs,he⟩ := realize L (by unfold L;decide) _ hbit
  have hdiv : ∀ x ∈ L.toFinset, x ∣ 147147 ∧ x < 147147 := by unfold L; decide +kernel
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

private lemma grow_rest (A C : ℕ) (hC : 13500 ≤ C) (hbase : covers A C) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 15 ≤ p ∧ p ≤ 434 ∧ ¬p ∣ A) :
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

private lemma grow_all (s : Finset ℕ) (hc : s.card = 8)
    (hn : 147147*(∏ p ∈ s, p) < 10^21)
    (hs : ∀ p ∈ s, p.Prime ∧ 15 ≤ p ∧ p ≤ 434 ∧ ¬p ∣ 147147) :
    covers (147147*(∏ p ∈ s, p)) (900*(∏ p ∈ s, p)) := by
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
    (hsize : q * (∏ p ∈ s, p) ≤ 6795925163272102)
    (hdef : A * (∏ p ∈ s, (p+1)) < B * (∏ p ∈ s, p)) :
    q * (b+1)^((b+1)*s.card) * A^(b+1) < 6795925163272102 * b^(b*s.card) * B^(b+1) := by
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

private lemma sum_full : (∑ i ∈ (147147:ℕ).divisors, i) = 268800 := by
  rw [show (147147:ℕ) = 3*343*11*13 by decide,
    (by decide : Nat.Coprime (3*343*11) 13).sum_divisors_mul,
    (by decide : Nat.Coprime (3*343) 11).sum_divisors_mul,
    (by decide : Nat.Coprime 3 343).sum_divisors_mul]
  decide +kernel

private lemma sum_short : (∑ i ∈ (11319:ℕ).divisors, i) = 19200 := by
  rw [show (11319:ℕ) = 3*343*11 by decide,
    (by decide : Nat.Coprime (3*343) 11).sum_divisors_mul,
    (by decide : Nat.Coprime 3 343).sum_divisors_mul]
  decide +kernel

private lemma deficit (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 15 ≤ p)
    (hdef : (147147 * ∏ p ∈ s, p).Deficient) :
    268800 * (∏ p ∈ s, (p+1)) < 294294 * (∏ p ∈ s, p) := by
  have hcop : Nat.Coprime 147147 (∏ p ∈ s, p) :=
    Nat.Coprime.prod_right fun p hp =>
      ((hs p hp).1.coprime_iff_not_dvd.mpr (coprime (hs p hp).1 (hs p hp).2)).symm
  rw [← sum_full,← tail_sum s (fun p hp => (hs p hp).1),← hcop.sum_divisors_mul,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hdef
  omega

private lemma no_spare (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 15 ≤ p) (hc : s.card = 8)
    (r : ℕ) (hr : 13 ≤ r)
    (hn : 147147*(r * ∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (147147*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  let P := ∏ p ∈ s, p
  have hP : 0 < P := prod_pos fun p hp => (hs p hp).1.pos
  have hlt : P < r*P := by
    have := Nat.mul_le_mul_right P hr
    omega
  have hdef := hd (147147*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left _ _),Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune s (fun p hp => (hs p hp).1) 88 268800 294294 r (by decide)
    (by omega) (by omega) (deficit s hs hdef)
  rw [hc] at h
  have c : 6795925163272102 * 88^(88*8) * 294294^(88+1) ≤
      (13:ℕ) * (88+1)^((88+1)*8) * 268800^(88+1) := by decide +kernel
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)))

private lemma bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 15 ≤ p) (hc : s.card = 8)
    (hn : 147147*(∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (147147*(∏ p ∈ s, p)).properDivisors, d.Deficient)
    (p : ℕ) (hp : p ∈ s) : p ≤ 434 := by
  let t := s.erase p
  let P := ∏ x ∈ t, x
  have ht : ∀ x ∈ t, x.Prime ∧ 15 ≤ x := fun x hx => hs x (mem_of_mem_erase hx)
  have hP : 0 < P := prod_pos fun x hx => (ht x hx).1.pos
  have heq : p*P = ∏ x ∈ s, x := mul_prod_erase _ (fun x => x) hp
  have hlt : P < ∏ x ∈ s, x := by
    rw [← heq]
    have := Nat.mul_le_mul_right P (hs p hp).2
    omega
  have hdef := hd (147147*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (by rw [← heq];exact Nat.dvd_mul_left _ _),
      Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune t (fun x hx => (ht x hx).1) 77 268800 294294 p (by decide)
    (hs p hp).1.pos (show p*P ≤ _ by omega) (deficit t ht hdef)
  rw [show t.card = 7 by unfold t;rw [card_erase_of_mem hp,hc]] at h
  have c : 6795925163272102 * 77^(77*7) * 294294^(77+1) ≤
      (435:ℕ) * (77+1)^((77+1)*7) * 268800^(77+1) := by decide +kernel
  by_contra! hlt'
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlt')))

private lemma finish (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 15 ≤ p)
    (hc : s.card = 8) (r : ℕ) (hr : 0 < r) (hge : r = 1 ∨ 13 ≤ r)
    (hn : 147147*(r * ∏ p ∈ s, p) < 10^21)
    (hw : (147147*(r * ∏ p ∈ s, p)).Weird)
    (hd : ∀ d ∈ (147147*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  rcases hge with rfl|h19
  case inr => exact no_spare s hs hc r h19 hn hd
  rw [one_mul] at hn hw hd
  obtain ⟨ha,hnot⟩ := hw
  let P := ∏ p ∈ s, p
  let D := ∏ p ∈ s, (p+1)
  have hb := bound s hs hc hn hd
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => (hs p hp).1
  have hcop : Nat.Coprime 147147 P :=
    Nat.Coprime.prod_right fun p hp =>
      ((hpr p hp).coprime_iff_not_dvd.mpr (coprime (hpr p hp) (hs p hp).2)).symm
  have hP : 15 ≤ P := by
    have h : (∏ _p ∈ s, 15) ≤ P :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).2)
    rw [prod_const,hc] at h
    omega
  have heq : (∑ i ∈ (147147*P).properDivisors, i) + 147147*P = 268800*D := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self,hcop.sum_divisors_mul,sum_full]
    exact congrArg (268800*·) (tail_sum s hpr)
  unfold Nat.Abundant at ha
  change 147147*P < (∑ i ∈ (147147*P).properDivisors, i) at ha
  let E := 268800*D - 294294*P
  have hlow : 294294*P < 268800*D := by omega
  have hsmall : 1 ≤ E/42 := by unfold E;omega
  have hshort : 19200*D < 22638*P := by
    have hcp : Nat.Coprime 11319 P := hcop.of_dvd_left (by decide)
    have hdef := hd (11319*P) (Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right (by decide) P,by change 11319*P < 147147*P; omega⟩)
    unfold Nat.Deficient at hdef
    unfold D
    rw [← tail_sum s hpr,← sum_short,← hcp.sum_divisors_mul,
      Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hbig : E/42 ≤ 900*P := by unfold E;omega
  obtain ⟨u,hu,hue⟩ := grow_all s hc hn (fun p hp =>
    ⟨hpr p hp,(hs p hp).2,hb p hp,coprime (hpr p hp) (hs p hp).2⟩) (E/42) hsmall hbig
  change u ⊆ (147147*P).properDivisors at hu
  apply hnot
  refine ⟨show 0 < 147147*P by omega,(147147*P).properDivisors \ u,sdiff_subset,?_⟩
  have hsum := sum_sdiff (f:=fun x => x) hu
  unfold E at hue
  omega

private lemma box : 
  let fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
  let closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closed ([(3,1,true),(7,3,true),(11,1,true),(13,1,false)],15,8) := by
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
          cases tail
          rename_i a b c d hpair
          obtain ⟨s,hs,hp,k,hk,hsk,hy'⟩ := decomp ys 15 hy
          let r := 13^(d.2-1)*k
          have hr : 0 < r := Nat.mul_pos (pow_pos (by decide) _) hk
          have hge : r = 1 ∨ 13 ≤ r := by
            by_cases h : d.2 = 1
            · unfold r
              rw [h,Nat.sub_self,pow_zero,one_mul]
              exact hsk.imp_right fun h => by omega
            have he : 1 ≤ d.2 := h4.2.2.1
            right
            exact le_trans (show 13 ≤ 13^(d.2-1) by
              simpa using Nat.pow_le_pow_right (by decide : 0 < 13) (by omega : 1 ≤ d.2-1))
                (Nat.le_mul_of_pos_right _ hk)
          have eq : n = 147147 * (r * ∏ p ∈ s, p) := by
            unfold n r
            simp only [List.cons_append,List.nil_append,List.map_cons,List.prod_cons,hy']
            rw [← h1.2.1,← h1.2.2.2 rfl,
              ← h2.2.1,← h2.2.2.2 rfl,
              ← h3.2.1,← h3.2.2.2 rfl,
              ← h4.2.1]
            rw [show 13^d.2 = 13^(d.2-1)*13^1 by rw [← pow_add,Nat.sub_add_cancel h4.2.2.1]]
            ring
          rw [eq] at hn hw hd
          exact finish s hp (hs.trans hc) r hr hge hn hw hd

end Case13

namespace Case23

private lemma coprime {p : ℕ} (hp : p.Prime) (hl : 23 ≤ p) : ¬p ∣ 11319 := by
  intro hd
  rw [show (11319:ℕ) = 3*7^3*11 by decide] at hd
  rcases hp.dvd_mul.mp hd with hd|h
  · rcases hp.dvd_mul.mp hd with hd|h
    · have := Nat.le_of_dvd (by decide : 0 < 3) hd
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 7) (hp.dvd_of_dvd_pow h)
      omega
  · have := Nat.le_of_dvd (by decide : 0 < 11) h
    omega

private abbrev Good (x : ℕ) :=
  x ≠ 1 ∧ x ≠ 5 ∧ x ≠ 26

private def covers (d c : ℕ) :=
  ∀ k : ℕ, Good k → k ≤ c → ∃ s ⊆ d.properDivisors, ∑ x ∈ s, x = 6*k

private lemma core : covers 11319 900 := by
  intro k hk hk'
  let L : List ℕ := [1,3,7,11,21,33,49,77,147,231,343,539,1029,1617,3773]
  have h : ∀ t ∈ range 901, Good t → (sums L).testBit (6*t) = true := by
    unfold L Good
    decide +kernel
  obtain ⟨s,hs,he⟩ := realize L (by unfold L;decide) _ (h k (mem_range.mpr (by omega)) hk)
  have hdiv : ∀ x ∈ L.toFinset, x ∣ 11319 ∧ x < 11319 := by unfold L; decide +kernel
  exact ⟨s,fun x hx => Nat.mem_properDivisors.mpr (hdiv x (hs hx)),he⟩

private lemma carry (q : ℕ) : ∃ i ∈ range 3, i ≤ q ∧ Good (q-i) := by
  by_cases small : q < 27
  · have test : ∀ k ∈ range 27, ∃ i ∈ range 3, i ≤ k ∧ Good (k-i) := by
      unfold Good
      decide +kernel
    exact test q (mem_range.mpr small)
  exact ⟨0,by decide,by omega,by unfold Good;omega⟩

private lemma grow (d c p : ℕ) (hp : 0 < p) (hne : ¬p ∣ d)
    (hcap : 3*p+27 ≤ c) (hc : covers d c) :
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
  let q := (k-27)/p
  let r := (k-27)%p
  have hr : r < p := Nat.mod_lt _ hp
  have he : r+p*q = k-27 := Nat.mod_add_div _ _
  have hq : q ≤ c := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_comm p c]
    omega
  obtain ⟨i,hi,hiq,hg⟩ := carry q
  have hpq := Nat.mul_le_mul_left p hiq
  have hi2 := Nat.mul_le_mul_left p (show i ≤ 2 by have := mem_range.mp hi;omega)
  obtain ⟨u,hu,hu'⟩ := hc (r+27+p*i) (by unfold Good;omega) (by omega)
  obtain ⟨v,hv,hv'⟩ := hc (q-i) hg (by omega)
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
      hu',← Finset.mul_sum,hv',mul_left_comm p 6,Nat.mul_sub p q]
    omega

private lemma grow_rest (A C : ℕ) (hC : 20700 ≤ C) (hbase : covers A C) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 23 ≤ p ∧ p ≤ 3100 ∧ ¬p ∣ A) :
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

private lemma grow_all (s : Finset ℕ) (hc : s.card = 9)
    (hn : 11319*(∏ p ∈ s, p) < 10^21)
    (hs : ∀ p ∈ s, p.Prime ∧ 23 ≤ p ∧ p ≤ 3100 ∧ ¬p ∣ 11319) :
    covers (11319*(∏ p ∈ s, p)) (900*(∏ p ∈ s, p)) := by
  let p := s.min' (card_pos.mp (by omega))
  have hps : p ∈ s := s.min'_mem _
  obtain ⟨hp,hlo,_,hnd⟩ := hs p hps
  have hcap : 3*p+27 ≤ 900 := by
    by_contra! h
    have hprod : (∏ _x ∈ s, 150) ≤ ∏ x ∈ s, x :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun x hx =>
        le_trans (by omega : 150 ≤ p) (s.min'_le x hx))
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

private def blocked (A B q t : ℕ) : Bool :=
  if ¬ A.gcd B ∣ t then true else if A.gcd B ≠ 1 then false else
    let z := ((-B.gcdA A * (t:ℤ)) % (A:ℤ)).toNat
    decide (A ∣ B*z+t ∧ 88347027122537326 < q*(z%A))

private lemma admissible (A B q D P t : ℕ) (hk : q*P ≤ 88347027122537326)
    (he : A*D = B*P+t) : blocked A B q t = false := by
  have hd : A ∣ B*P+t := ⟨D,he.symm⟩
  have hdt : A.gcd B ∣ t :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right A B) _)).mp
      ((Nat.gcd_dvd_left A B).trans hd)
  rw [blocked,if_neg (not_not.mpr hdt)]
  by_cases hcp : A.gcd B = 1
  case neg => rw [if_pos hcp]
  rw [if_neg (not_not.mpr hcp),decide_eq_false_iff_not]
  let z := ((-B.gcdA A * (t:ℤ)) % (A:ℤ)).toNat
  rintro ⟨hz,ht⟩
  have hz' : B*z + t ≡ B*P + t [MOD A] :=
    (Nat.modEq_zero_iff_dvd.mpr hz).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
  have hm : z%A = P%A := Nat.ModEq.cancel_left_of_coprime hcp (Nat.ModEq.add_right_cancel' _ hz')
  change 88347027122537326 < q*(z%A) at ht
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
    decide (3200*h ≠ 3773*q + 1 ∧ 3200*h ≠ 3773*q + 5)
  | m+1, l, q, h =>
    if (blocked (3200*h*2^(m+1)) (3773*q) q 1 ∧ blocked (3200*h*2^(m+1)) (3773*q) q 5) ∨ 88347027122537326 < q ∨ 3774*q ≤ 3200*h then true
    else if 0 < m ∧ 88347027122537326 * 123^(123*(m+1)) * (3774*q)^124 ≤
        q * 124^(124*(m+1)) * (3200*h)^124 then true
    else
      let lo := max l (3200*h / (3774*q - 3200*h) + 1)
      let hi := if 3200*h < 3773*q then min 3100 (3773*q*(m+1)/(3773*q - 3200*h)) else 3100
      let first := lo + (lo+1)%2
      let last := if m = 1 then min hi (Nat.sqrt (88347027122537326/q)) else hi
      (List.range' first ((last+2-first)/2) 2).all fun p =>
        if q*p^(m+1) ≤ 88347027122537326 ∧
            ((p ≤ 97 ∧ p.Prime) ∨ p.Coprime (Nat.factorial 97))
        then closes m (p+1) (q*p) (h*(p+1))
        else true

private lemma prune (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (b A B q : ℕ)
    (hb : 0 < b) (hq : 0 < q)
    (hsize : q * (∏ p ∈ s, p) ≤ 88347027122537326)
    (hdef : A * (∏ p ∈ s, (p+1)) < B * (∏ p ∈ s, p)) :
    q * (b+1)^((b+1)*s.card) * A^(b+1) < 88347027122537326 * b^(b*s.card) * B^(b+1) := by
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
    (ha : 3773*q*(∏ x ∈ s, x) < 3200*h*(∏ x ∈ s, (x+1))) (hcap : p ≤ 3100) :
    p ≤ if 3200*h < 3773*q then min 3100 (3773*q*s.card/(3773*q-3200*h)) else 3100 := by
  split
  · rename_i ht
    apply le_min hcap
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 3773*q-3200*h)).mpr
    let D := ∏ y ∈ s, (y+1)
    let P := ∏ y ∈ s, y
    have hb : 3773*q*(p*D) ≤ 3773*q*(p*P+s.card*D) := Nat.mul_le_mul_left _ (tail_control s p hl)
    have he : p * (3773*q-3200*h) + p * (3200*h) = p * (3773*q) := by
      rw [← Nat.mul_add,Nat.sub_add_cancel ht.le]
    have hltd : p*(3773*q*P) < p*(3200*h*D) := Nat.mul_lt_mul_of_pos_left ha hp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < D from prod_pos fun _ _ => Nat.succ_pos _)
    have hz := congrArg (· * D) he
    nlinarith only [hb,hltd,hz]
  · exact hcap

private lemma search (m : ℕ) (q h l : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ l ≤ p ∧ p ≤ 3100)
    (hc : s.card = m) (hl5 : 5 ≤ l) (hq : 0 < q)
    (hk : q * (∏ p ∈ s, p) ≤ 88347027122537326)
    (ha : 3773*q*(∏ x ∈ s, x) < 3200*h*(∏ x ∈ s, (x+1)))
    (hd : 3200*h*(∏ x ∈ s, (x+1)) < 3774*q*(∏ x ∈ s, x))
    (he : 3200*h*(∏ x ∈ s, (x+1)) = 3773*q*(∏ x ∈ s, x) + 1 ∨
          3200*h*(∏ x ∈ s, (x+1)) = 3773*q*(∏ x ∈ s, x) + 5)
    (ht : closes m l q h = true) :
    False := by
  induction m generalizing q h l s with
  | zero =>
    have heq := card_eq_zero.mp hc
    rw [closes,decide_eq_true_eq] at ht
    subst s
    simp only [prod_empty,mul_one] at hk ha hd he
    omega
  | succ m ih =>
    let p := s.min' (card_pos.mp (by omega))
    have hps : p ∈ s := s.min'_mem _
    have hl : ∀ r ∈ s, p ≤ r := fun r hr => s.min'_le r hr
    obtain ⟨hp,hpl,hpu⟩ := hs p hps
    have hpr : ∀ x ∈ s, x.Prime := fun x hx => (hs x hx).1
    have hqp := prune s hpr 123 (3200*h) (3774*q) q (by decide) hq hk hd
    rw [hc] at hqp
    let t := s.erase p
    let P := ∏ x ∈ t, x
    let D := ∏ x ∈ t, (x+1)
    have ep : (∏ x ∈ s, x) = p*P := (mul_prod_erase s (fun x => x) hps).symm
    have ed : (∏ x ∈ s, (x+1)) = (p+1)*D := (mul_prod_erase s (fun x => x+1) hps).symm
    have hP : 0 < P := prod_pos fun x hx => (hpr x (mem_erase.mp hx).2).pos
    have hPD : P ≤ D := prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.le_succ _
    have hsmall : 3200*h*(p+1) < 3774*q*p := by
      apply Nat.lt_of_mul_lt_mul_right (a:=P)
      rw [ed,ep,← mul_assoc,← mul_assoc] at hd
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hPD) hd
    have hsep : 3200*h < 3774*q := by
      apply Nat.lt_of_mul_lt_mul_right (a:=p)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ p)) hsmall
    have hlo : max l (3200*h / (3774*q - 3200*h) + 1) ≤ p := by
      apply max_le hpl
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 3774*q - 3200*h)).mpr
      rw [Nat.mul_sub, Nat.lt_sub_iff_add_lt]
      nlinarith only [hsmall]
    have hhi := upper s p q h hp.pos hl ha hpu
    rw [hc] at hhi
    have hkq : q * p^(m+1) ≤ 88347027122537326 := by
      have hpw : (∏ _x ∈ s, p) ≤ ∏ x ∈ s, x :=
        prod_le_prod (fun _ _ => Nat.zero_le _) hl
      rw [prod_const,hc] at hpw
      exact (Nat.mul_le_mul_left q hpw).trans hk
    have hq' : q ≤ 88347027122537326 :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)) hkq
    obtain ⟨D',hD'⟩ := even_prod s (fun x hx => ⟨hpr x hx,hl5.trans (hs x hx).2.1⟩)
    rw [hc] at hD'
    have he' := he
    rw [hD',← mul_assoc] at he'
    have hblock : ¬ (blocked (3200*h*2^(m+1)) (3773*q) q 1 ∧ blocked (3200*h*2^(m+1)) (3773*q) q 5) := by
      rintro ⟨h₁,h₅⟩
      rcases he' with he₁|he₅
      · rw [admissible _ _ _ _ _ _ hk he₁] at h₁
        contradiction
      rw [admissible _ _ _ _ _ _ hk he₅] at h₅
      contradiction
    rw [closes,if_neg (not_or.mpr ⟨hblock,not_or.mpr ⟨not_lt.mpr hq',not_le.mpr hsep⟩⟩),
      if_neg (fun h => hqp.not_ge h.2)] at ht
    have hit := List.all_eq_true.mp ht p
    have htest : (p ≤ 97 ∧ p.Prime) ∨ p.Coprime (Nat.factorial 97) := by
      by_cases hu : p ≤ 97
      · exact Or.inl ⟨hu,hp⟩
      exact Or.inr (hp.coprime_iff_not_dvd.mpr (fun hf => hu (hp.dvd_factorial.mp hf)))
    let lo := max l (3200*h / (3774*q - 3200*h) + 1)
    have hod := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hh : m = 1 → p ≤ Nat.sqrt (88347027122537326 / q) := by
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

private lemma sum_full : (∑ i ∈ (11319:ℕ).divisors, i) = 19200 := by
  rw [show (11319:ℕ) = 3*343*11 by decide,
    (by decide : Nat.Coprime (3*343) 11).sum_divisors_mul,
    (by decide : Nat.Coprime 3 343).sum_divisors_mul]
  decide +kernel

private lemma sum_short : (∑ i ∈ (1029:ℕ).divisors, i) = 1600 := by
  rw [show (1029:ℕ) = 3*343 by decide,
    (by decide : Nat.Coprime 3 343).sum_divisors_mul]
  decide +kernel

private lemma deficit (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 23 ≤ p)
    (hdef : (11319 * ∏ p ∈ s, p).Deficient) :
    19200 * (∏ p ∈ s, (p+1)) < 22638 * (∏ p ∈ s, p) := by
  have hcop : Nat.Coprime 11319 (∏ p ∈ s, p) :=
    Nat.Coprime.prod_right fun p hp =>
      ((hs p hp).1.coprime_iff_not_dvd.mpr (coprime (hs p hp).1 (hs p hp).2)).symm
  rw [← sum_full,← tail_sum s (fun p hp => (hs p hp).1),← hcop.sum_divisors_mul,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hdef
  omega

private lemma no_spare (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 23 ≤ p) (hc : s.card = 9)
    (r : ℕ) (hr : 23 ≤ r)
    (hn : 11319*(r * ∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (11319*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  let P := ∏ p ∈ s, p
  have hP : 0 < P := prod_pos fun p hp => (hs p hp).1.pos
  have hlt : P < r*P := by
    have := Nat.mul_le_mul_right P hr
    omega
  have hdef := hd (11319*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left _ _),Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune s (fun p hp => (hs p hp).1) 54 19200 22638 r (by decide)
    (by omega) (by omega) (deficit s hs hdef)
  rw [hc] at h
  have c : 88347027122537326 * 54^(54*9) * 22638^(54+1) ≤
      (23:ℕ) * (54+1)^((54+1)*9) * 19200^(54+1) := by decide +kernel
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)))

private lemma bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 23 ≤ p) (hc : s.card = 9)
    (hn : 11319*(∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (11319*(∏ p ∈ s, p)).properDivisors, d.Deficient)
    (p : ℕ) (hp : p ∈ s) : p ≤ 3100 := by
  let t := s.erase p
  let P := ∏ x ∈ t, x
  have ht : ∀ x ∈ t, x.Prime ∧ 23 ≤ x := fun x hx => hs x (mem_of_mem_erase hx)
  have hP : 0 < P := prod_pos fun x hx => (ht x hx).1.pos
  have heq : p*P = ∏ x ∈ s, x := mul_prod_erase _ (fun x => x) hp
  have hlt : P < ∏ x ∈ s, x := by
    rw [← heq]
    have := Nat.mul_le_mul_right P (hs p hp).2
    omega
  have hdef := hd (11319*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (by rw [← heq];exact Nat.dvd_mul_left _ _),
      Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune t (fun x hx => (ht x hx).1) 48 19200 22638 p (by decide)
    (hs p hp).1.pos (show p*P ≤ _ by omega) (deficit t ht hdef)
  rw [show t.card = 8 by unfold t;rw [card_erase_of_mem hp,hc]] at h
  have c : 88347027122537326 * 48^(48*8) * 22638^(48+1) ≤
      (3101:ℕ) * (48+1)^((48+1)*8) * 19200^(48+1) := by decide +kernel
  by_contra! hlt'
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlt')))

private lemma finite_check : closes 9 23 1 1 = true := by
  rw [closes]
  split
  · rfl
  split
  · rfl
  apply List.all_eq_true.mpr
  intro p hp
  change p ∈ List.range' 23 19 2 at hp
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hp
  interval_cases i <;> decide +kernel

private lemma odd_gap {x y : ℕ} (hx : 2 ∣ x) (hy : ¬ 2 ∣ y)
    (ha : y < x) (he : x-y ≠ 3 ∧ x-y < 6) : x = y+1 ∨ x = y+5 := by omega

private lemma dual_upper {A B P D : ℕ} (h : A*D = B*P+1 ∨ A*D = B*P+5) (hp : 5 < P) :
    A*D < (B+1)*P := by
  rw [Nat.succ_mul]
  omega

private lemma finish (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 23 ≤ p)
    (hc : s.card = 9) (r : ℕ) (hr : 0 < r) (hge : r = 1 ∨ 23 ≤ r)
    (hn : 11319*(r * ∏ p ∈ s, p) < 10^21)
    (hw : (11319*(r * ∏ p ∈ s, p)).Weird)
    (hd : ∀ d ∈ (11319*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  rcases hge with rfl|h19
  case inr => exact no_spare s hs hc r h19 hn hd
  rw [one_mul] at hn hw hd
  obtain ⟨ha,hnot⟩ := hw
  let P := ∏ p ∈ s, p
  let D := ∏ p ∈ s, (p+1)
  have hb := bound s hs hc hn hd
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => (hs p hp).1
  have hcop : Nat.Coprime 11319 P :=
    Nat.Coprime.prod_right fun p hp =>
      ((hpr p hp).coprime_iff_not_dvd.mpr (coprime (hpr p hp) (hs p hp).2)).symm
  have hP : 23 ≤ P := by
    have h : (∏ _p ∈ s, 23) ≤ P :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).2)
    rw [prod_const,hc] at h
    omega
  have heq : (∑ i ∈ (11319*P).properDivisors, i) + 11319*P = 19200*D := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self,hcop.sum_divisors_mul,sum_full]
    exact congrArg (19200*·) (tail_sum s hpr)
  unfold Nat.Abundant at ha
  change 11319*P < (∑ i ∈ (11319*P).properDivisors, i) at ha
  let E := 3200*D - 3773*P
  have hlow : 3773*P < 3200*D := by omega
  have hodd : ¬ 2 ∣ P :=
    Nat.prime_two.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes Nat.prime_two (hpr p hp)).mpr (by have := (hs p hp).2;omega))
  have hsmall : E = 3 ∨ 6 ≤ E := by
    by_contra! bad
    have he : 3200*D = 3773*P + 1 ∨ 3200*D = 3773*P + 5 := by
      refine odd_gap (dvd_mul_of_dvd_left (by decide) _) ?_ hlow bad
      intro h
      exact hodd ((by decide : Nat.Coprime 2 3773).dvd_of_dvd_mul_left h)
    apply search 9 1 1 23 s (fun p hp => ⟨hpr p hp,(hs p hp).2,hb p hp⟩)
      hc (by decide) (by decide) _ hlow _ he finite_check
    · rw [one_mul]
      omega
    · exact dual_upper he (by omega)
  have hshort : 1600*D < 2058*P := by
    have hcp : Nat.Coprime 1029 P := hcop.of_dvd_left (by decide)
    have hdef := hd (1029*P) (Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right (by decide) P,by change 1029*P < 11319*P; omega⟩)
    unfold Nat.Deficient at hdef
    unfold D
    rw [← tail_sum s hpr,← sum_short,← hcp.sum_divisors_mul,
      Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hbig : E ≤ 900*P := by unfold E;omega
  have heo : ¬ 2 ∣ E := by
    intro he
    have hsum : E + 3773*P = 3200*D := Nat.sub_add_cancel hlow.le
    apply hodd
    apply (by decide : Nat.Coprime 2 3773).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_right he).mp
    rw [hsum]
    exact dvd_mul_of_dvd_left (by decide) _
  have good : Good E := by unfold Good;omega
  obtain ⟨u,hu,hue⟩ := grow_all s hc hn (fun p hp =>
    ⟨hpr p hp,(hs p hp).2,hb p hp,coprime (hpr p hp) (hs p hp).2⟩) E good hbig
  change u ⊆ (11319*P).properDivisors at hu
  apply hnot
  refine ⟨show 0 < 11319*P by omega,(11319*P).properDivisors \ u,sdiff_subset,?_⟩
  have hsum := sum_sdiff (f:=fun x => x) hu
  unfold E at hue
  omega

private lemma box : 
  let fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
  let closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closed ([(3,1,true),(7,3,true),(11,1,true)],23,9) := by
  intro fitsBox closed xs ys hbox _ n hn hw hd
  obtain ⟨hx,hy,hc⟩ := hbox
  cases hx with
  | cons h1 tail =>
    cases tail with
    | cons h2 tail =>
      cases tail with
      | cons h3 tail =>
        cases tail
        obtain ⟨s,hs,hp,k,hk,hsk,hy'⟩ := decomp ys 23 hy
        have eq : n = 11319 * (k * ∏ p ∈ s, p) := by
          unfold n
          simp only [List.cons_append,List.nil_append,List.map_cons,List.prod_cons,hy']
          rw [← h1.2.1,← h1.2.2.2 rfl,
            ← h2.2.1,← h2.2.2.2 rfl,
            ← h3.2.1,← h3.2.2.2 rfl]
          ring
        rw [eq] at hn hw hd
        exact finish s hp (hs.trans hc) k hk hsk hn hw hd

end Case23

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1
  intro fitsBox closed h17 h19 h13 xs ys hbox hpair n hn hw hd
  obtain ⟨hx,hy,hc⟩ := hbox
  change ys.length = 10 at hc
  cases hx with
  | cons h1 tail1 =>
    cases tail1 with
    | cons h2 tail2 =>
      cases tail2
      rename_i a b
      cases ys with
      | nil => simp at hc
      | cons c ys =>
        obtain ⟨hloc,hgtc,hprc,hodc,hec,tailc⟩ := hy
        change 9 ≤ c.1 at hloc
        change 0 < c.2 at hec
        rw [List.length_cons] at hc
        by_cases highc : 13 ≤ c.1
        case pos =>
          apply h13 [a,b] (c::ys) _ hpair hn hw hd
          refine ⟨?_, ⟨highc,hgtc,hprc,hodc,hec,tailc⟩, ?_⟩
          · exact (.cons h1 (.cons h2 .nil))
          · change (c::ys).length = 10;rw [List.length_cons];omega
        have altc : c.1 = 11 := by
          have test : ∀ p ∈ Icc 9 12, Nat.Prime p → p = 11 := by decide
          exact test c.1 (mem_Icc.mpr ⟨hloc,by omega⟩) hprc
        have eq11 := altc
        · rw [eq11] at tailc
          by_cases one11 : c.2 = 1
          case neg =>
            apply Case11.box [a,b,c] ys _ hpair hn hw hd
            refine ⟨?_, tailc, ?_⟩
            · exact (.cons h1 (.cons h2 (.cons ⟨hprc,eq11.symm,by change 2 ≤ c.2;omega,by simp⟩ .nil)))
            · change ys.length = 9
              omega
          cases ys with
          | nil => simp at hc
          | cons d ys =>
            obtain ⟨hlod,hgtd,hprd,hodd,hed,taild⟩ := tailc
            change 13 ≤ d.1 at hlod
            change 0 < d.2 at hed
            rw [List.length_cons] at hc
            by_cases highd : 23 ≤ d.1
            case pos =>
              apply Case23.box [a,b,c] (d::ys) _ hpair hn hw hd
              refine ⟨?_, ⟨highd,hgtd,hprd,hodd,hed,taild⟩, ?_⟩
              · exact (.cons h1 (.cons h2 (.cons ⟨hprc,eq11.symm,hec,fun _ => one11.symm⟩ .nil)))
              · change (d::ys).length = 9;rw [List.length_cons];omega
            have altd : d.1 = 13 ∨ d.1 = 17 ∨ d.1 = 19 := by
              have test : ∀ p ∈ Icc 13 22, Nat.Prime p → p = 13 ∨ p = 17 ∨ p = 19 := by decide
              exact test d.1 (mem_Icc.mpr ⟨hlod,by omega⟩) hprd
            rcases altd with eq13|eq17|eq19
            · rw [eq13] at taild
              apply Case13.box [a,b,c,d] ys _ hpair hn hw hd
              refine ⟨?_, taild, ?_⟩
              · exact (.cons h1 (.cons h2 (.cons ⟨hprc,eq11.symm,hec,fun _ => one11.symm⟩ (.cons ⟨hprd,eq13.symm,hed,by simp⟩ .nil))))
              · change ys.length = 8
                omega
            · rw [eq17] at taild
              apply h17 [a,b,c,d] ys _ hpair hn hw hd
              refine ⟨?_, taild, ?_⟩
              · exact (.cons h1 (.cons h2 (.cons ⟨hprc,eq11.symm,hec,fun _ => one11.symm⟩ (.cons ⟨hprd,eq17.symm,hed,by simp⟩ .nil))))
              · change ys.length = 8
                omega
            · rw [eq19] at taild
              apply h19 [a,b,c,d] ys _ hpair hn hw hd
              refine ⟨?_, taild, ?_⟩
              · exact (.cons h1 (.cons h2 (.cons ⟨hprc,eq11.symm,hec,fun _ => one11.symm⟩ (.cons ⟨hprd,eq19.symm,hed,by simp⟩ .nil))))
              · change ys.length = 8
                omega
