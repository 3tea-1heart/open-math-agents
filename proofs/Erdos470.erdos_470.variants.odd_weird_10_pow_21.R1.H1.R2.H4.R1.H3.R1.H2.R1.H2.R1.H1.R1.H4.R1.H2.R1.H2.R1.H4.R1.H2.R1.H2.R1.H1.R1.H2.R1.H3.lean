import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @para1lel
-- Source: https://arxiv.org/abs/2207.12906 (background on the parent bound)

/-! Use the core 797181. Bernoulli tangents rule out extra prime powers
and bound each of the 7 remaining primes by 5453. Lift an initial cover
of the multiples of 6 by adjoining the least prime and then the rest.
Dropping one factor of 29 bounds the excess from above.

Parity excludes even indices.
For the exceptional excess 6, the exact identity 246240·σ(P) = 265727·P + 1
forces the unchosen prime product into a single residue class.
The size bound then eliminates most branches immediately. This adapts
my companion proof for the core 42021. -/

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

private lemma coprime {p : ℕ} (hp : p.Prime) (hl : 31 ≤ p) : ¬p ∣ 797181 := by
  intro hd
  rw [show (797181:ℕ) = 3*7^2*11*17*29 by decide] at hd
  rcases hp.dvd_mul.mp hd with hd|h
  · rcases hp.dvd_mul.mp hd with hd|h
    · rcases hp.dvd_mul.mp hd with hd|h
      · rcases hp.dvd_mul.mp hd with hd|h
        · have := Nat.le_of_dvd (by decide : 0 < 3) hd
          omega
        · have := Nat.le_of_dvd (by decide : 0 < 7) (hp.dvd_of_dvd_pow h)
          omega
      · have := Nat.le_of_dvd (by decide : 0 < 11) h
        omega
    · have := Nat.le_of_dvd (by decide : 0 < 17) h
      omega
  · have := Nat.le_of_dvd (by decide : 0 < 29) h
    omega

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

private def covers (d c : ℕ) :=
  ∀ k : ℕ, 3 ≤ k → k ≤ c → ∃ s ⊆ d.properDivisors, ∑ x ∈ s, x = 6*k

private lemma core : covers 797181 9200 := by
  intro k hk hk'
  let L : List ℕ := [1,3,7,11,17,21,29,33,49,51,77,87,119,147,187,203,231,319,357,493,539,561,609,833,957,1309,1421,1479,1617,2233,2499,3451,3927,4263,5423,6699,9163,10353]
  have hbit : (sums L).testBit (6*k) = true := by
    by_cases low : k < 10
    · have h : ∀ t ∈ Icc 3 9, (sums L).testBit (6*t) = true := by unfold L; decide +kernel
      exact h k (mem_Icc.mpr ⟨hk,by omega⟩)
    have h : ((sums L ||| (2^60-1)) &&& (2^55201-1)) = 2^55201-1 := by
      unfold L
      decide +kernel
    have hbit := congrArg (fun n : ℕ => n.testBit (6*k)) h
    have hu : 6*k < 55201 := by omega
    have hl : ¬6*k < 60 := by omega
    simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
      decide_eq_true hu,decide_eq_false hl,Bool.or_false,Bool.and_true] at hbit
    exact hbit
  obtain ⟨s,hs,he⟩ := realize L (by unfold L;decide) _ hbit
  have hdiv : ∀ x ∈ L.toFinset, x ∣ 797181 ∧ x < 797181 := by unfold L; decide +kernel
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

private lemma grow_rest (A C : ℕ) (hC : 285200 ≤ C) (hbase : covers A C) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 31 ≤ p ∧ p ≤ 5453 ∧ ¬p ∣ A) :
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
    (hn : 797181*(∏ p ∈ s, p) < 10^21)
    (hs : ∀ p ∈ s, p.Prime ∧ 31 ≤ p ∧ p ≤ 5453 ∧ ¬p ∣ 797181) :
    covers (797181*(∏ p ∈ s, p)) (9200*(∏ p ∈ s, p)) := by
  let p := s.min' (card_pos.mp (by omega))
  have hps : p ∈ s := s.min'_mem _
  obtain ⟨hp,hlo,_,hnd⟩ := hs p hps
  have hcap : 3*p+3 ≤ 9200 := by
    by_contra! h
    have hprod : (∏ _x ∈ s, 3066) ≤ ∏ x ∈ s, x :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun x hx =>
        le_trans (by omega : 3066 ≤ p) (s.min'_le x hx))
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
    decide (A ∣ B*z+1 ∧ 1254420263403166 < q*(z%A))

private lemma admissible (A B q D P : ℕ) (hk : q*P ≤ 1254420263403166)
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
  change 1254420263403166 < q*(z%A) at ht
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
    decide (246240*h ≠ 265727*q + 1)
  | m+1, l, q, h =>
    if blocked (246240*h*2^(m+1)) (265727*q) q ∨ 1254420263403166 < q ∨ 265728*q ≤ 246240*h then true
    else if 0 < m ∧ 1254420263403166 * 123^(123*(m+1)) * (265728*q)^124 ≤
        q * 124^(124*(m+1)) * (246240*h)^124 then true
    else
      let lo := max l (246240*h / (265728*q - 246240*h) + 1)
      let hi := if 246240*h < 265727*q then min 5453 (265727*q*(m+1)/(265727*q - 246240*h)) else 5453
      let first := lo + (lo+1)%2
      let last := if m = 1 then min hi (Nat.sqrt (1254420263403166/q)) else hi
      (List.range' first ((last+2-first)/2) 2).all fun p =>
        if q*p^(m+1) ≤ 1254420263403166 ∧
            ((p ≤ 97 ∧ p.Prime) ∨ p.Coprime (Nat.factorial 97))
        then closes m (p+1) (q*p) (h*(p+1))
        else true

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

private lemma prune (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (b A B q : ℕ)
    (hb : 0 < b) (hq : 0 < q)
    (hsize : q * (∏ p ∈ s, p) ≤ 1254420263403166)
    (hdef : A * (∏ p ∈ s, (p+1)) < B * (∏ p ∈ s, p)) :
    q * (b+1)^((b+1)*s.card) * A^(b+1) < 1254420263403166 * b^(b*s.card) * B^(b+1) := by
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
    (ha : 265727*q*(∏ x ∈ s, x) < 246240*h*(∏ x ∈ s, (x+1))) (hcap : p ≤ 5453) :
    p ≤ if 246240*h < 265727*q then min 5453 (265727*q*s.card/(265727*q-246240*h)) else 5453 := by
  split
  · rename_i ht
    apply le_min hcap
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 265727*q-246240*h)).mpr
    let D := ∏ y ∈ s, (y+1)
    let P := ∏ y ∈ s, y
    have hb : 265727*q*(p*D) ≤ 265727*q*(p*P+s.card*D) := Nat.mul_le_mul_left _ (tail_control s p hl)
    have he : p * (265727*q-246240*h) + p * (246240*h) = p * (265727*q) := by
      rw [← Nat.mul_add,Nat.sub_add_cancel ht.le]
    have hltd : p*(265727*q*P) < p*(246240*h*D) := Nat.mul_lt_mul_of_pos_left ha hp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < D from prod_pos fun _ _ => Nat.succ_pos _)
    have hz := congrArg (· * D) he
    nlinarith only [hb,hltd,hz]
  · exact hcap

private lemma search (m : ℕ) (q h l : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ l ≤ p ∧ p ≤ 5453)
    (hc : s.card = m) (hl5 : 5 ≤ l) (hq : 0 < q)
    (hk : q * (∏ p ∈ s, p) ≤ 1254420263403166)
    (ha : 265727*q*(∏ x ∈ s, x) < 246240*h*(∏ x ∈ s, (x+1)))
    (hd : 246240*h*(∏ x ∈ s, (x+1)) < 265728*q*(∏ x ∈ s, x))
    (he : 246240*h*(∏ x ∈ s, (x+1)) = 265727*q*(∏ x ∈ s, x) + 1)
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
    have hqp := prune s hpr 123 (246240*h) (265728*q) q (by decide) hq hk hd
    rw [hc] at hqp
    let t := s.erase p
    let P := ∏ x ∈ t, x
    let D := ∏ x ∈ t, (x+1)
    have ep : (∏ x ∈ s, x) = p*P := (mul_prod_erase s (fun x => x) hps).symm
    have ed : (∏ x ∈ s, (x+1)) = (p+1)*D := (mul_prod_erase s (fun x => x+1) hps).symm
    have hP : 0 < P := prod_pos fun x hx => (hpr x (mem_erase.mp hx).2).pos
    have hPD : P ≤ D := prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.le_succ _
    have hsmall : 246240*h*(p+1) < 265728*q*p := by
      apply Nat.lt_of_mul_lt_mul_right (a:=P)
      rw [ed,ep,← mul_assoc,← mul_assoc] at hd
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hPD) hd
    have hsep : 246240*h < 265728*q := by
      apply Nat.lt_of_mul_lt_mul_right (a:=p)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ p)) hsmall
    have hlo : max l (246240*h / (265728*q - 246240*h) + 1) ≤ p := by
      apply max_le hpl
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 265728*q - 246240*h)).mpr
      rw [Nat.mul_sub, Nat.lt_sub_iff_add_lt]
      nlinarith only [hsmall]
    have hhi := upper s p q h hp.pos hl ha hpu
    rw [hc] at hhi
    have hkq : q * p^(m+1) ≤ 1254420263403166 := by
      have hpw : (∏ _x ∈ s, p) ≤ ∏ x ∈ s, x :=
        prod_le_prod (fun _ _ => Nat.zero_le _) hl
      rw [prod_const,hc] at hpw
      exact (Nat.mul_le_mul_left q hpw).trans hk
    have hq' : q ≤ 1254420263403166 :=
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
    let lo := max l (246240*h / (265728*q - 246240*h) + 1)
    have hod := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hh : m = 1 → p ≤ Nat.sqrt (1254420263403166 / q) := by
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

private lemma sum_full : (∑ i ∈ (797181:ℕ).divisors, i) = 1477440 := by
  rw [show (797181:ℕ) = 3*49*11*17*29 by decide,
    (by decide : Nat.Coprime (3*49*11*17) 29).sum_divisors_mul,
    (by decide : Nat.Coprime (3*49*11) 17).sum_divisors_mul,
    (by decide : Nat.Coprime (3*49) 11).sum_divisors_mul,
    (by decide : Nat.Coprime 3 49).sum_divisors_mul]
  decide +kernel

private lemma sum_short : (∑ i ∈ (27489:ℕ).divisors, i) = 49248 := by
  rw [show (27489:ℕ) = 3*49*11*17 by decide,
    (by decide : Nat.Coprime (3*49*11) 17).sum_divisors_mul,
    (by decide : Nat.Coprime (3*49) 11).sum_divisors_mul,
    (by decide : Nat.Coprime 3 49).sum_divisors_mul]
  decide +kernel

private lemma deficit (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 31 ≤ p)
    (hdef : (797181 * ∏ p ∈ s, p).Deficient) :
    1477440 * (∏ p ∈ s, (p+1)) < 1594362 * (∏ p ∈ s, p) := by
  have hcop : Nat.Coprime 797181 (∏ p ∈ s, p) :=
    Nat.Coprime.prod_right fun p hp =>
      ((hs p hp).1.coprime_iff_not_dvd.mpr (coprime (hs p hp).1 (hs p hp).2)).symm
  rw [← sum_full,← tail_sum s (fun p hp => (hs p hp).1),← hcop.sum_divisors_mul,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hdef
  omega

private lemma no_spare (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 31 ≤ p) (hc : s.card = 7)
    (r : ℕ) (hr : 29 ≤ r)
    (hn : 797181*(r * ∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (797181*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  let P := ∏ p ∈ s, p
  have hP : 0 < P := prod_pos fun p hp => (hs p hp).1.pos
  have hlt : P < r*P := by
    have := Nat.mul_le_mul_right P hr
    omega
  have hdef := hd (797181*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left _ _),Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune s (fun p hp => (hs p hp).1) 91 1477440 1594362 r (by decide)
    (by omega) (by omega) (deficit s hs hdef)
  rw [hc] at h
  have c : 1254420263403166 * 91^(91*7) * 1594362^(91+1) ≤
      (29:ℕ) * (91+1)^((91+1)*7) * 1477440^(91+1) := by decide +kernel
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)))

private lemma bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 31 ≤ p) (hc : s.card = 7)
    (hn : 797181*(∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (797181*(∏ p ∈ s, p)).properDivisors, d.Deficient)
    (p : ℕ) (hp : p ∈ s) : p ≤ 5453 := by
  let t := s.erase p
  let P := ∏ x ∈ t, x
  have ht : ∀ x ∈ t, x.Prime ∧ 31 ≤ x := fun x hx => hs x (mem_of_mem_erase hx)
  have hP : 0 < P := prod_pos fun x hx => (ht x hx).1.pos
  have heq : p*P = ∏ x ∈ s, x := mul_prod_erase _ (fun x => x) hp
  have hlt : P < ∏ x ∈ s, x := by
    rw [← heq]
    have := Nat.mul_le_mul_right P (hs p hp).2
    omega
  have hdef := hd (797181*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (by rw [← heq];exact Nat.dvd_mul_left _ _),
      Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune t (fun x hx => (ht x hx).1) 78 1477440 1594362 p (by decide)
    (hs p hp).1.pos (show p*P ≤ _ by omega) (deficit t ht hdef)
  rw [show t.card = 6 by unfold t;rw [card_erase_of_mem hp,hc]] at h
  have c : 1254420263403166 * 78^(78*6) * 1594362^(78+1) ≤
      (5454:ℕ) * (78+1)^((78+1)*6) * 1477440^(78+1) := by decide +kernel
  by_contra! hlt'
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlt')))

private lemma finite_check : closes 7 31 1 1 = true := by
  rw [closes]
  split
  · rfl
  split
  · rfl
  apply List.all_eq_true.mpr
  intro p hp
  change p ∈ List.range' 31 33 2 at hp
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hp
  interval_cases i <;> decide +kernel

private lemma strict_upper {A B P D : ℕ} (he : A*D = B*P + 1) (hP : 1 < P) :
    A*D < (B+1)*P := by
  rw [he, Nat.succ_mul]
  omega

private lemma gap_one {x y : ℕ} (h : y < x) (he : x-y < 2) : x = y+1 := by omega

private lemma finish (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 31 ≤ p)
    (hc : s.card = 7) (r : ℕ) (hr : 0 < r) (hge : r = 1 ∨ 29 ≤ r)
    (hn : 797181*(r * ∏ p ∈ s, p) < 10^21)
    (hw : (797181*(r * ∏ p ∈ s, p)).Weird)
    (hd : ∀ d ∈ (797181*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  rcases hge with rfl|h19
  case inr => exact no_spare s hs hc r h19 hn hd
  rw [one_mul] at hn hw hd
  obtain ⟨ha,hnot⟩ := hw
  let P := ∏ p ∈ s, p
  let D := ∏ p ∈ s, (p+1)
  have hb := bound s hs hc hn hd
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => (hs p hp).1
  have hcop : Nat.Coprime 797181 P :=
    Nat.Coprime.prod_right fun p hp =>
      ((hpr p hp).coprime_iff_not_dvd.mpr (coprime (hpr p hp) (hs p hp).2)).symm
  have hP : 31 ≤ P := by
    have h : (∏ _p ∈ s, 31) ≤ P :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).2)
    rw [prod_const,hc] at h
    omega
  have heq : (∑ i ∈ (797181*P).properDivisors, i) + 797181*P = 1477440*D := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self,hcop.sum_divisors_mul,sum_full]
    exact congrArg (1477440*·) (tail_sum s hpr)
  unfold Nat.Abundant at ha
  change 797181*P < (∑ i ∈ (797181*P).properDivisors, i) at ha
  let E := 246240*D - 265727*P
  have hlow : 265727*P < 246240*D := by omega
  have hcap : P ≤ 1254420263403166 := by omega
  have hsmall : 2 ≤ E := by
    by_contra! bad
    have he := gap_one hlow bad
    exact search 7 1 1 31 s (fun p hp => ⟨hpr p hp,(hs p hp).2,hb p hp⟩)
      hc (by decide) (by decide) (by rw [one_mul]; exact hcap) hlow
      (strict_upper he (lt_of_lt_of_le (by decide : 1 < 31) hP)) he finite_check
  have hodd : ¬ 2 ∣ P :=
    Nat.prime_two.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes Nat.prime_two (hpr p hp)).mpr (by have := (hs p hp).2;omega))
  have heo : ¬ 2 ∣ E := by
    intro he
    have hsum : E + 265727*P = 246240*D := Nat.sub_add_cancel hlow.le
    apply hodd
    apply (by decide : Nat.Coprime 2 265727).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_right he).mp
    rw [hsum]
    exact dvd_mul_of_dvd_left (by decide) _
  have hshort : 49248*D < 54978*P := by
    have hcp : Nat.Coprime 27489 P := hcop.of_dvd_left (by decide)
    have hdef := hd (27489*P) (Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right (by decide) P,by change 27489*P < 797181*P; omega⟩)
    unfold Nat.Deficient at hdef
    unfold D
    rw [← tail_sum s hpr,← sum_short,← hcp.sum_divisors_mul,
      Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hbig : E ≤ 9200*P := by unfold E;omega
  obtain ⟨u,hu,hue⟩ := grow_all s hc hn (fun p hp =>
    ⟨hpr p hp,(hs p hp).2,hb p hp,coprime (hpr p hp) (hs p hp).2⟩) E (by omega) hbig
  change u ⊆ (797181*P).properDivisors at hu
  apply hnot
  refine ⟨show 0 < 797181*P by omega,(797181*P).properDivisors \ u,sdiff_subset,?_⟩
  have hsum := sum_sdiff (f:=fun x => x) hu
  unfold E at hue
  omega

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3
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
            obtain ⟨s,hs,hp,k,hk,hsk,hy'⟩ := decomp ys 31 hy
            let r := 29^(e.2-1)*k
            have hr : 0 < r := Nat.mul_pos (pow_pos (by decide) _) hk
            have hge : r = 1 ∨ 29 ≤ r := by
              by_cases h : e.2 = 1
              · unfold r
                rw [h,Nat.sub_self,pow_zero,one_mul]
                exact hsk.imp_right fun h => by omega
              have he : 1 ≤ e.2 := h5.2.2.1
              right
              exact le_trans (show 29 ≤ 29^(e.2-1) by
                simpa using Nat.pow_le_pow_right (by decide : 0 < 29) (by omega : 1 ≤ e.2-1))
                  (Nat.le_mul_of_pos_right _ hk)
            have eq : n = 797181 * (r * ∏ p ∈ s, p) := by
              unfold n r
              simp only [List.cons_append,List.nil_append,List.map_cons,List.prod_cons,hy']
              rw [← h1.2.1,← h1.2.2.2 rfl,
                ← h2.2.1,← h2.2.2.2 rfl,
                ← h3.2.1,← h3.2.2.2 rfl,
                ← h4.2.1,← h4.2.2.2 rfl,
                ← h5.2.1]
              rw [show 29^e.2 = 29^(e.2-1)*29^1 by rw [← pow_add,Nat.sub_add_cancel h5.2.2.1]]
              ring
            rw [eq] at hn hw hd
            exact finish s hp (hs.trans hc) r hr hge hn hw hd
