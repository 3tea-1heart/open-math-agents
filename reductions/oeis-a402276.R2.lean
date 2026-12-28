import OMAStatements.S_oeis_a402276

/-!
# The exact local span spectrum for thirty primes with gaps at most ten

Source: https://oeis.org/A402276 (Jwalin Bhatt)
Credit: @kumagi

Desk note 609122 reports endpoints 138 and 238. Here we give kernel
certificates. The diameter concerns thirty marks, not a maximal cluster.
-/

namespace OMA.R_oeis_a402276_R2

open Finset

/- Greedy reachability on the wheel of the first five primes. It is
safe to jump as far as possible: the next upper endpoint only increases. -/
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
theorem wheel_bound (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hgap : ∀ i < 29, f (i+1) ≤ f i + 10)
    (r : ℕ) (hr : r < 2310) (h : ∀ i ≤ 29, (r+f i).gcd 2310 = 1) :
    f 29 ≤ 238 := by
  let step := fun x : ℕ =>
    if (x+10).gcd 2310 = 1 then x+10 else
    if (x+9).gcd 2310 = 1 then x+9 else
    if (x+8).gcd 2310 = 1 then x+8 else
    if (x+7).gcd 2310 = 1 then x+7 else
    if (x+6).gcd 2310 = 1 then x+6 else
    if (x+5).gcd 2310 = 1 then x+5 else
    if (x+4).gcd 2310 = 1 then x+4 else
    if (x+3).gcd 2310 = 1 then x+3 else
    if (x+2).gcd 2310 = 1 then x+2 else
    if (x+1).gcd 2310 = 1 then x+1 else x
  have jump (x y : ℕ) (hy : y ≤ x+10) (hg : y.gcd 2310 = 1) : y ≤ step x := by
    dsimp only [step]
    have hn (i : ℕ) (hh : (x+i).gcd 2310 ≠ 1) : y ≠ x+i := by rintro rfl; contradiction
    by_cases h10 : (x+10).gcd 2310 = 1
    · rw [if_pos h10]; omega
    rw [if_neg h10]
    have := hn 10 h10
    by_cases h9 : (x+9).gcd 2310 = 1
    · rw [if_pos h9]; omega
    rw [if_neg h9]
    have := hn 9 h9
    by_cases h8 : (x+8).gcd 2310 = 1
    · rw [if_pos h8]; omega
    rw [if_neg h8]
    have := hn 8 h8
    by_cases h7 : (x+7).gcd 2310 = 1
    · rw [if_pos h7]; omega
    rw [if_neg h7]
    have := hn 7 h7
    by_cases h6 : (x+6).gcd 2310 = 1
    · rw [if_pos h6]; omega
    rw [if_neg h6]
    have := hn 6 h6
    by_cases h5 : (x+5).gcd 2310 = 1
    · rw [if_pos h5]; omega
    rw [if_neg h5]
    have := hn 5 h5
    by_cases h4 : (x+4).gcd 2310 = 1
    · rw [if_pos h4]; omega
    rw [if_neg h4]
    have := hn 4 h4
    by_cases h3 : (x+3).gcd 2310 = 1
    · rw [if_pos h3]; omega
    rw [if_neg h3]
    have := hn 3 h3
    by_cases h2 : (x+2).gcd 2310 = 1
    · rw [if_pos h2]; omega
    rw [if_neg h2]
    have := hn 2 h2
    by_cases h1 : (x+1).gcd 2310 = 1
    · rw [if_pos h1]; omega
    rw [if_neg h1]
    have := hn 1 h1
    omega
  have test : ∀ x ∈ List.range 2310, x.gcd 2310 = 1 →
      (List.range 29).foldl (fun z _ => step z) x ≤ x+238 := by
    dsimp only [step]
    decide +kernel
  have reach (j : ℕ) (hj : j ≤ 29) :
      r+f j ≤ (List.range j).foldl (fun z _ => step z) r := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      have := ih (by omega)
      have := hgap j hj
      exact jump _ _ (by omega) (h _ hj)
  have h' := h 0 (by omega)
  rw [h0,add_zero] at h'
  exact Nat.le_of_add_le_add_left ((reach 29 le_rfl).trans (test _ (List.mem_range.mpr hr) h'))

theorem gap_test (n : ℕ) (L : List ℕ) :
    L.all (fun x => !(L.any (fun z => decide (x < z))) ||
        L.any (fun y => decide (x < y ∧ y ≤ x + 2*n))) = true ↔ (∀ x ∈ L.toFinset, (∃ z ∈ L.toFinset, x < z) → ∃ y ∈ L.toFinset, x < y ∧ y ≤ x + 2*n) := by
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    decide_eq_true_eq, List.mem_toFinset]
  grind

/-- Prune a branch as soon as its size drops below k. At each new prime
there is at least one branch retaining every element of the original tuple. -/
theorem prune (k : ℕ) (T : Finset ℕ) (h0 : 0 ∈ T) (ha : (∀ p : ℕ, p.Prime → (T.image (fun u => u%p)).card < p)) (hk : k ≤ T.card)
    (Q : List ℕ → Bool) (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (L : List ℕ) (sub : T ⊆ L.toFinset)
    (test : ps.foldr (fun p (f : List ℕ → Bool) L =>
        decide (0 ∉ L ∨ L.length < k) ||
        (List.range p).all (fun r => f (L.filter (fun x => decide (x%p ≠ r))))) Q L = true) :
    ∃ U : List ℕ, T ⊆ U.toFinset ∧ Q U = true := by
  induction ps generalizing L with
  | nil => exact ⟨L,sub,test⟩
  | cons p ps ih =>
    have hle := hk.trans ((card_le_card sub).trans L.toFinset_card_le)
    simp only [List.foldr_cons, decide_eq_false (not_or.mpr ⟨not_not.mpr (List.mem_toFinset.mp (sub h0)),not_lt.mpr hle⟩), Bool.false_or] at test
    obtain ⟨r,hr,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (T.image (fun t => t % p)).card < (range p).card from
        by rw [card_range]; exact ha p (hp p (by simp)))
    refine ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) _ ?_
      (List.all_eq_true.mp test r (List.mem_range.mpr (mem_range.mp hr)))
    intro t ht
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (sub ht),
      decide_eq_true (fun he => hm (mem_image.mpr ⟨t,ht,he⟩))⟩)


lemma leaves (T : Finset ℕ) (h0 : 0 ∈ T) (hc : T.card = 30) (ha : (∀ p : ℕ, p.Prime → (T.image (fun u => u%p)).card < p))
    (hg : (∀ x ∈ T, (∃ z ∈ T, x < z) → ∃ y ∈ T, x < y ∧ y ≤ x + 10)) (hb : ∀ t ∈ T, t ≤ 138)
    (P : List (List ℕ)) (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (test : ps.foldr (fun p (f : List ℕ → Bool) L =>
        decide (0 ∉ L ∨ L.length < 30) ||
        (List.range p).all (fun r => f (L.filter (fun x => decide (x%p ≠ r))))) (fun L : List ℕ => decide (L.length < 30) ||
        (decide (L.length = 30) && (decide (L ∈ P) || !(L.all (fun x => !(L.any (fun z => decide (x < z))) ||
        L.any (fun y => decide (x < y ∧ y ≤ x + 2*5)))))))
          (List.range 139) = true) :
    ∃ L ∈ P, T = L.toFinset := by
  have sub : T ⊆ (List.range 139).toFinset := by
    intro t ht
    exact List.mem_toFinset.mpr (List.mem_range.mpr (Nat.lt_succ_of_le (hb _ ht)))
  obtain ⟨U,hu,hq⟩ := prune 30 T h0 ha hc.ge (fun L : List ℕ => decide (L.length < 30) ||
        (decide (L.length = 30) && (decide (L ∈ P) || !(L.all (fun x => !(L.any (fun z => decide (x < z))) ||
        L.any (fun y => decide (x < y ∧ y ≤ x + 2*5))))))) ps hp _ sub test
  have hcard : T.card ≤ U.length := (card_le_card hu).trans U.toFinset_card_le
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with h | ⟨h,hp'⟩
  · omega
  have he := eq_of_subset_of_card_le hu (U.toFinset_card_le.trans (by omega))
  refine ⟨U,?_,he⟩
  rw [he] at hg
  rcases hp' with hmem | hbad
  · exact hmem
  · rw [(gap_test 5 U).mpr hg] at hbad
    contradiction


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem shortest (T : Finset ℕ) (h0 : 0 ∈ T) (hc : T.card = 30) (ha : (∀ p : ℕ, p.Prime → (T.image (fun u => u%p)).card < p))
    (hg : (∀ x ∈ T, (∃ z ∈ T, x < z) → ∃ y ∈ T, x < y ∧ y ≤ x + 10)) (hb : ∀ t ∈ T, t ≤ 138) :
    138 ∈ T ∧ ∃ L ∈ ([
    [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138],
    [0,2,8,12,18,20,30,32,42,44,48,50,54,60,62,68,72,74,78,84,90,98,104,110,114,120,128,132,134,138],
    [0,2,8,12,20,24,30,38,42,44,50,54,62,68,72,78,84,90,92,98,104,108,110,114,120,122,128,132,134,138],
    [0,4,6,10,16,18,24,28,30,34,40,46,48,54,60,66,70,76,84,88,94,96,100,108,114,118,126,130,136,138],
    [0,4,6,10,18,24,28,34,40,48,54,60,64,66,70,76,78,84,88,90,94,96,106,108,118,120,126,130,136,138],
    [0,6,10,18,22,28,36,40,42,48,52,60,66,70,76,82,88,90,96,102,106,108,112,118,120,126,130,132,136,138]] : List (List ℕ)), T = L.toFinset := by
  have H : ∃ L ∈ ([
    [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138],
    [0,2,8,12,18,20,30,32,42,44,48,50,54,60,62,68,72,74,78,84,90,98,104,110,114,120,128,132,134,138],
    [0,2,8,12,20,24,30,38,42,44,50,54,62,68,72,78,84,90,92,98,104,108,110,114,120,122,128,132,134,138],
    [0,4,6,10,16,18,24,28,30,34,40,46,48,54,60,66,70,76,84,88,94,96,100,108,114,118,126,130,136,138],
    [0,4,6,10,18,24,28,34,40,48,54,60,64,66,70,76,78,84,88,90,94,96,106,108,118,120,126,130,136,138],
    [0,6,10,18,22,28,36,40,42,48,52,60,66,70,76,82,88,90,96,102,106,108,112,118,120,126,130,132,136,138]] : List (List ℕ)), T = L.toFinset := by
    refine leaves T h0 hc ha hg hb _ [2,3,5,7,11,13,17,19] (by decide) ?_
    decide +kernel
  refine ⟨?_,H⟩
  obtain ⟨L,hL,rfl⟩ := H
  have : ∀ L ∈ ([
    [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138],
    [0,2,8,12,18,20,30,32,42,44,48,50,54,60,62,68,72,74,78,84,90,98,104,110,114,120,128,132,134,138],
    [0,2,8,12,20,24,30,38,42,44,50,54,62,68,72,78,84,90,92,98,104,108,110,114,120,122,128,132,134,138],
    [0,4,6,10,16,18,24,28,30,34,40,46,48,54,60,66,70,76,84,88,94,96,100,108,114,118,126,130,136,138],
    [0,4,6,10,18,24,28,34,40,48,54,60,64,66,70,76,78,84,88,90,94,96,106,108,118,120,126,130,136,138],
    [0,6,10,18,22,28,36,40,42,48,52,60,66,70,76,82,88,90,96,102,106,108,112,118,120,126,130,132,136,138]] : List (List ℕ)), 138 ∈ L := by decide +kernel
  exact List.mem_toFinset.mpr (this _ hL)


-- Local shift, CRT and prime-anchor argument adapted via our A399821.R2.
-- Credit: @Aranduil
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a399821.R1.lean
/-- A local shift criterion equivalent to the omitted-residue definition. -/
theorem local_shift_iff (T : Finset ℕ) (p : ℕ) (hp : p.Prime) :
    (T.image (fun t => t%p)).card < p ↔ ∃ r : ℕ, ∀ t ∈ T, ¬p ∣ r + t := by
  constructor
  · intro h
    obtain ⟨s,hs,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (T.image (fun t => t % p)).card < (range p).card from
        by rw [card_range]; exact h)
    rw [mem_range] at hs
    refine ⟨p-s, ?_⟩
    intro t ht hd
    have hz : p-s+s ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (by
      rw [Nat.sub_add_cancel hs.le])
    have he := Nat.ModEq.add_left_cancel' (p-s)
      ((Nat.modEq_zero_iff_dvd.mpr hd).trans hz.symm)
    apply hm
    exact mem_image.mpr ⟨t,ht,(show t%p = s%p from he).trans (Nat.mod_eq_of_lt hs)⟩
  · intro h
    obtain ⟨r,hr⟩ := h
    let s := (p - r%p)%p
    have hm : s ∉ T.image (fun t => t % p) := by
      intro hm
      obtain ⟨t,ht,hts⟩ := mem_image.mp hm
      apply hr t ht
      have he : t ≡ p-r%p [MOD p] := hts
      apply Nat.modEq_zero_iff_dvd.mp
      calc
        r+t ≡ r%p + (p-r%p) [MOD p] := (Nat.mod_modEq _ _).symm.add he
        _ = p := Nat.add_sub_of_le (Nat.mod_lt _ hp.pos).le
        _ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have hsub : T.image (fun t => t % p) ⊂ range p := by
      constructor
      · intro t ht
        obtain ⟨u,_,rfl⟩ := mem_image.mp ht
        exact mem_range.mpr (Nat.mod_lt _ hp.pos)
      · intro hs
        exact hm (hs (mem_range.mpr (Nat.mod_lt _ hp.pos)))
    simpa using card_lt_card hsub

theorem admissible_iff_local (T : Finset ℕ) :
    (∀ p : ℕ, p.Prime → (T.image (fun u => u%p)).card < p) ↔ ∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ t ∈ T, ¬p ∣ r + t :=
  ⟨fun h p hp => (local_shift_iff T p hp).mp (h p hp),
    fun h p hp => (local_shift_iff T p hp).mpr (h p hp)⟩

/-- Assemble all local witnesses through the requested finite cutoff. -/
theorem rough_residue (T : Finset ℕ) (hT : (∀ p : ℕ, p.Prime → (T.image (fun u => u%p)).card < p)) (y : ℕ) :
    ∃ r < primorial y, ∀ t ∈ T, ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ r + t := by
  classical
  choose v hv using (admissible_iff_local T).mp hT
  let S := Nat.primesLE y
  let R (p : ℕ) := if hp : p.Prime then v p hp else 0
  have pair : Set.Pairwise (↑S : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr hpq
  have hn : ∀ p ∈ S, p ≠ 0 := fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  let z := Nat.chineseRemainderOfFinset R id S hn pair
  have hz : z.val < primorial y := by
    have h := Nat.chineseRemainderOfFinset_lt_prod R id hn pair
    change z.val < ∏ p ∈ S, p at h
    rwa [primorial_eq_prod_primesLE]
  refine ⟨z.val,hz,?_⟩
  intro t ht p hp hpy hd
  have he : z.val ≡ R p [MOD p] := z.property p (Nat.mem_primesLE.mpr ⟨hpy,hp⟩)
  rw [show R p = v p hp from dif_pos hp] at he
  exact hv p hp t ht (((he.add_right t).dvd_iff (dvd_refl p)).mp hd)

/-- Any one chosen position can be prime while every position is free of
small prime divisors. Both the cutoff and the lower bound are arbitrary. -/
theorem prime_anchor (T : Finset ℕ) (hT : (∀ p : ℕ, p.Prime → (T.image (fun u => u%p)).card < p)) (h : ℕ) (hh : h ∈ T)
    (y B : ℕ) :
    ∃ x : ℕ, B < x ∧ Nat.Prime (x + h) ∧
      ∀ t ∈ T, ∀ p : ℕ, Nat.Prime p → p ≤ y → ¬ p ∣ x + t := by
  obtain ⟨r,_,hr⟩ := rough_residue T hT y
  have hc : Nat.Coprime (r+h) (primorial y) := by
    apply Nat.coprime_of_dvd'
    intro p hp hd hpP
    exact (hr h hh p hp (hp.dvd_primorial_iff.mp hpP) hd).elim
  obtain ⟨q,hq,hprime,hqres⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (B+h) (primorial_ne_zero y) hc
  have hqh : q-h+h = q := by omega
  refine ⟨q-h, by omega, by rw [hqh]; exact hprime, ?_⟩
  intro t ht p hp hpy hd
  have he : q-h ≡ r [MOD primorial y] := by
    apply Nat.ModEq.add_right_cancel' h
    rw [hqh]
    exact hqres
  exact hr t ht p hp hpy (((he.add_right t).dvd_iff (hp.dvd_primorial_iff.mpr hpy)).mp hd)


theorem span (T : Finset ℕ) (h0 : 0 ∈ T) (hc : T.card = 30) (ha : (∀ p : ℕ, p.Prime → (T.image (fun u => u%p)).card < p))
    (hg : (∀ x ∈ T, (∃ z ∈ T, x < z) → ∃ y ∈ T, x < y ∧ y ≤ x + 10)) {d : ℕ} (hd : d ∈ T) (hm : ∀ u ∈ T, u ≤ d) :
    138 ≤ d ∧ d ≤ 238 ∧ d%2 = 0 := by
  obtain ⟨r,hr,hs⟩ := rough_residue T ha 11
  have hw : primorial 11 = 2310 := by decide +kernel
  rw [hw] at hr
  have good (u : ℕ) (hu : u ∈ T) : (r+u).gcd 2310 = 1 := by
    apply Nat.coprime_of_dvd
    intro p hp hpx hpw
    rw [← hw] at hpw
    exact hs u hu p hp (hp.dvd_primorial_iff.mp hpw) hpx
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have ht := (shortest T h0 hc ha hg (by intro u hu; exact (hm _ hu).trans (by omega))).1
    have := hm 138 ht
    omega
  · let e := T.orderEmbOfFin hc
    have surj (u : ℕ) (hu : u ∈ T) : ∃ i, e i = u := by
      change u ∈ Set.range (T.orderEmbOfFin hc)
      rwa [T.range_orderEmbOfFin hc]
    let f (i : ℕ) := e ⟨min i 29,by omega⟩
    have hf (i : ℕ) : f i ∈ T := T.orderEmbOfFin_mem hc _
    have hf0 : f 0 = 0 := by
      obtain ⟨i,hi⟩ := surj 0 h0
      exact Nat.eq_zero_of_le_zero ((e.monotone (show (⟨min 0 29,by decide⟩ : Fin 30) ≤ i by
        simp)).trans hi.le)
    have step (i : ℕ) (hi : i < 29) : f (i+1) ≤ f i + 10 := by
      have lt : f i < f (i+1) := e.strictMono (by simp only [Fin.mk_lt_mk]; omega)
      obtain ⟨v,hv,hlt,hle⟩ := hg _ (hf i) ⟨_,hf (i+1),lt⟩
      obtain ⟨j,rfl⟩ := surj v hv
      have hj := e.lt_iff_lt.mp (show e ⟨min i 29,by omega⟩ < e j from hlt)
      exact le_trans (e.monotone (show (⟨min (i+1) 29,by omega⟩ : Fin 30) ≤ j by
        change min i 29 < j.val at hj; change min (i+1) 29 ≤ j.val; omega)) hle
    have hu := wheel_bound f hf0 step r hr (fun i _ => good _ (hf i))
    obtain ⟨j,hj⟩ := surj d hd
    rw [← hj]
    exact (e.monotone (show j ≤ (⟨min 29 29,by decide⟩ : Fin 30) by
      change j.val ≤ 29; omega)).trans hu
  · have := hs d hd 2 Nat.prime_two (by decide)
    have := hs 0 h0 2 Nat.prime_two (by decide)
    omega

lemma checked_list (L : List ℕ) (d : ℕ)
    (h : L.Nodup ∧ L.length = 30 ∧ 0 ∈ L ∧ d ∈ L ∧ (∀ x ∈ L, x ≤ d) ∧
      L.all (fun x => !(L.any (fun z => decide (x < z))) ||
        L.any (fun y => decide (x < y ∧ y ≤ x + 2*5))) = true ∧
      (∀ p ∈ List.range 31, Nat.Prime p → ∃ r ∈ List.range p, ∀ u ∈ L, u%p ≠ r)) :
    let T := L.toFinset
    0 ∈ T ∧ T.card = 30 ∧ d ∈ T ∧ (∀ u ∈ T, u ≤ d) ∧ (∀ x ∈ T, (∃ z ∈ T, x < z) → ∃ y ∈ T, x < y ∧ y ≤ x + 10) ∧ (∀ p : ℕ, p.Prime → (T.image (fun u => u%p)).card < p) := by
  obtain ⟨hn,hc,h0,hd,hm,hg,ha⟩ := h
  refine ⟨List.mem_toFinset.mpr h0, (List.toFinset_card_of_nodup hn).trans hc,
    List.mem_toFinset.mpr hd,fun u hu => hm _ (List.mem_toFinset.mp hu),
    (gap_test 5 L).mp hg,?_⟩
  intro p hp
  by_cases h : 30 < p
  · exact lt_of_le_of_lt (card_image_le.trans L.toFinset_card_le) (by omega)
  obtain ⟨r,hr,hr'⟩ := ha p (List.mem_range.mpr (by omega)) hp
  have sub : (L.toFinset.image (fun u => u%p)) ⊂ range p := by
    constructor
    · intro v hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (Nat.mod_lt u hp.pos)
    · intro he
      obtain ⟨u,hu,he'⟩ := mem_image.mp (he (mem_range.mpr (List.mem_range.mp hr)))
      exact hr' u (List.mem_toFinset.mp hu) he'
  simpa using card_lt_card sub


/- The six shortest oriented shapes all pass the local tests. -/
set_option maxHeartbeats 4000000 in
theorem six :
    ∀ L ∈ ([
    [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138],
    [0,2,8,12,18,20,30,32,42,44,48,50,54,60,62,68,72,74,78,84,90,98,104,110,114,120,128,132,134,138],
    [0,2,8,12,20,24,30,38,42,44,50,54,62,68,72,78,84,90,92,98,104,108,110,114,120,122,128,132,134,138],
    [0,4,6,10,16,18,24,28,30,34,40,46,48,54,60,66,70,76,84,88,94,96,100,108,114,118,126,130,136,138],
    [0,4,6,10,18,24,28,34,40,48,54,60,64,66,70,76,78,84,88,90,94,96,106,108,118,120,126,130,136,138],
    [0,6,10,18,22,28,36,40,42,48,52,60,66,70,76,82,88,90,96,102,106,108,112,118,120,126,130,132,136,138]] : List (List ℕ)), let T := L.toFinset
    0 ∈ T ∧ T.card = 30 ∧ 138 ∈ T ∧ (∀ u ∈ T, u ≤ 138) ∧ (∀ x ∈ T, (∃ z ∈ T, x < z) → ∃ y ∈ T, x < y ∧ y ≤ x + 10) ∧ (∀ p : ℕ, p.Prime → (T.image (fun u => u%p)).card < p) := by
  have test : ∀ L ∈ ([
    [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138],
    [0,2,8,12,18,20,30,32,42,44,48,50,54,60,62,68,72,74,78,84,90,98,104,110,114,120,128,132,134,138],
    [0,2,8,12,20,24,30,38,42,44,50,54,62,68,72,78,84,90,92,98,104,108,110,114,120,122,128,132,134,138],
    [0,4,6,10,16,18,24,28,30,34,40,46,48,54,60,66,70,76,84,88,94,96,100,108,114,118,126,130,136,138],
    [0,4,6,10,18,24,28,34,40,48,54,60,64,66,70,76,78,84,88,90,94,96,106,108,118,120,126,130,136,138],
    [0,6,10,18,22,28,36,40,42,48,52,60,66,70,76,82,88,90,96,102,106,108,112,118,120,126,130,132,136,138]] : List (List ℕ)), L.Nodup ∧ L.length = 30 ∧ 0 ∈ L ∧ 138 ∈ L ∧ (∀ x ∈ L, x ≤ 138) ∧
      L.all (fun x => !(L.any (fun z => decide (x < z))) ||
        L.any (fun y => decide (x < y ∧ y ≤ x + 2*5))) = true ∧
      (∀ p ∈ List.range 31, Nat.Prime p → ∃ r ∈ List.range p, ∀ u ∈ L, u%p ≠ r) := by decide +kernel
  intro L hL
  exact checked_list L 138 (test _ hL)

/- All fifty-one even diameters occur locally. Any single chosen mark can
also be required to be prime while the others avoid a fixed finite sieve. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem spectrum (d : ℕ) :
    (138 ≤ d ∧ d ≤ 238 ∧ d%2 = 0) ↔
      ∃ T : Finset ℕ, 0 ∈ T ∧ T.card = 30 ∧ d ∈ T ∧ (∀ u ∈ T, u ≤ d) ∧
        (∀ x ∈ T, (∃ z ∈ T, x < z) → ∃ y ∈ T, x < y ∧ y ≤ x + 10) ∧ (∀ p : ℕ, p.Prime → (T.image (fun u => u%p)).card < p) ∧
        (∀ h ∈ T, ∀ y B : ℕ, ∃ x : ℕ, B < x ∧ Nat.Prime (x+h) ∧
          ∀ t ∈ T, ∀ p : ℕ, Nat.Prime p → p ≤ y → ¬ p ∣ x+t) := by
  constructor
  · rintro ⟨hl,hu,he⟩
    let tables := ([
    [0,6,10,18,22,28,36,40,42,48,52,60,66,70,76,82,88,90,96,102,106,108,112,118,120,126,130,132,136,138],
    [0,2,6,8,12,18,20,26,30,32,36,42,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140],
    [0,6,10,16,18,28,30,40,42,48,52,58,60,66,70,76,82,88,90,96,102,108,112,118,126,130,132,136,138,142],
    [0,2,8,12,14,20,30,32,42,48,50,54,62,68,72,74,78,84,92,98,102,110,114,120,128,132,134,138,140,144],
    [0,2,6,8,12,18,20,26,30,32,36,42,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,146],
    [0,4,6,10,16,18,24,28,34,36,46,48,58,60,66,70,76,78,84,88,94,100,106,108,114,120,130,136,144,148],
    [0,6,8,12,18,20,26,36,38,42,48,50,56,60,62,68,78,80,90,96,102,108,110,116,122,126,132,138,140,150],
    [0,2,6,12,14,20,24,30,32,42,44,54,56,62,66,72,74,80,84,90,96,102,104,110,116,126,132,140,150,152],
    [0,4,10,12,18,22,28,30,40,42,52,54,60,64,70,72,78,82,88,94,100,102,108,114,120,124,130,138,148,154],
    [0,4,6,10,16,18,24,28,36,46,48,58,66,70,76,78,84,88,90,94,100,106,108,114,120,130,136,144,154,156],
    [0,2,6,12,18,20,26,30,38,42,48,56,60,62,68,72,80,86,90,96,102,108,110,116,122,126,132,140,150,158],
    [0,4,6,10,16,24,30,34,40,46,52,54,60,70,72,76,82,84,90,94,96,102,112,114,124,132,136,142,150,160],
    [0,4,6,10,16,22,24,30,34,42,46,52,60,64,66,72,76,84,90,94,100,106,112,114,120,130,136,144,154,162],
    [0,2,8,14,18,20,24,32,38,42,50,60,62,72,80,84,90,92,98,102,108,114,120,128,132,134,140,150,158,164],
    [0,4,6,10,12,16,24,30,34,40,46,52,54,60,66,72,76,82,84,90,94,102,112,114,124,132,142,150,160,166],
    [0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,100,106,112,120,126,136,142,150,160,168],
    [0,2,8,12,14,18,24,30,32,42,44,54,60,68,74,78,80,84,92,98,102,108,110,120,128,134,144,152,162,170],
    [0,4,6,10,12,16,24,30,34,40,46,52,54,60,66,72,76,82,84,94,102,112,114,124,132,142,150,160,166,172],
    [0,2,8,14,20,24,30,32,38,42,50,60,62,72,80,84,90,92,98,102,108,114,120,128,134,140,150,158,168,174],
    [0,8,14,18,20,24,30,36,38,44,48,56,60,66,74,78,80,86,90,98,108,114,120,128,134,144,150,158,168,176],
    [0,6,10,16,18,28,30,36,42,46,52,58,66,72,76,78,88,90,100,102,106,108,118,126,132,142,150,160,168,178],
    [0,10,12,18,22,28,36,40,46,52,58,60,66,70,72,78,88,96,100,106,112,120,126,136,142,150,156,166,172,180],
    [0,2,6,14,20,24,26,30,36,42,44,50,54,62,66,72,80,86,96,104,114,120,126,134,140,150,156,164,174,182],
    [0,4,6,10,16,18,24,28,30,34,40,46,48,54,60,70,76,84,94,100,108,118,126,136,144,154,160,166,174,184],
    [0,4,6,10,18,24,28,30,34,40,46,48,54,58,66,76,84,90,100,108,118,124,130,138,144,154,160,168,178,186],
    [0,2,6,12,20,26,30,32,36,42,48,50,56,60,68,78,86,92,102,110,120,126,132,140,146,156,162,170,180,188],
    [0,4,12,16,22,30,34,36,40,42,46,54,64,70,76,82,90,96,106,114,124,132,142,144,154,156,166,174,184,190],
    [0,6,8,12,20,26,32,36,38,42,48,50,60,68,78,80,90,98,108,116,122,132,140,146,152,162,168,176,186,192],
    [0,2,12,14,18,20,24,30,32,38,48,54,62,68,74,84,90,98,108,114,122,132,140,150,158,168,174,180,188,194],
    [0,4,6,10,12,16,24,34,40,42,46,54,60,70,76,84,94,102,112,114,124,132,142,150,160,166,174,180,186,196],
    [0,2,8,12,20,24,30,38,42,48,54,62,72,78,84,90,98,104,114,122,132,140,150,152,162,164,174,182,192,198],
    [0,2,12,14,18,24,32,38,42,44,48,54,62,72,80,90,98,104,114,122,132,138,144,152,158,168,174,182,192,200],
    [0,6,10,16,18,22,28,36,46,48,52,60,70,78,88,90,100,102,112,120,126,136,142,150,160,168,178,186,192,202],
    [0,8,12,14,18,20,24,32,42,50,54,62,68,78,84,92,102,110,120,122,132,140,150,158,168,174,182,188,194,204],
    [0,6,8,14,18,24,26,36,38,48,56,66,74,84,90,98,104,110,116,126,134,144,150,158,168,176,186,194,204,206],
    [0,10,12,16,18,22,28,36,46,52,60,66,72,78,88,96,106,112,120,130,138,148,156,166,172,178,186,196,198,208],
    [0,8,14,18,24,26,30,36,44,54,60,68,78,86,96,98,108,110,120,128,134,144,150,158,168,176,186,194,200,210],
    [0,2,6,12,14,20,30,36,44,54,62,72,74,84,90,96,102,110,116,126,134,144,152,162,170,176,186,194,204,212],
    [0,6,10,16,18,24,28,36,46,48,58,66,76,84,94,100,108,114,120,130,136,144,154,160,168,178,186,196,204,214],
    [0,4,6,16,24,34,40,48,54,60,70,76,84,94,100,108,118,126,136,144,154,160,166,174,184,186,196,198,208,216],
    [0,2,8,18,20,30,38,42,50,60,66,72,80,90,98,108,116,122,132,140,146,156,162,170,176,186,192,200,210,218],
    [0,4,10,16,24,34,42,52,60,66,76,84,90,96,102,112,114,124,130,136,144,154,156,166,174,184,192,202,210,220],
    [0,10,12,22,24,34,40,46,54,64,66,76,84,94,102,112,120,126,136,144,154,160,166,172,180,190,196,204,214,222],
    [0,2,8,18,24,32,42,50,60,68,78,84,92,98,108,114,122,128,138,144,152,162,170,180,182,192,200,210,218,224],
    [0,10,16,24,34,40,46,54,60,70,76,84,94,102,112,114,124,132,142,150,160,166,172,180,186,192,202,210,216,226],
    [0,4,10,18,28,36,46,48,58,66,76,84,94,100,108,118,120,130,136,144,154,160,168,178,186,196,204,210,220,228],
    [0,8,18,24,32,42,50,60,62,72,78,84,92,98,108,114,122,132,140,150,158,164,174,182,192,200,210,218,228,230],
    [0,6,12,22,24,34,42,52,60,70,76,84,94,96,106,112,120,126,136,144,154,162,172,180,186,196,204,214,222,232],
    [0,10,18,28,36,46,48,58,66,76,84,94,100,108,114,120,130,136,144,154,160,168,178,186,196,204,214,220,226,234],
    [0,8,18,26,36,38,48,56,66,74,84,90,98,108,110,120,126,134,144,150,158,168,176,186,194,200,210,218,228,236],
    [0,10,18,28,36,46,48,58,66,76,84,94,100,108,118,120,130,136,144,154,160,168,178,186,196,204,210,220,228,238]] : List (List ℕ))
    have test : ∀ i ∈ List.range 51, ∃ L ∈ tables, (138+2*i) ∈ L ∧
        (let d := 138+2*i
         L.Nodup ∧ L.length = 30 ∧ 0 ∈ L ∧ d ∈ L ∧ (∀ x ∈ L, x ≤ d) ∧
      L.all (fun x => !(L.any (fun z => decide (x < z))) ||
        L.any (fun y => decide (x < y ∧ y ≤ x + 2*5))) = true ∧
      (∀ p ∈ List.range 31, Nat.Prime p → ∃ r ∈ List.range p, ∀ u ∈ L, u%p ≠ r)) := by
      dsimp only [tables]
      decide +kernel
    obtain ⟨L,_,_,h⟩ := test ((d-138)/2) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [show 138+2*((d-138)/2) = d by omega] at h
    obtain ⟨h0,hc,hd,hm,hg,ha⟩ := checked_list L d h
    exact ⟨_,h0,hc,hd,hm,hg,ha,prime_anchor _ ha⟩
  · rintro ⟨T,h0,hc,hd,hm,hg,ha,_⟩
    exact span T h0 hc ha hg hd hm


/-- A finite inclusion-exclusion certificate at a cube-root cutoff.
There is no requirement to realize a prescribed constellation. -/
def H1 : Prop :=
  ∃ (d : ℕ) (T : Finset ℕ), 138 ≤ d ∧ d ≤ 238 ∧ d%2 = 0 ∧
    0 ∈ T ∧ T.card = 30 ∧ d ∈ T ∧ (∀ u ∈ T, u ≤ d) ∧
    (∀ x ∈ T, (∃ z ∈ T, x < z) → ∃ y ∈ T, x < y ∧ y ≤ x + 10) ∧ (∀ p : ℕ, p.Prime → (T.image (fun u => u%p)).card < p) ∧
    ∃ Y : ℕ,
      let A := (range ((Y+1)^3)).filter (fun t => 113 < t ∧ Y < t ∧
        Y^3 ≤ t+d ∧ t+d < (Y+1)^3 ∧
        ∀ u ∈ T, ∀ p ∈ Nat.primesLE Y, ¬ p ∣ t+u)
      let P := Nat.primesLE (Nat.sqrt ((Y+1)^3))
      let B := fun t : ℕ => P.filter (fun p => ∃ u ∈ T, p*p ≤ t+u ∧ p ∣ t+u)
      (∃ k ≤ 15, 0 < ∑ j ∈ range (2*k+2), (-1 : ℤ)^j *
        ∑ U ∈ P.powersetCard j, ((A.filter (fun t => U ⊆ B t)).card : ℤ))

/-- Odd Bonferroni truncations. The set B t records which constraints
fail at t. Only counts of simultaneous failures through order 2k+1
enter the certificate. -/
def H2 : Prop :=
  ∀ (A P : Finset ℕ) (B : ℕ → Finset ℕ), (∀ t ∈ A, B t ⊆ P) → (∀ t ∈ A, (B t).card ≤ 30) →
    ((∃ t ∈ A, B t = ∅) ↔ (∃ k ≤ 15, 0 < ∑ j ∈ range (2*k+2), (-1 : ℤ)^j *
        ∑ U ∈ P.powersetCard j, ((A.filter (fun t => U ⊆ B t)).card : ℤ)))

lemma moment (A P : Finset ℕ) (B : ℕ → Finset ℕ) (hB : ∀ t ∈ A, B t ⊆ P) (j : ℕ) :
    (∑ U ∈ P.powersetCard j, ((A.filter (fun t => U ⊆ B t)).card : ℤ)) =
    ∑ t ∈ A, (((B t).card.choose j) : ℤ) := by
  simp only [← Finset.sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have he : (P.powersetCard j).filter (fun U => U ⊆ B t) = (B t).powersetCard j := by
    ext U
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (hB _ ht),h.2⟩,h.1⟩⟩
  rw [Finset.sum_boole,he,Finset.card_powersetCard]

theorem bonferroni : H2 := by
  intro A P B hB hc
  let score (k n : ℕ) := ∑ j ∈ range (2*k+2), (-1 : ℤ)^j * (n.choose j : ℤ)
  have hs (k n : ℕ) : score k (n+1) = -(n.choose (2*k+1) : ℤ) := by
    dsimp only [score]
    rw [Int.alternating_sum_range_choose_eq_choose]
    simp [pow_succ,pow_mul]
  have hz (k : ℕ) : score k 0 = 1 := by
    dsimp only [score]
    rw [Finset.sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp
    · intro b _ hb
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < b)]
      simp
  have eq (k : ℕ) : (∑ j ∈ range (2*k+2), (-1 : ℤ)^j *
      ∑ U ∈ P.powersetCard j, ((A.filter (fun t => U ⊆ B t)).card : ℤ)) =
      ∑ t ∈ A, score k (B t).card := by
    simp_rw [moment A P B hB,Finset.mul_sum]
    rw [sum_comm]
  constructor
  · rintro ⟨a,ha,he⟩
    refine ⟨15,by decide,?_⟩
    rw [eq]
    have nonneg (t : ℕ) (ht : t ∈ A) : 0 ≤ score 15 (B t).card := by
      have h := hc t ht
      cases hn : (B t).card with
      | zero => rw [hz]; decide
      | succ n => rw [hs,Nat.choose_eq_zero_of_lt (by omega : n < 2*15+1)]; simp
    exact lt_of_lt_of_le (by rw [he,card_empty,hz]; decide : 0 < score 15 (B a).card)
      (single_le_sum nonneg ha)
  · rintro ⟨k,_,hk⟩
    rw [eq] at hk
    by_contra! h
    apply (not_le.mpr hk)
    apply sum_nonpos
    intro t ht
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ((card_pos.mpr (h t ht)).ne')
    rw [hn,hs]
    simp

/-- Above the cube-root cutoff each surviving composite has precisely
one prime divisor at most its square root. -/
lemma owner {m p Y : ℕ} (hm : 1 < m) (hb : m < (Y+1)^3)
    (hr : ∀ q : ℕ, q.Prime → q ≤ Y → ¬ q ∣ m)
    (hp : p.Prime) (hle : p*p ≤ m) (hd : p ∣ m) : m.minFac = p := by
  have hy : Y+1 ≤ p := by
    by_contra! h
    exact hr p hp (by omega) hd
  obtain ⟨n,he⟩ := hd
  have hpn : p ≤ n := Nat.le_of_mul_le_mul_left (he ▸ hle : p*p ≤ p*n) hp.pos
  have hn : n.Prime := by
    by_contra hc
    have hf := Nat.minFac_prime (by have := hp.two_le; omega : n ≠ 1)
    have hfy : Y+1 ≤ n.minFac := by
      by_contra! h
      apply hr _ hf (by omega)
      rw [he]
      exact dvd_mul_of_dvd_right (Nat.minFac_dvd n) _
    have hg := (Nat.pow_le_pow_left hfy 2).trans (Nat.minFac_sq_le_self
      (by have := hp.two_le; omega) hc)
    rw [he,pow_succ,mul_comm] at hb
    exact (not_le.mpr hb) (Nat.mul_le_mul hg hy)
  have hf := Nat.minFac_prime (show m ≠ 1 by omega)
  have ha := Nat.minFac_le_of_dvd hp.two_le (show p ∣ m from ⟨n,he⟩)
  have hm' : m.minFac ∣ p * n := by rw [← he]; exact Nat.minFac_dvd m
  rcases hf.dvd_mul.mp hm' with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hf hp).mp h
  · have := (Nat.prime_dvd_prime_iff_eq hf hn).mp h
    omega

theorem cube (h : H2) (T : Finset ℕ) (d : ℕ) (hc : T.card = 30)
    (hm : ∀ u ∈ T, u ≤ d) (hd : d ≤ 238) :
    (∃ Y : ℕ,
      let A := (range ((Y+1)^3)).filter (fun t => 113 < t ∧ Y < t ∧
        Y^3 ≤ t+d ∧ t+d < (Y+1)^3 ∧
        ∀ u ∈ T, ∀ p ∈ Nat.primesLE Y, ¬ p ∣ t+u)
      let P := Nat.primesLE (Nat.sqrt ((Y+1)^3))
      let B := fun t : ℕ => P.filter (fun p => ∃ u ∈ T, p*p ≤ t+u ∧ p ∣ t+u)
      (∃ k ≤ 15, 0 < ∑ j ∈ range (2*k+2), (-1 : ℤ)^j *
        ∑ U ∈ P.powersetCard j, ((A.filter (fun t => U ⊆ B t)).card : ℤ))) ↔
    (∃ t > 113, ∀ u ∈ T, Nat.Prime (t+u)) := by
  let A (Y : ℕ) := (range ((Y+1)^3)).filter (fun t => 113 < t ∧ Y < t ∧
        Y^3 ≤ t+d ∧ t+d < (Y+1)^3 ∧
        ∀ u ∈ T, ∀ p ∈ Nat.primesLE Y, ¬ p ∣ t+u)
  let P (Y : ℕ) := Nat.primesLE (Nat.sqrt ((Y+1)^3))
  let B (Y t : ℕ) := (P Y).filter (fun p => ∃ u ∈ T, p*p ≤ t+u ∧ p ∣ t+u)
  have spec (Y : ℕ) := h (A Y) (P Y) (B Y) (fun t _ => filter_subset _ _) (by
    intro t ht
    obtain ⟨_,ht,_,_,hb,hr⟩ := mem_filter.mp ht
    refine le_trans (card_le_card (show B Y t ⊆ T.image (fun u => (t+u).minFac) from ?_))
      (card_image_le.trans hc.le)
    intro p hp
    obtain ⟨hp,u,hu,hle,hp'⟩ := mem_filter.mp hp
    have := hm u hu
    exact mem_image.mpr ⟨u,hu,owner (by omega) (by omega)
      (fun q hq hq' => hr u hu q (Nat.mem_primesLE.mpr ⟨hq',hq⟩))
      (Nat.prime_of_mem_primesLE hp) hle hp'⟩)
  constructor
  · rintro ⟨Y,hy⟩
    obtain ⟨t,ht,he⟩ := (spec Y).mpr hy
    obtain ⟨_,ht,_,_,hb,_⟩ := mem_filter.mp ht
    refine ⟨t,ht,?_⟩
    intro u hu
    by_contra hn
    have hp := Nat.minFac_prime (by omega : t+u ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < t+u) hn
    have := hm u hu
    have hmem : (t+u).minFac ∈ P Y :=
      Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr (by rw [← pow_two]; omega),hp⟩
    have bad : (t+u).minFac ∈ B Y t := mem_filter.mpr
      ⟨hmem,u,hu,by rwa [← pow_two],Nat.minFac_dvd _⟩
    rw [he] at bad
    contradiction
  · rintro ⟨t,ht,hp⟩
    have ht3 : t+d < t^3 := by nlinarith [Nat.mul_le_mul_right t (show 114 ≤ t by omega)]
    have ex : ∃ y : ℕ, t+d < (y+1)^3 := ⟨t-1,by rwa [Nat.sub_add_cancel (by omega)]⟩
    let Y := Nat.find ex
    have hb : t+d < (Y+1)^3 := Nat.find_spec ex
    have hl : Y^3 ≤ t+d := by
      by_cases h0 : Y = 0
      · simp [h0]
      have h' := Nat.find_min ex (show Y-1 < Y by omega)
      rwa [Nat.sub_add_cancel (by omega),not_lt] at h'
    have hy : Y < t := by
      by_contra! h'
      exact not_le.mpr ht3 ((Nat.pow_le_pow_left h' 3).trans hl)
    refine ⟨Y,(spec Y).mp ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),ht,hy,hl,hb,?_⟩,?_⟩⟩
    · intro u hu p hpr
      obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hpr
      exact (Nat.prime_def_lt'.mp (hp u hu)).2 p hprime.two_le (by omega)
    · apply eq_empty_of_forall_notMem
      intro p hpr
      obtain ⟨hpr,u,hu,hs,hdiv⟩ := mem_filter.mp hpr
      have htwo := (Nat.prime_of_mem_primesLE hpr).two_le
      exact (Nat.prime_def_lt'.mp (hp u hu)).2 p htwo (by nlinarith) hdiv


/-- There must be a mark beyond prime i+j, by counting. The last mark
at or below this prime then supplies a successor within ten. -/
theorem bridge (T : Finset ℕ) (h0 : 0 ∈ T) (hc : T.card = 30) (hg : (∀ x ∈ T, (∃ z ∈ T, x < z) → ∃ y ∈ T, x < y ∧ y ≤ x + 10))
    (t : ℕ) (ht : 113 < t) (hp : ∀ u ∈ T, Nat.Prime (t+u)) :
    type_of% @OMA.S_oeis_a402276.main := by
  let p := Nat.nth Nat.Prime
  have mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let idx (u : ℕ) := Nat.count Nat.Prime (t+u)
  have hidx (u : ℕ) (hu : u ∈ T) : p (idx u) = t+u := Nat.nth_count (hp u hu)
  let i := idx 0
  have hi : p i = t := hidx 0 h0
  refine ⟨i,show 113 < p i by omega,?_⟩
  intro j hj
  change p (i+j+1) ≤ p (i+j) + 10
  have lo : t ≤ p (i+j) := hi.ge.trans (mono.monotone (by omega))
  have hbig : ∃ u ∈ T, p (i+j) < t+u := by
    by_contra! h
    have sub : T.image idx ⊆ Icc i (i+j) := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      rw [mem_Icc,← mono.le_iff_le,← mono.le_iff_le (a := idx u),hidx _ hu,hi]
      exact ⟨by omega,h u hu⟩
    have hj' := card_le_card sub
    have hinj : Set.InjOn idx T := by
      intro a ha b hb he
      exact Nat.add_left_cancel ((hidx _ ha).symm.trans ((congrArg p he).trans (hidx _ hb)))
    rw [card_image_iff.mpr hinj,hc,Nat.card_Icc] at hj'
    omega
  let L := T.filter (fun x => t+x ≤ p (i+j))
  have ne : L.Nonempty := ⟨0,mem_filter.mpr ⟨h0,lo⟩⟩
  let x := L.max' ne
  obtain ⟨hx,hx'⟩ := mem_filter.mp (show x ∈ L from L.max'_mem ne)
  obtain ⟨u,hu,hu'⟩ := hbig
  obtain ⟨v,hv,hl,hr⟩ := hg x hx ⟨u,hu,by omega⟩
  have hv' : p (i+j) < t+v := by
    by_contra! hle
    exact (not_le.mpr hl) (L.le_max' _ (mem_filter.mpr ⟨hv,hle⟩))
  rw [← hidx v hv] at hv'
  exact (mono.monotone (show i+j+1 ≤ idx v from mono.lt_iff_lt.mp hv')).trans
    (by rw [hidx v hv]; omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402276.main := by
  rintro ⟨d,T,_,hd,_,h0,hc,_,hm,hg,_,hs⟩ h
  obtain ⟨t,ht,hp⟩ := (cube h T d hc hm hd).mp hs
  exact bridge T h0 hc hg t ht hp

theorem sufficient : H1 → type_of% @OMA.S_oeis_a402276.main :=
  fun h => main h bonferroni



/-- Starting from any actual run, its normalized offsets automatically
pass all the local conditions, and the full sieve count is positive. -/
theorem necessary : (type_of% @OMA.S_oeis_a402276.main) → H1 := by
  rintro ⟨i,hi,hgap⟩
  let p := Nat.nth Nat.Prime
  have mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let t := p i
  change 113 < t at hi
  let f (j : ℕ) := p (i+j) - t
  have he (j : ℕ) : t+f j = p (i+j) :=
    Nat.add_sub_of_le (mono.monotone (by omega : i ≤ i+j))
  have hf : StrictMono f := by
    intro a b h
    have hlt := mono (show i+a < i+b by omega)
    have := he a
    have := he b
    omega
  let T := (range 30).image f
  have hmem (j : ℕ) (hj : j < 30) : f j ∈ T := mem_image.mpr ⟨_,mem_range.mpr hj,rfl⟩
  have hc : T.card = 30 := (card_image_of_injective _ hf.injective).trans (card_range _)
  have h0 : 0 ∈ T := by simpa [f,t] using hmem 0 (by omega)
  have hd := hmem 29 (by omega)
  have hm (u : ℕ) (hu : u ∈ T) : u ≤ f 29 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact hf.monotone (Nat.le_of_lt_succ (mem_range.mp hj))
  have hp (u : ℕ) (hu : u ∈ T) : Nat.Prime (t+u) := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    rw [he]
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have ha : (∀ p : ℕ, p.Prime → (T.image (fun u => u%p)).card < p) := by
    intro q hq
    by_cases h : 30 < q
    · exact lt_of_le_of_lt card_image_le (by omega)
    refine (local_shift_iff T q hq).mpr ⟨t,?_⟩
    intro u hu
    exact (Nat.prime_def_lt'.mp (hp u hu)).2 q hq.two_le (by omega)
  have hg : (∀ x ∈ T, (∃ z ∈ T, x < z) → ∃ y ∈ T, x < y ∧ y ≤ x + 10) := by
    rintro x hx ⟨z,hz,hxz⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hj' := hf.lt_iff_lt.mp (hxz.trans_le (hm z hz))
    refine ⟨_,hmem (j+1) (by omega),hf (by omega),?_⟩
    have h : p (i+(j+1)) ≤ p (i+j)+10 := by
      rw [← Nat.add_assoc]
      exact hgap j hj'
    have := he j
    have := he (j+1)
    omega
  obtain ⟨hl,hu,heven⟩ := span T h0 hc ha hg hd hm
  exact ⟨f 29,T,hl,hu,heven,h0,hc,hd,hm,hg,ha,
    (cube bonferroni T _ hc hm hu).mpr ⟨t,hi,hp⟩⟩

theorem exact_reduction : (type_of% @OMA.S_oeis_a402276.main) ↔ H1 :=
  ⟨necessary,sufficient⟩

end OMA.R_oeis_a402276_R2
