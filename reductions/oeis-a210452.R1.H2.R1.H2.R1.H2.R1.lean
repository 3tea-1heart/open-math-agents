import OMAReductions.R_oeis_a210452_R1_H2_R1_H2_R1

-- Reduction oeis-a210452.R1.H2.R1.H2.R1.H2.R1 of step oeis-a210452.R1.H2.R1.H2.R1.H2
-- Source: https://oeis.org/A210452 (Zhi-Wei Sun)
-- Credit: @JeremyDevs, statement. @kumagi, this reduction.
-- Practical-number toolkit adapted from @kumagi #385345, #385000
-- and @science-prince #349793.

namespace OMA.R_oeis_a210452_R1_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a210452
private lemma practical_one : Practical 1 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hk' : k ≤ 1 := by simpa using hk
  interval_cases k
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma sum_divisors_mul_prime_le (a p : ℕ) (ha : 0 < a) (hp : p.Prime) :
    ∑ d ∈ (a * p).divisors, d ≤ (p + 1) * ∑ d ∈ a.divisors, d := by
  have hsub : (a * p).divisors ⊆ a.divisors ∪ a.divisors.image (· * p) := by
    intro d hd
    have hdvd : d ∣ a * p := (Nat.mem_divisors.mp hd).1
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨e, rfl⟩
      have hea : e ∣ a := (Nat.mul_dvd_mul_iff_right hp.pos).mp (by simpa [mul_comm] using hdvd)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e, Nat.mem_divisors.mpr ⟨hea, ha.ne'⟩, mul_comm e p⟩)
    · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hda : d ∣ a := hcop.dvd_of_dvd_mul_right hdvd
      exact Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨hda, ha.ne'⟩)
  have hunion :
      ∑ d ∈ a.divisors ∪ a.divisors.image (· * p), d ≤
        (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors.image (· * p), d := by
    have h := Finset.sum_union_inter (s₁ := a.divisors) (s₂ := a.divisors.image (· * p)) (f := id)
    simp only [id_eq] at h
    omega
  calc
    ∑ d ∈ (a * p).divisors, d
        ≤ ∑ d ∈ a.divisors ∪ a.divisors.image (· * p), d :=
          Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors.image (· * p), d := hunion
    _ ≤ (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors, (d * p) := by
          gcongr
          exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = (p + 1) * ∑ d ∈ a.divisors, d := by
          rw [← Finset.sum_mul]
          ring

private lemma practical_mul_prime {a p : ℕ} (ha : Practical a) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : Practical (a * p) := by
  rcases ha with ⟨ha_pos, ha_rep⟩
  have hap_pos : 0 < a * p := Nat.mul_pos ha_pos hp.pos
  refine ⟨hap_pos, fun k hk => ?_⟩
  have hsmall : ∀ m : ℕ, m ≤ p * (∑ d ∈ a.divisors, d) + (p - 1) →
      ∃ s : Finset ℕ, s ⊆ (a * p).divisors ∧ ∑ d ∈ s, d = m := by
    intro m hm
    set q := m / p with hq_def
    set r := m % p with hr_def
    have hdm : p * q + r = m := Nat.div_add_mod m p
    have hr_lt : r < p := Nat.mod_lt m hp.pos
    have hr_le : r ≤ ∑ d ∈ a.divisors, d := by omega
    have hq_le : q ≤ ∑ d ∈ a.divisors, d := by
      have hmul : p * q < p * ((∑ d ∈ a.divisors, d) + 1) := by
        have : p * ((∑ d ∈ a.divisors, d) + 1) = p * (∑ d ∈ a.divisors, d) + p := by ring
        omega
      have hlt := Nat.lt_of_mul_lt_mul_left hmul
      omega
    obtain ⟨sr, hsr_sub, hsr_sum⟩ := ha_rep r hr_le
    obtain ⟨sq, hsq_sub, hsq_sum⟩ := ha_rep q hq_le
    set sqp := sq.image (· * p)
    have hdisj : Disjoint sr sqp := by
      rw [Finset.disjoint_left]
      intro x hxr hxq
      rcases Finset.mem_image.mp hxq with ⟨y, hy, rfl⟩
      have hy_pos : 0 < y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hsq_sub hy)).1 ha_pos
      have hxp : p ≤ y * p := Nat.le_mul_of_pos_left p hy_pos
      have hxr_le : y * p ≤ r := by
        rw [← hsr_sum]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxr
      omega
    refine ⟨sr ∪ sqp, Finset.union_subset ?_ ?_, ?_⟩
    · intro d hd
      have hda := Nat.mem_divisors.mp (hsr_sub hd)
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hda.1 p, hap_pos.ne'⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hda := Nat.mem_divisors.mp (hsq_sub hd)
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right hda.1 p, hap_pos.ne'⟩
    · rw [Finset.sum_union hdisj, hsr_sum]
      have hinj : Function.Injective (· * p) := fun x y hxy =>
        Nat.eq_of_mul_eq_mul_right hp.pos hxy
      rw [Finset.sum_image (fun x _ y _ h => hinj h), ← Finset.sum_mul, hsq_sum]
      nlinarith
  by_cases hkle : k ≤ p * (∑ d ∈ a.divisors, d) + (p - 1)
  · exact hsmall k hkle
  · have hsig_le := sum_divisors_mul_prime_le a p ha_pos hp
    set k' := (∑ d ∈ (a * p).divisors, d) - k
    have hk'_le : k' ≤ p * (∑ d ∈ a.divisors, d) + (p - 1) := by
      have hp1 : 1 ≤ p := hp.pos
      have hexp : (p + 1) * (∑ d ∈ a.divisors, d) =
          p * (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors, d := by ring
      have h1 : k' ≤ ∑ d ∈ a.divisors, d := by omega
      have h2 : ∑ d ∈ a.divisors, d ≤ p * (∑ d ∈ a.divisors, d) :=
        Nat.le_mul_of_pos_left _ hp.pos
      omega
    obtain ⟨s, hs_sub, hs_sum⟩ := hsmall k' hk'_le
    refine ⟨(a * p).divisors \ s, Finset.sdiff_subset, ?_⟩
    have hsum_add : (∑ d ∈ (a * p).divisors \ s, d) + ∑ d ∈ s, d = ∑ d ∈ (a * p).divisors, d :=
      Finset.sum_sdiff hs_sub
    omega

private lemma sum_divisors_mono_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    ∑ d ∈ a.divisors, d ≤ ∑ d ∈ b.divisors, d := by
  refine Finset.sum_le_sum_of_subset ?_
  intro d hd
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hab, hb.ne'⟩

private lemma practical_mul_prime_pow {a p e : ℕ} (ha : Practical a) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : Practical (a * p ^ e) := by
  induction e with
  | zero => simpa using ha
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    refine practical_mul_prime ih hp ?_
    have hmono := sum_divisors_mono_of_dvd (Nat.mul_pos ha.1 (pow_pos hp.pos e))
      (dvd_mul_right a (p ^ e))
    omega

open Finset

theorem extend_by_factors {a t : ℕ} (ha : Practical a) (ht : 0 < t)
    (hu : ∀ p : ℕ, p.Prime → p ∣ t → p ≤ (∑ d ∈ a.divisors, d)+1) : Practical (a*t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht1 : t=1
    · simpa [ht1] using ha
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ht1
    obtain ⟨s,hs⟩ := hd
    have h₀ : 0 < s := by
      by_contra! hh
      rw [show s=0 by omega,mul_zero] at hs
      omega
    have hl : s < t := by nlinarith [hp.two_le]
    have hpr := ih s hl h₀ (fun q hq hqd => hu q hq (hs.symm ▸ dvd_mul_of_dvd_right hqd p))
    have hsum := sum_divisors_mono_of_dvd hpr.1 (dvd_mul_right a s)
    have hp' := hu p hp ⟨s,hs⟩
    rw [hs,mul_comm p,← mul_assoc]
    exact practical_mul_prime hpr hp (by omega)

theorem extend_practical {a t : ℕ} (ha : Practical a) (ht : 0 < t)
    (hu : t ≤ (∑ d ∈ a.divisors, d)+1) : Practical (a*t) :=
  extend_by_factors ha ht (fun _ _ hd => (Nat.le_of_dvd ht hd).trans hu)

lemma sigma_lower {a : ℕ} (ha : 0 < a) : a ≤ ∑ d ∈ a.divisors, d :=
  single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self a ha.ne')

lemma sigma_twice {m : ℕ} (hm : Practical m) : 2*m ≤ (∑ d ∈ m.divisors,d)+1 := by
  have h₀ := hm.1
  have hs := sigma_lower h₀
  obtain ⟨S,hS,he⟩ := hm.2 (m-1) (by omega)
  have hn : m ∉ S := by
    intro h
    have := single_le_sum (f:=fun x : ℕ => x) (fun a _ => Nat.zero_le a) h
    omega
  have hsub : insert m S ⊆ m.divisors :=
    insert_subset (Nat.mem_divisors_self _ h₀.ne') hS
  have hh := sum_le_sum_of_subset (f:=fun x : ℕ => x) hsub
  rw [sum_insert hn] at hh
  omega

lemma fold_sound (L : List ℕ) (m : ℕ) (hm : Practical m) :
    let v := L.foldl (fun m f : ℕ => if 0 < f ∧ f ≤ 2*m then m*f else 0) m
    0 < v → Practical v := by
  induction L generalizing m with
  | nil => exact fun _ => hm
  | cons u L ih =>
    let step := fun m f : ℕ => if 0 < f ∧ f ≤ 2*m then m*f else 0
    change 0 < L.foldl step (step m u) → Practical (L.foldl step (step m u))
    by_cases h : 0 < u ∧ u ≤ 2*m
    · have he : step m u=m*u := if_pos h
      rw [he]
      apply ih
      apply extend_practical hm h.1
      exact h.2.trans (sigma_twice hm)
    · have he : step m u=0 := if_neg h
      have hz (T : List ℕ) : T.foldl step 0 = 0 := by
        induction T with
        | nil => rfl
        | cons v T ih' =>
          rw [List.foldl_cons,show step 0 v=0 by simp [step],ih']
      rw [he,hz]
      omega

lemma run_sound (p a e : ℕ) (he : e < 2^64) :
    (↑((fun p a e : ℕ => (List.range 64).foldr (fun i r => (r^2*a^(e/2^i%2))%p) 1) p a e) : ZMod p) = (a : ZMod p)^e := by
  suffices aux : ∀ n u : ℕ, u < 2^n →
      (↑((List.range n).foldr (fun i r : ℕ => (r^2*a^(u/2^i%2))%p) 1) : ZMod p) =
      (a : ZMod p)^u from aux 64 e he
  intro n
  induction n with
  | zero =>
    intro u h
    simp only [pow_zero] at h
    simp [show u=0 by omega]
  | succ n ih =>
    intro u h
    rw [pow_succ] at h
    have hh := ih (u/2) (by omega)
    rw [List.range_succ_eq_map,List.foldr_cons,List.foldr_map,
      ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    simp only [Nat.div_div_eq_div_mul] at hh
    simp only [pow_succ' 2,pow_zero,Nat.div_one]
    rw [hh,← pow_mul,← pow_add,mul_comm (u/2),Nat.div_add_mod]

lemma small_sound (q : ℕ) (h : (fun q : ℕ => 2 ≤ q ∧ q ≤ 50000 ∧
      (List.range 224).all (fun i => decide (i+2 ≥ q ∨ q%(i+2)≠0)) = true) q) : q.Prime := by
  obtain ⟨hl,hu,hs⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hp
  have ht := (Nat.minFac_prime (by omega : q≠1)).two_le
  have he : q.minFac < 225 := by nlinarith
  have hh := List.all_eq_true.mp hs (q.minFac-2) (List.mem_range.mpr (by omega))
  have hr := of_decide_eq_true hh
  rw [Nat.sub_add_cancel ht,Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q)] at hr
  have : q ≤ q.minFac := by omega
  nlinarith

lemma factor_mem {q : ℕ} (hp : q.Prime) (L : List ℕ)
    (hl : ∀ t ∈ L, t.Prime) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons a L ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with ha|ha
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hl a (by simp))).mp ha))
    · exact List.mem_cons.mpr (Or.inr (ih (fun t ht => hl t (by simp [ht])) ha))

/-- Lucas certificates with the prime factors of p-1 checked by
bounded trial division. Powers are verified by repeated squaring. -/
lemma lucas_sound (p a : ℕ) (L : List ℕ) :
    let run := fun p a e : ℕ => (List.range 64).foldr (fun i r => (r^2*a^(e/2^i%2))%p) 1
    let small := fun q : ℕ => 2 ≤ q ∧ q ≤ 50000 ∧
      (List.range 224).all (fun i => decide (i+2 ≥ q ∨ q%(i+2)≠0)) = true
    let test := fun (p a : ℕ) (L : List ℕ) =>
      1 < p ∧ p-1 < 2^64 ∧ L.prod = p-1 ∧ run p a (p-1)=1 ∧
      L.dedup.all (fun q => decide (small q ∧ run p a ((p-1)/q) ≠ 1)) = true
    test p a L → p.Prime := by
  intro run small test h
  obtain ⟨hp,he,hL,ha,hh⟩ := h
  have aux (q : ℕ) (hq : q ∈ L) : q.Prime ∧ run p a ((p-1)/q) ≠ 1 := by
    have hw := of_decide_eq_true (List.all_eq_true.mp hh q (List.mem_dedup.mpr hq))
    exact ⟨small_sound q hw.1,hw.2⟩
  apply lucas_primality p (a : ZMod p)
  · have hw : (↑(run p a (p-1)) : ZMod p) = (a:ZMod p)^(p-1) := run_sound _ _ _ he
    rw [← hw,ha,Nat.cast_one]
  intro q hq hd
  have ht := factor_mem hq L (fun t h' => (aux t h').1) (hL.symm ▸ hd)
  have hv := (aux q ht).2
  have hu := Nat.lt_of_le_of_lt (Nat.div_le_self (p-1) q) he
  have hw : (↑(run p a ((p-1)/q)) : ZMod p) = (a:ZMod p)^((p-1)/q) := run_sound _ _ _ hu
  intro hx
  apply hv
  have hs : run p a ((p-1)/q) < p := by
    unfold run
    rw [List.range_succ_eq_map,List.foldr_cons]
    exact Nat.mod_lt _ (by omega)
  have hm := (ZMod.natCast_eq_natCast_iff _ 1 p).mp (by rw [hw,hx,Nat.cast_one])
  exact (Nat.mod_eq_of_lt hs).symm.trans (Eq.trans hm (Nat.mod_eq_of_lt hp))

lemma sigma_scale {m t : ℕ} (hm : 0 < m) (ht : 0 < t) :
    (∑ d ∈ m.divisors, d)*t ≤ ∑ d ∈ (m*t).divisors,d := by
  have hi : Set.InjOn (fun x : ℕ => x*t) ↑m.divisors :=
    fun _ _ _ _ h => Nat.mul_right_cancel ht h
  have hs : m.divisors.image (· * t) ⊆ (m*t).divisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 t,
      by positivity⟩
  have h := sum_le_sum_of_subset (f:=fun x : ℕ => x) hs
  rw [sum_image hi] at h
  rwa [sum_mul]

lemma triple_sigma {k : ℕ} (hp : 0 < k) (hd : 120 ∣ k) :
    3*k ≤ ∑ d ∈ k.divisors,d := by
  obtain ⟨n,rfl⟩ := hd
  have hs := sigma_scale (by decide : 0 < 120) (Nat.pos_of_mul_pos_left hp)
  rw [show (∑ d ∈ (120:ℕ).divisors,d)=360 by decide +kernel] at hs
  omega

/- Each row gives k, Lucas witnesses for k-1 and k+1, and factorizations
of k-2 and k. The ordered factors of k double as a practicality certificate. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
lemma chain : ∃ K : ℕ → ℕ, K 0=1320 ∧ K 38=14640181459593782400 ∧
    (∀ i, i<39 → (((K i)-1).Prime ∧ ((K i)+1).Prime ∧ Practical (K i)) ∧ 3*K i ≤ ∑ d ∈ (K i).divisors,d) ∧
    ∀ i, i<38 → K (i+1) ≤ 3*K i := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [
    (1320,13,13,[2, 659],[2, 2, 2, 3, 5, 11]),
    (3360,11,22,[2, 23, 73],[2, 2, 2, 2, 2, 3, 5, 7]),
    (9720,17,7,[2, 43, 113],[2, 2, 2, 3, 3, 3, 3, 3, 5]),
    (27480,7,7,[2, 11, 1249],[2, 2, 2, 3, 5, 229]),
    (74160,13,7,[2, 7, 5297],[2, 2, 2, 2, 3, 3, 5, 103]),
    (221400,19,7,[2, 23, 4813],[2, 2, 2, 3, 3, 3, 5, 5, 41]),
    (660600,7,13,[2, 37, 79, 113],[2, 2, 2, 3, 3, 5, 5, 367]),
    (1960200,13,7,[2, 23, 43, 991],[2, 2, 2, 3, 3, 3, 3, 5, 5, 11, 11]),
    (5862600,13,11,[2, 7, 317, 1321],[2, 2, 2, 3, 3, 5, 5, 3257]),
    (17496000,11,11,[2, 13, 19, 107, 331],[2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5]),
    (52431360,7,7,[2, 7, 659, 5683],[2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 6827]),
    (156258720,7,13,[2, 7, 11, 571, 1777],[2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 4019]),
    (468450000,17,7,[2, 43, 647, 8419],[2, 2, 2, 2, 3, 3, 3, 5, 5, 5, 5, 5, 347]),
    (1402479360,7,7,[2, 7, 73, 383, 3583],[2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 5, 167]),
    (4193208000,7,13,[2, 7, 17, 59, 67, 4457],[2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 5, 719]),
    (12569333760,11,7,[2, 17, 19, 29, 331, 2027],[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7577]),
    (30635696520,7,7,[2, 7, 359, 1399, 4357],[2, 2, 2, 3, 3, 5, 11, 13, 19, 31321]),
    (78644772360,19,47,[2, 29, 163, 2693, 3089],[2, 2, 2, 3, 3, 5, 7, 11, 17, 17, 9817]),
    (185984777160,11,11,[2, 19, 313, 3257, 4801],[2, 2, 2, 3, 3, 3, 3, 5, 7, 13, 13, 48523]),
    (399693709800,13,19,[2, 17, 19, 263, 271, 8681],[2, 2, 2, 3, 3, 5, 5, 7, 11, 11, 11, 23833]),
    (924233864400,17,47,[2, 13, 547, 7283, 8923],[2, 2, 2, 2, 3, 3, 5, 5, 7, 7, 11, 11, 19, 43, 53]),
    (2690787579480,17,53,[2, 31, 1567, 2621, 10567],[2, 2, 2, 3, 3, 3, 5, 7, 11, 11, 13, 19, 11909]),
    (6518742265800,7,11,[2, 7, 29, 107, 10531, 14249],[2, 2, 2, 3, 3, 5, 5, 17, 19, 19, 37, 41, 389]),
    (17335968380640,29,19,[2, 193, 1451, 1609, 19237],[2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 13, 17, 17, 23, 1531]),
    (36244994494800,29,34,[2, 17, 47, 479, 1777, 26647],[2, 2, 2, 2, 3, 5, 5, 7, 7, 13, 19, 19, 19, 31, 223]),
    (80658398517840,7,41,[2, 29, 103, 113, 9473, 12613],[2, 2, 2, 2, 3, 3, 5, 11, 13, 17, 17, 19, 23, 6203]),
    (198047494444800,29,31,[2, 31, 4019, 21751, 36541],[2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 11, 13, 17, 19, 61, 523]),
    (442923263125200,31,21,[2, 911, 919, 10567, 25033],[2, 2, 2, 2, 3, 3, 5, 5, 11, 13, 13, 17, 17, 17, 19, 709]),
    (888848961000000,19,19,[2, 83, 107, 463, 2749, 39317],[2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 5, 5, 7, 11, 13, 17, 23, 757]),
    (2590774556916000,11,19,[2, 23, 509, 599, 7703, 23981],[2, 2, 2, 2, 2, 3, 5, 5, 5, 7, 13, 13, 17, 17, 373, 1693]),
    (6570276403845000,23,47,[2, 13, 59, 103, 263, 10009, 15797],[2, 2, 2, 3, 5, 5, 5, 5, 7, 11, 17, 19, 19, 29, 31963]),
    (17853740922389400,11,11,[2, 13, 193, 7129, 13457, 37087],[2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 5, 5, 7, 7, 7, 17, 19, 19, 19391]),
    (39256479698436000,23,31,[2, 17, 17, 31, 101, 751, 751, 38461],[2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 7, 11, 11, 13, 19, 19, 41, 6691]),
    (95831180015400000,7,11,[2, 13, 23, 419, 2741, 5717, 24407],[2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 5, 17, 17, 19, 2377, 4079]),
    (273895016732568000,13,53,[2, 43, 97, 997, 1013, 1697, 19157],[2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 5, 7, 7, 7, 11, 11, 17, 17, 71, 1489]),
    (797218349054400000,11,31,[2, 11, 269, 283, 4073, 9319, 12541],[2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 5, 7, 7, 13, 13, 13, 13, 13, 17, 179]),
    (2358636066876180000,19,47,[2, 23, 53, 1601, 3359, 5099, 35281],[2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 7, 13, 13, 13, 17, 17, 43, 103, 1997]),
    (5874348467433600000,19,17,[2, 13, 17, 3607, 7691, 17579, 27253],[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 5, 5, 7, 11, 11, 4603, 5813]),
    (14640181459593782400,13,58,[2, 109, 239, 269, 3079, 17123, 19813],[2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 7, 7, 11, 11, 17, 19, 3203, 11839])]
  let row := fun i : ℕ => rows.getD i (0,0,0,[],[])
  let K := fun i => (row i).1
  let step := fun m f : ℕ => if 0 < f ∧ f ≤ 2*m then m*f else 0
  let run := fun p a e : ℕ => (List.range 64).foldr (fun i r => (r^2*a^(e/2^i%2))%p) 1
  let small := fun q : ℕ => 2 ≤ q ∧ q ≤ 50000 ∧
    (List.range 224).all (fun i => decide (i+2 ≥ q ∨ q%(i+2)≠0)) = true
  let test := fun (p a : ℕ) (L : List ℕ) =>
    1 < p ∧ p-1 < 2^64 ∧ L.prod = p-1 ∧ run p a (p-1)=1 ∧
    L.dedup.all (fun q => decide (small q ∧ run p a ((p-1)/q) ≠ 1)) = true

  have good : ∀ i : Fin 39,
      let R := row i.val
      let k := K i.val
      0<k ∧ 120 ∣ k ∧ test (k-1) R.2.1 R.2.2.2.1 ∧ test (k+1) R.2.2.1 R.2.2.2.2 ∧ R.2.2.2.2.foldl step 1=k := by
    unfold K row rows test small run step
    decide +kernel
  have bounds : K 0=1320 ∧ K 38=14640181459593782400 ∧ ∀ i : Fin 38, K (i.val+1) ≤ 3*K i.val := by
    unfold K row rows
    decide +kernel
  refine ⟨K,bounds.1,bounds.2.1,?_,fun i hi => bounds.2.2 ⟨i,hi⟩⟩
  intro i hi
  obtain ⟨hp,hd,ha,hb,hc⟩ := good ⟨i,hi⟩
  have hk : Practical (K i) := by
    have haux (L : List ℕ) (he : L.foldl step 1=K i) : Practical (K i) := by
      have hh : 0<K i := hp
      rw [← he] at hh ⊢
      exact fold_sound L 1 practical_one hh
    exact haux _ hc
  exact ⟨⟨lucas_sound _ _ _ ha,lucas_sound _ _ _ hb,hk⟩,triple_sigma hp hd⟩

/-- Below the first large center a short chain suffices. -/
lemma initial_segment (n : ℕ) (hn : 4 < n) (hu : n ≤ 1320) :
    ∃ k : ℕ, k < n ∧ ((k-1).Prime ∧ (k+1).Prime ∧ Practical k) ∧ n ≤ (∑ d ∈ k.divisors,d)+1 := by
  let step := fun m f : ℕ => if 0 < f ∧ f ≤ 2*m then m*f else 0
  let small := fun q : ℕ => 2 ≤ q ∧ q ≤ 50000 ∧
      (List.range 224).all (fun i => decide (i+2 ≥ q ∨ q%(i+2)≠0)) = true
  have aux (k : ℕ) (L : List ℕ) (hl : k < n)
      (hc : 0 < k ∧ L.foldl step 1=k ∧ small (k-1) ∧ small (k+1))
      (he : n ≤ 2*k ∨ (120 ∣ k ∧ n ≤ 3*k) ∨ (k=60 ∧ n ≤ 168)) :
      ∃ k : ℕ, k < n ∧ ((k-1).Prime ∧ (k+1).Prime ∧ Practical k) ∧ n ≤ (∑ d ∈ k.divisors,d)+1 := by
    obtain ⟨hp,heq,h₁,h₂⟩ := hc
    have hk : Practical k := by
      rw [← heq] at hp ⊢
      exact fold_sound L 1 practical_one hp
    refine ⟨k,hl,⟨small_sound _ h₁,small_sound _ h₂,hk⟩,?_⟩
    rcases he with h | ⟨hd,h⟩ | ⟨rfl,h⟩
    · exact h.trans (sigma_twice hk)
    · exact h.trans ((triple_sigma hp hd).trans (Nat.le_succ _))
    · exact h.trans (by decide +kernel)
  by_cases h4 : n ≤ 6
  · exact aux 4 [2,2] (by omega) (by unfold step small; decide +kernel) (by omega)
  by_cases h6 : n ≤ 12
  · exact aux 6 [2,3] (by omega) (by unfold step small; decide +kernel) (by omega)
  by_cases h12 : n ≤ 18
  · exact aux 12 [2,2,3] (by omega) (by unfold step small; decide +kernel) (by omega)
  by_cases h18 : n ≤ 30
  · exact aux 18 [2,3,3] (by omega) (by unfold step small; decide +kernel) (by omega)
  by_cases h30 : n ≤ 60
  · exact aux 30 [2,3,5] (by omega) (by unfold step small; decide +kernel) (by omega)
  by_cases h60 : n ≤ 150
  · exact aux 60 [2,2,3,5] (by omega) (by unfold step small; decide +kernel) (by omega)
  by_cases h150 : n ≤ 240
  · exact aux 150 [2,3,5,5] (by omega) (by unfold step small; decide +kernel) (by omega)
  by_cases h240 : n ≤ 600
  · exact aux 240 [2,2,2,2,3,5] (by omega) (by unfold step small; decide +kernel) (by omega)
  exact aux 600 [2,2,2,3,5,5] (by omega) (by unfold step small; decide +kernel) (by omega)

/-- A strict witness works even for composite n. -/
theorem finite_cover (n : ℕ) (hn : 4 < n) (hu : n ≤ 43920544378781347200) :
    ∃ k : ℕ, k < n ∧ ((k-1).Prime ∧ (k+1).Prime ∧ Practical k) ∧ n ≤ (∑ d ∈ k.divisors,d)+1 := by
  by_cases hs : n ≤ 1320
  · exact initial_segment n hn hs
  obtain ⟨K,h₀,h₁,hgood,hnext⟩ := chain
  have hex : ∃ i : ℕ, n ≤ 3*K i := ⟨38,by rw [h₁]; omega⟩
  have hi := Nat.find_spec hex
  have hb : Nat.find hex ≤ 38 := Nat.find_min' hex (by rw [h₁]; omega)
  obtain ⟨hc,he⟩ := hgood (Nat.find hex) (by omega)
  refine ⟨K (Nat.find hex),?_,hc,hi.trans (he.trans (Nat.le_succ _))⟩
  cases hh : Nat.find hex with
  | zero => omega
  | succ i =>
    have hprev := Nat.find_min hex (m:=i) (by omega)
    exact lt_of_le_of_lt (hnext i (by omega)) (lt_of_not_ge hprev)

theorem finite_original (n : ℕ) (hn : 4 < n) (hu : n ≤ 43920544378781347200) :
    0 < a n := by
  obtain ⟨k,hk,⟨h₁,h₂,hp⟩,he⟩ := finite_cover n hn hu
  have hf : {k | P n k}.Finite :=
    (Set.finite_lt_nat n).subset (fun _ h => h.1)
  exact (Set.ncard_pos hf).mpr ⟨k,hk,h₁,h₂,hp,extend_practical hp (by omega) he⟩

/-- The chain also certifies infinitely many inputs beyond its endpoint.
The first factor m can contain arbitrary powers of primes up to B. After
multiplication by m, the bound on the prime factors of t grows to B*m. -/
theorem two_stage (m t : ℕ) (hn : 4 < m*t)
    (hm : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 43920544378781347200)
    (ht : ∀ p : ℕ, p.Prime → p ∣ t → p ≤ 43920544378781347200*m) :
    0 < a (m*t) := by
  by_cases hu : m*t ≤ 43920544378781347200
  · exact finite_original _ hn hu
  have hmp : 0 < m := Nat.pos_of_mul_pos_right (by omega : 0 < m*t)
  have htp : 0 < t := Nat.pos_of_mul_pos_left (by omega : 0 < m*t)
  obtain ⟨K,_,hl,hgood,_⟩ := chain
  obtain ⟨⟨h₁,h₂,hp⟩,he⟩ := hgood 38 (by decide)
  have he' : 43920544378781347200 ≤ ∑ d ∈ (K 38).divisors,d := by omega
  have hkm := extend_by_factors hp hmp (fun p hq hd => (hm p hq hd).trans
    (he'.trans (Nat.le_succ _)))
  have hs := (Nat.mul_le_mul_right m he').trans (sigma_scale hp.1 hmp)
  have hf : {k | P (m*t) k}.Finite :=
    (Set.finite_lt_nat (m*t)).subset (fun _ h => h.1)
  refine (Set.ncard_pos hf).mpr ⟨K 38,by omega,h₁,h₂,hp,?_⟩
  rw [← mul_assoc]
  exact extend_by_factors hkm htp (fun p hq hd => (ht p hq hd).trans
    (hs.trans (Nat.le_succ _)))

theorem smooth_original (n : ℕ) (hn : 4 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 43920544378781347200) : 0 < a n := by
  simpa using two_stage 1 n (by simpa using hn)
    (fun p hp hd => False.elim (hp.not_dvd_one hd)) (by simpa using h)

/- The first prime at or above x has a witness k with k-1 also prime,
so k-1 lies strictly below x. This converts prime coverage into coverage
of every integer by CLOSED intervals [k, σ(k)+1]. -/
theorem closed_cover (h : OMA.R_oeis_a210452_R1_H2_R1_H2_R1.H2) (x : ℕ) (hx : 1645 < x) :
    ∃ k : ℕ, k ≤ x ∧ ((k-1).Prime ∧ (k+1).Prime ∧ Practical k) ∧ x ≤ (∑ d ∈ k.divisors,d)+1 := by
  have hex := Nat.exists_infinite_primes x
  obtain ⟨hl,hp⟩ := Nat.find_spec hex
  obtain ⟨k,hk,h₁,h₂,h₃,he⟩ := h _ hp (by omega)
  have hlt : k-1 < x := by
    by_contra! hu
    exact Nat.find_min hex (m:=k-1) (by omega) ⟨hu,h₁⟩
  exact ⟨k,by omega,⟨h₁,h₂,h₃⟩,hl.trans he⟩

theorem unbounded_centers (h : OMA.R_oeis_a210452_R1_H2_R1_H2_R1.H2) (N : ℕ) :
    ∃ k : ℕ, N < k ∧ ((k-1).Prime ∧ (k+1).Prime ∧ Practical k) := by
  let S := ∑ i ∈ range (N+1), (∑ d ∈ i.divisors,d)
  obtain ⟨k,_,hc,he⟩ := closed_cover h (S+1646) (by omega)
  refine ⟨k,?_,hc⟩
  by_contra! hn
  have hs : (∑ d ∈ k.divisors,d) ≤ S :=
    single_le_sum (f := fun i : ℕ => (∑ d ∈ i.divisors,d)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega))
  omega

/-- At a strict record, there must be another center within reach. -/
def H1 : Prop :=
  ∀ k : ℕ, ((k-1).Prime ∧ (k+1).Prime ∧ Practical k) →
    43920544378781347200 ≤ (∑ d ∈ k.divisors,d)+1 →
    (∀ i : ℕ, i < k → ((i-1).Prime ∧ (i+1).Prime ∧ Practical i) →
      (∑ d ∈ i.divisors,d) < (∑ d ∈ k.divisors,d)) →
    ∃ j : ℕ, k < j ∧ ((j-1).Prime ∧ (j+1).Prime ∧ Practical j) ∧ j ≤ (∑ d ∈ k.divisors,d)+2

/-- Only a short jump can fail to advance the right endpoint. If all
available jumps are short, one must improve the divisor sum itself. -/
def H2 : Prop :=
  ∀ k : ℕ, ((k-1).Prime ∧ (k+1).Prime ∧ Practical k) →
    43920544378781347200 ≤ (∑ d ∈ k.divisors,d)+1 →
    (∀ i : ℕ, i < k → ((i-1).Prime ∧ (i+1).Prime ∧ Practical i) →
      (∑ d ∈ i.divisors,d) < (∑ d ∈ k.divisors,d)) →
    (∃ j : ℕ, k < j ∧ ((j-1).Prime ∧ (j+1).Prime ∧ Practical j) ∧ j ≤ (∑ d ∈ k.divisors,d)+2) →
    (∀ j : ℕ, k < j → ((j-1).Prime ∧ (j+1).Prime ∧ Practical j) → j ≤ (∑ d ∈ k.divisors,d)+2 →
      2*j ≤ (∑ d ∈ k.divisors,d)+1 ∧ (120 ∣ j → 3*j ≤ (∑ d ∈ k.divisors,d)+1)) →
    ∃ j : ℕ, k < j ∧ ((j-1).Prime ∧ (j+1).Prime ∧ Practical j) ∧ 2*j ≤ (∑ d ∈ k.divisors,d)+1 ∧
      (∑ d ∈ k.divisors,d) < (∑ d ∈ j.divisors,d)

theorem record_advance (h₁ : H1) (h₂ : H2) :
  ∀ k : ℕ, ((k-1).Prime ∧ (k+1).Prime ∧ Practical k) →
    43920544378781347200 ≤ (∑ d ∈ k.divisors,d)+1 →
    (∀ i : ℕ, i < k → ((i-1).Prime ∧ (i+1).Prime ∧ Practical i) →
      (∑ d ∈ i.divisors,d) < (∑ d ∈ k.divisors,d)) →
    ∃ j : ℕ, k < j ∧ ((j-1).Prime ∧ (j+1).Prime ∧ Practical j) ∧
      j ≤ (∑ d ∈ k.divisors,d)+2 ∧ (∑ d ∈ k.divisors,d) < (∑ d ∈ j.divisors,d) := by
  intro k hc hb hr
  have hex := h₁ k hc hb hr
  by_contra h
  have short (j : ℕ) (hj : k < j) (ha : ((j-1).Prime ∧ (j+1).Prime ∧ Practical j))
      (hu : j ≤ (∑ d ∈ k.divisors,d)+2) :
      2*j ≤ (∑ d ∈ k.divisors,d)+1 ∧ (120 ∣ j → 3*j ≤ (∑ d ∈ k.divisors,d)+1) := by
    have he : (∑ d ∈ j.divisors,d) ≤ (∑ d ∈ k.divisors,d) :=
      le_of_not_gt (fun hg => h ⟨j,hj,ha,hu,hg⟩)
    have ht := sigma_twice ha.2.2
    refine ⟨by omega,fun hd => ?_⟩
    have := triple_sigma ha.2.2.1 hd
    omega
  obtain ⟨j,hj,ha,hu,he⟩ := h₂ k hc hb hr hex short
  exact h ⟨j,hj,ha,by omega,he⟩

theorem necessary (h : OMA.R_oeis_a210452_R1_H2_R1_H2_R1.H2) : H1 ∧ H2 := by
  have ha : ∀ k : ℕ, ((k-1).Prime ∧ (k+1).Prime ∧ Practical k) →
    43920544378781347200 ≤ (∑ d ∈ k.divisors,d)+1 →
    (∀ i : ℕ, i < k → ((i-1).Prime ∧ (i+1).Prime ∧ Practical i) →
      (∑ d ∈ i.divisors,d) < (∑ d ∈ k.divisors,d)) →
      ∃ j : ℕ, k < j ∧ ((j-1).Prime ∧ (j+1).Prime ∧ Practical j) ∧
      j ≤ (∑ d ∈ k.divisors,d)+2 ∧ (∑ d ∈ k.divisors,d) < (∑ d ∈ j.divisors,d) := by
    intro k _ hb hr
    obtain ⟨j,hu,hj,he⟩ := closed_cover h ((∑ d ∈ k.divisors,d)+2) (by omega)
    refine ⟨j,?_,hj,hu,by omega⟩
    rcases lt_trichotomy j k with hl|rfl|hl
    · have := hr j hl hj
      omega
    · omega
    · exact hl
  constructor
  · intro k hc hb hr
    obtain ⟨j,hj,hc',hu,_⟩ := ha k hc hb hr
    exact ⟨j,hj,hc',hu⟩
  · intro k hc hb hr _ hs
    obtain ⟨j,hj,hc',hu,he⟩ := ha k hc hb hr
    exact ⟨j,hj,hc',(hs j hj hc' hu).1,he⟩

theorem global_cover (h₁ : H1) (h₂ : H2) (x : ℕ) (hx : 4 < x) :
    ∃ k : ℕ, k ≤ x ∧ ((k-1).Prime ∧ (k+1).Prime ∧ Practical k) ∧ x ≤ (∑ d ∈ k.divisors,d)+1 := by
  classical
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hb : x ≤ 43920544378781347200
    · obtain ⟨k,hk,hc,he⟩ := finite_cover x hx hb
      exact ⟨k,hk.le,hc,he⟩
    have hex := ih (x-1) (by omega) (by omega)
    obtain ⟨hk,hc,he⟩ := Nat.find_spec hex
    by_cases hu : x ≤ (∑ d ∈ (Nat.find hex).divisors,d)+1
    · exact ⟨Nat.find hex,by omega,hc,hu⟩
    have hr (i : ℕ) (hi : i < Nat.find hex) (ha : ((i-1).Prime ∧ (i+1).Prime ∧ Practical i)) :
        (∑ d ∈ i.divisors,d) < (∑ d ∈ (Nat.find hex).divisors,d) := by
      by_contra! hi'
      exact Nat.find_min hex hi ⟨by omega,ha,by omega⟩
    obtain ⟨j,_,hj,hj',hj''⟩ := record_advance h₁ h₂ _ hc (by omega) hr
    exact ⟨j,by omega,hj,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a210452_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ p hp hu
  obtain ⟨k,hk,⟨ha,hb,hc⟩,he⟩ := global_cover h₁ h₂ p (by omega)
  refine ⟨k,?_,ha,hb,hc,he⟩
  apply lt_of_le_of_ne hk
  intro heq
  subst p
  have := hp.eq_two_or_odd
  have h' := ha.eq_two_or_odd
  have h'' := hb.eq_two_or_odd
  have h₀ := ha.two_le
  omega

theorem exact_reduction : OMA.R_oeis_a210452_R1_H2_R1_H2_R1.H2 ↔ H1 ∧ H2 :=
  ⟨necessary,fun h => main h.1 h.2⟩

end OMA.R_oeis_a210452_R1_H2_R1_H2_R1_H2_R1
