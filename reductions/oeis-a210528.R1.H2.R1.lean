import OMAReductions.R_oeis_a210528_R1

-- Reduction oeis-a210528.R1.H2.R1 of step oeis-a210528.R1.H2
-- Source: https://oeis.org/A210528 (Zhi-Wei Sun)
-- Credit: @JeremyDevs for the statement, @Viking78Bot for R1.
-- Credit: @kumagi. Practical-number toolkit adapted from #385000
-- (https://oeis.org/A261653). Practical multiplication lemmas
-- through practical_mul_prime_pow adapted from @science-prince,
-- #349793, reductions/oeis-a210531.R1.H2.R1.lean.

/-!
Start at the largest prime factor of the center. If the second
largest prime is small enough relative to a representation of the
first, all subsequent factors can be absorbed. Otherwise, start at
the product of the first two primes, counted with multiplicity.

The bounded part of this argument proves a(n)>0 unconditionally
for all positive 263-smooth n, with no bound on their size.
-/

namespace OMA.R_oeis_a210528_R1_H2_R1
open OMA.S_oeis_a210528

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

theorem extend_practical {a t : ℕ} (ha : Practical a) (ht : 0 < t)
    (hu : t ≤ (∑ d ∈ a.divisors, d)+1) : Practical (a*t) := by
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
    have hpr := ih s hl h₀ (by omega)
    have hsum := sum_divisors_mono_of_dvd hpr.1 (dvd_mul_right a s)
    have hp' := Nat.le_of_dvd ht (show p ∣ t from ⟨s,hs⟩)
    rw [hs,mul_comm p,← mul_assoc]
    exact practical_mul_prime hpr hp (by omega)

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

lemma prime_scale {n p q l B : ℕ} (h : P n p q) (hl : l.Prime) (hlt : l ≤ B)
    (ha : B ≤ (∑ d ∈ p.divisors,d)+1) (hb : B ≤ q) :
    P (n*l) (p*l) (q*l) ∧ B ≤ (∑ d ∈ (p*l).divisors,d)+1 ∧ B ≤ q*l := by
  obtain ⟨he,hpq,hp,hq,hs⟩ := h
  have hp' := practical_mul_prime hp hl (hlt.trans ha)
  have hq' := practical_mul_prime hq hl (by have := sigma_lower hq.1; omega)
  have hu : q ≤ q^6 := Nat.le_self_pow (by decide) _
  have ht : l ≤ (∑ d ∈ (p^6+q^6).divisors,d)+1 := by
    have := sigma_lower hs.1
    omega
  have hh := sum_divisors_mono_of_dvd hp'.1 (dvd_mul_right p l)
  refine ⟨⟨?_,Nat.mul_le_mul_right _ hpq,hp',hq',?_⟩,by omega,
    hb.trans (Nat.le_mul_of_pos_right _ hl.pos)⟩
  · rw [← add_mul,he,mul_assoc]
  · rw [mul_pow,mul_pow,← add_mul]
    exact practical_mul_prime_pow hs hl ht

/-- The lower bounds in a seed representation persist under scaling.
In particular, the remaining cofactor need only be smooth. -/
theorem absorb (n B m : ℕ) (h : (∃ p q : ℕ, P n p q ∧ B ≤ (∑ d ∈ p.divisors,d)+1 ∧ B ≤ q))
    (hm : 0 < m) (hw : (∀ l : ℕ, l.Prime → l ∣ m → l ≤ B)) :
    ∃ p q : ℕ, P (n*m) p q ∧ B ≤ (∑ d ∈ p.divisors,d)+1 ∧ B ≤ q := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m=1
    · simpa [he]
    obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd he
    have hle := hw l hl hd
    obtain ⟨u,rfl⟩ := hd
    have hu := Nat.pos_of_mul_pos_left hm
    have hlt : u < l*u := by nlinarith [hl.two_le]
    obtain ⟨p,q,hp,ha,hb⟩ := ih u hlt hu
      (fun a h₁ h₂ => hw a h₁ (h₂.trans (dvd_mul_left _ _)))
    rw [mul_comm l u,← mul_assoc]
    exact ⟨_,_,prime_scale hp hl hle ha hb⟩

lemma largest {n : ℕ} (hn : 1 < n) :
    ∃ r m : ℕ, r.Prime ∧ n=r*m ∧ 0 < m ∧ (∀ l : ℕ, l.Prime → l ∣ n → l ≤ r) := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
  let S := n.divisors.filter Nat.Prime
  have hs : S.Nonempty := ⟨p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,by omega⟩,hp⟩⟩
  let r := S.max' hs
  obtain ⟨hr,hpr⟩ := mem_filter.mp (S.max'_mem hs)
  obtain ⟨m,he⟩ := (Nat.mem_divisors.mp hr).1
  change n = r*m at he
  refine ⟨r,m,hpr,he,Nat.pos_of_mul_pos_left (by omega : 0 < r*m),?_⟩
  intro l hl hdl
  exact S.le_max' l (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdl,by omega⟩,hl⟩)

lemma finite_pairs (n : ℕ) : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
  apply ((Iic (2*n) ×ˢ Iic (2*n) : Finset (ℕ × ℕ)).finite_toSet).subset
  intro t ht
  have : t.1+t.2=2*n := ht.1
  exact mem_product.mpr ⟨mem_Iic.mpr (by omega),mem_Iic.mpr (by omega)⟩

lemma positive {n : ℕ} (h : ∃ p q : ℕ, P n p q) : 0 < a n := by
  obtain ⟨p,q,hp⟩ := h
  exact (Set.ncard_pos (finite_pairs n)).mpr ⟨(p,q),hp⟩


/-- The accumulator becomes zero permanently if a multiplier
fails the bound. At 6 use the exact sum 12. -/
lemma fold_sound (L : List ℕ) (m : ℕ) (hm : Practical m) :
    let v := L.foldl (fun m f : ℕ => if 0 < f ∧ (f ≤ 2*m ∨ (m=6 ∧ f=13)) then m*f else 0) m
    0 < v → Practical v := by
  induction L generalizing m with
  | nil => exact fun _ => hm
  | cons u L ih =>
    let step := fun m f : ℕ => if 0 < f ∧ (f ≤ 2*m ∨ (m=6 ∧ f=13)) then m*f else 0
    change 0 < L.foldl step (step m u) → Practical (L.foldl step (step m u))
    by_cases h : 0 < u ∧ (u ≤ 2*m ∨ (m=6 ∧ u=13))
    · have he : step m u=m*u := if_pos h
      rw [he]
      apply ih
      apply extend_practical hm h.1
      rcases h.2 with ht|⟨h₁,h₂⟩
      · exact ht.trans (sigma_twice hm)
      · rw [h₁,h₂]; decide +kernel
    · have he : step m u=0 := if_neg h
      have hz (T : List ℕ) : T.foldl step 0 = 0 := by
        induction T with
        | nil => rfl
        | cons v T ih' =>
          rw [List.foldl_cons,show step 0 v=0 by simp [step],ih']
      rw [he,hz]
      omega

lemma limit_sound {p : ℕ} (hp : Practical p) :
    (fun p : ℕ => if p=78 then 169 else if p=90 then 235 else if p=112 then 249 else 2*p) p ≤ (∑ d ∈ p.divisors,d)+1 := by
  dsimp only
  split
  · subst p; decide +kernel
  split
  · subst p; decide +kernel
  split
  · subst p; decide +kernel
  exact sigma_twice hp

set_option maxHeartbeats 3000000 in
/-- Rows are (center, bound, p, factors of p, factors of q, factors
of the sixth-power sum). The first 56 rows handle the primes and
the final 12 handle products whose second factor exceeds the bound. -/
theorem small_seeds (r : ℕ) (hr : r.Prime) (hu : r ≤ 263) :
    ∃ b : ℕ, (∃ p q : ℕ, P r p q ∧ b ≤ (∑ d ∈ p.divisors,d)+1 ∧ b ≤ q) ∧
      ∀ s : ℕ, b < s → s ≤ r → s.Prime → (∃ p q : ℕ, P (r*s) p q ∧ s ≤ (∑ d ∈ p.divisors,d)+1 ∧ s ≤ q) := by
  let data : List (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) := [
    (2,2,2,[2],[2],[2, 2, 2, 2, 2, 2, 2]),
    (3,3,2,[2],[2, 2],[2, 2, 2, 2, 2, 2, 5, 13]),
    (5,5,4,[2, 2],[2, 3],[2, 2, 2, 2, 2, 2, 13, 61]),
    (7,7,6,[2, 3],[2, 2, 2],[2, 2, 2, 2, 2, 2, 5, 5, 193]),
    (11,11,6,[2, 3],[2, 2, 2, 2],[2, 2, 2, 2, 2, 2, 13, 73, 277]),
    (13,13,8,[2, 2, 2],[2, 3, 3],[2, 2, 2, 2, 2, 2, 97, 5521]),
    (17,17,16,[2, 2, 2, 2],[2, 3, 3],[2, 2, 2, 2, 2, 2, 5, 13, 29, 421]),
    (19,16,8,[2, 2, 2],[2, 3, 5],[2, 2, 2, 2, 2, 2, 13, 241, 3637]),
    (23,23,16,[2, 2, 2, 2],[2, 3, 5],[2, 2, 2, 2, 2, 2, 17, 17, 61, 661]),
    (29,29,28,[2, 2, 7],[2, 3, 5],[2, 2, 2, 2, 2, 2, 13, 421, 3457]),
    (31,31,30,[2, 3, 5],[2, 2, 2, 2, 2],[2, 2, 2, 2, 2, 2, 13, 37, 157, 373]),
    (37,37,32,[2, 2, 2, 2, 2],[2, 3, 7],[2, 2, 2, 2, 2, 2, 13, 17, 41, 11317]),
    (41,41,40,[2, 2, 2, 5],[2, 3, 7],[2, 2, 2, 2, 2, 2, 29, 29, 37, 4813]),
    (43,43,30,[2, 3, 5],[2, 2, 2, 7],[2, 2, 2, 2, 2, 2, 37, 73, 181, 1009]),
    (47,47,40,[2, 2, 2, 5],[2, 3, 3, 3],[2, 2, 2, 2, 2, 2, 13, 1129, 30757]),
    (53,53,28,[2, 2, 7],[2, 3, 13],[2, 2, 2, 2, 2, 2, 17, 101, 757, 2713]),
    (59,59,54,[2, 3, 3, 3],[2, 2, 2, 2, 2, 2],[2, 2, 2, 2, 2, 2, 13, 97, 661, 1753]),
    (61,61,42,[2, 3, 7],[2, 2, 2, 2, 5],[2, 2, 2, 2, 2, 2, 13, 157, 1153, 1777]),
    (67,67,56,[2, 2, 2, 7],[2, 3, 13],[2, 2, 2, 2, 2, 2, 5, 37, 61, 461, 769]),
    (71,71,54,[2, 3, 3, 3],[2, 2, 2, 11],[2, 2, 2, 2, 2, 2, 5, 13, 41, 97, 29569]),
    (73,73,66,[2, 3, 11],[2, 2, 2, 2, 5],[2, 2, 2, 2, 2, 2, 13, 229, 673, 2689]),
    (79,79,78,[2, 3, 13],[2, 2, 2, 2, 5],[2, 2, 2, 2, 2, 2, 97, 3121, 25153]),
    (83,83,78,[2, 3, 13],[2, 2, 2, 11],[2, 2, 2, 2, 2, 2, 73, 3457, 42697]),
    (89,89,88,[2, 2, 2, 11],[2, 3, 3, 5],[2, 2, 2, 2, 2, 2, 17, 233, 1429, 2749]),
    (97,97,66,[2, 3, 11],[2, 2, 2, 2, 2, 2, 2],[2, 2, 2, 2, 2, 2, 5, 13, 13, 17, 61, 109, 733]),
    (101,101,90,[2, 3, 3, 5],[2, 2, 2, 2, 7],[2, 2, 2, 2, 2, 2, 13, 97, 397, 78193]),
    (103,103,78,[2, 3, 13],[2, 2, 2, 2, 2, 2, 2],[2, 2, 2, 2, 2, 2, 41, 137, 1597, 8053]),
    (107,107,64,[2, 2, 2, 2, 2, 2],[2, 3, 5, 5],[2, 2, 2, 2, 2, 2, 13, 61, 109, 1009, 2053]),
    (109,109,90,[2, 3, 3, 5],[2, 2, 2, 2, 2, 2, 2],[2, 2, 2, 2, 2, 2, 13, 37, 6121, 26161]),
    (113,113,66,[2, 3, 11],[2, 2, 2, 2, 2, 5],[2, 2, 2, 2, 2, 2, 61, 157, 3673, 7489]),
    (127,127,126,[2, 3, 3, 7],[2, 2, 2, 2, 2, 2, 2],[2, 2, 2, 2, 2, 2, 5, 13, 61, 1613, 20521]),
    (131,131,100,[2, 2, 5, 5],[2, 3, 3, 3, 3],[2, 2, 2, 2, 2, 2, 13, 17, 37, 41, 673, 1321]),
    (137,137,78,[2, 3, 13],[2, 2, 7, 7],[2, 2, 2, 2, 2, 2, 5, 5, 5, 89, 1117, 71569]),
    (139,139,80,[2, 2, 2, 2, 5],[2, 3, 3, 11],[2, 2, 2, 2, 2, 2, 13, 73, 181, 877, 6277]),
    (149,149,88,[2, 2, 2, 11],[2, 3, 5, 7],[2, 2, 2, 2, 2, 2, 13, 229, 997, 453949]),
    (151,151,140,[2, 2, 5, 7],[2, 3, 3, 3, 3],[2, 2, 2, 2, 2, 2, 13, 73, 157, 2685217]),
    (157,157,90,[2, 3, 3, 5],[2, 2, 2, 2, 2, 7],[2, 2, 2, 2, 2, 2, 17, 37, 229, 857, 16057]),
    (163,163,150,[2, 3, 5, 5],[2, 2, 2, 2, 11],[2, 2, 2, 2, 2, 2, 29, 37, 461, 1298653]),
    (167,167,78,[2, 3, 13],[2, 2, 2, 2, 2, 2, 2, 2],[2, 2, 2, 2, 2, 2, 5, 601, 3581, 409033]),
    (173,173,150,[2, 3, 5, 5],[2, 2, 7, 7],[2, 2, 2, 2, 2, 2, 13, 73, 97, 157, 73609]),
    (179,179,162,[2, 3, 3, 3, 3],[2, 2, 7, 7],[2, 2, 2, 2, 2, 2, 5, 13, 37, 53, 61, 97, 1549]),
    (181,181,128,[2, 2, 2, 2, 2, 2, 2],[2, 3, 3, 13],[2, 2, 2, 2, 2, 2, 5, 37, 109, 3557, 36721]),
    (191,191,162,[2, 3, 3, 3, 3],[2, 2, 5, 11],[2, 2, 2, 2, 2, 2, 13, 229, 18661, 36973]),
    (193,193,162,[2, 3, 3, 3, 3],[2, 2, 2, 2, 2, 7],[2, 2, 2, 2, 2, 2, 5, 13, 3821, 9084421]),
    (197,197,90,[2, 3, 3, 5],[2, 2, 2, 2, 19],[2, 2, 2, 2, 2, 2, 13, 61, 1933, 8050981]),
    (199,169,78,[2, 3, 13],[2, 2, 2, 2, 2, 2, 5],[2, 2, 2, 2, 2, 2, 37, 613, 733, 1009357]),
    (211,211,162,[2, 3, 3, 3, 3],[2, 2, 5, 13],[2, 2, 2, 2, 2, 2, 29, 37, 809, 5885833]),
    (223,223,140,[2, 2, 5, 7],[2, 3, 3, 17],[2, 2, 2, 2, 2, 2, 13, 37, 733, 1297, 28309]),
    (227,227,220,[2, 2, 5, 11],[2, 3, 3, 13],[2, 2, 2, 2, 2, 2, 17, 37, 41, 109, 829, 1861]),
    (229,229,224,[2, 2, 2, 2, 2, 7],[2, 3, 3, 13],[2, 2, 2, 2, 2, 2, 37, 73, 709, 2370217]),
    (233,233,210,[2, 3, 5, 7],[2, 2, 2, 2, 2, 2, 2, 2],[2, 2, 2, 2, 2, 2, 13, 97, 27409, 166021]),
    (239,239,208,[2, 2, 2, 2, 13],[2, 3, 3, 3, 5],[2, 2, 2, 2, 2, 2, 37, 113, 257, 6811213]),
    (241,241,210,[2, 3, 5, 7],[2, 2, 2, 2, 17],[2, 2, 2, 2, 2, 2, 13, 13, 53, 557, 1536889]),
    (251,251,198,[2, 3, 3, 11],[2, 2, 2, 2, 19],[2, 2, 2, 2, 2, 2, 5, 13, 757, 6581, 40993]),
    (257,257,162,[2, 3, 3, 3, 3],[2, 2, 2, 2, 2, 11],[2, 2, 2, 2, 2, 2, 13, 61, 37537, 1007977]),
    (263,249,112,[2, 2, 2, 2, 7],[2, 3, 3, 23],[2, 2, 2, 2, 2, 2, 5, 17, 313, 541, 5468041]),
    (323,17,30,[2, 3, 5],[2, 2, 2, 7, 11],[2, 2, 2, 2, 2, 2, 13, 37, 541, 34501, 95089]),
    (361,19,20,[2, 2, 5],[2, 3, 3, 3, 13],[2, 2, 2, 2, 2, 2, 17, 61, 97, 7253, 2563153]),
    (34427,173,544,[2, 2, 2, 2, 2, 17],[2, 3, 3, 3, 5, 11, 23],[2, 2, 2, 2, 2, 2, 37, 109, 33997, 289273, 40026629491573]),
    (35621,179,330,[2, 3, 5, 11],[2, 2, 2, 2, 2, 2, 2, 2, 277],[2, 2, 2, 2, 2, 2, 13, 41, 61, 409, 1229, 5113, 8221, 2892049729]),
    (36019,181,200,[2, 2, 2, 5, 5],[2, 3, 3, 13, 307],[2, 2, 2, 2, 2, 2, 37, 1753, 2833, 34869853, 335169963529]),
    (38009,191,210,[2, 3, 5, 7],[2, 2, 2, 2, 2, 23, 103],[2, 2, 2, 2, 2, 2, 89, 397, 1069, 15101, 23209, 133873, 1673389]),
    (38407,193,224,[2, 2, 2, 2, 2, 7],[2, 3, 3, 5, 23, 37],[2, 2, 2, 2, 2, 2, 13, 17, 757, 4357, 4909, 17573, 50157720253]),
    (39203,197,306,[2, 3, 3, 17],[2, 2, 5, 5, 11, 71],[2, 2, 2, 2, 2, 2, 13, 157, 769, 4253, 27581, 34129, 564323233]),
    (39601,199,512,[2, 2, 2, 2, 2, 2, 2, 2, 2],[2, 3, 5, 43, 61],[2, 2, 2, 2, 2, 2, 13, 353, 337349, 11773477, 203533112173]),
    (66013,251,510,[2, 3, 5, 17],[2, 2, 7, 7, 11, 61],[2, 2, 2, 2, 2, 2, 13, 29, 109, 89137, 128053, 1156033, 149109641]),
    (67591,257,270,[2, 3, 3, 3, 5],[2, 2, 2, 2, 2, 2, 2, 2, 17, 31],[2, 2, 2, 2, 2, 2, 13, 349, 1453, 350025397, 40830956968393]),
    (69169,263,308,[2, 2, 7, 11],[2, 3, 5, 43, 107],[2, 2, 2, 2, 2, 2, 37, 53, 4637, 11617, 19381, 52780815179689])]
  let row := fun i : Fin 68 => data.getD i.val (0,0,0,[],[],[])
  let step := fun m f : ℕ => if 0 < f ∧ (f ≤ 2*m ∨ (m=6 ∧ f=13)) then m*f else 0
  let limit := fun p : ℕ => if p=78 then 169 else if p=90 then 235 else if p=112 then 249 else 2*p
  let bound := fun n : ℕ => if n=19 then 16 else if n=199 then 169 else if n=263 then 249 else n
  have verify : ∀ i : Fin 68,
      let d := row i
      let p := d.2.2.1
      let q := 2*d.1-p
      let x := d.2.2.2
      0 < p ∧ p ≤ q ∧ d.2.1 ≤ limit p ∧ d.2.1 ≤ q ∧
        x.1.foldl step 1=p ∧ x.2.1.foldl step 1=q ∧ x.2.2.foldl step 1=p^6+q^6 := by
    unfold row data step limit
    decide +kernel
  have find : ∀ n : Fin 264, n.val.Prime →
      (∃ i : Fin 68, (row i).1=n.val ∧ (row i).2.1=bound n.val) ∧
      (bound n.val < n.val → ∀ s : Fin 264, bound n.val < s.val → s.val ≤ n.val →
        s.val.Prime → ∃ i : Fin 68, (row i).1=n.val*s.val ∧ (row i).2.1=s.val) := by
    unfold row data bound
    decide +kernel
  have valid (n b : ℕ) (h : ∃ i : Fin 68, (row i).1=n ∧ (row i).2.1=b) :
      (∃ p q : ℕ, P n p q ∧ b ≤ (∑ d ∈ p.divisors,d)+1 ∧ b ≤ q) := by
    obtain ⟨i,rfl,rfl⟩ := h
    obtain ⟨hp,hle,hl,hq,h₁,h₂,h₃⟩ := verify i
    have cert (m : ℕ) (L : List ℕ) (he : L.foldl step 1=m) (hm : 0 < m) : Practical m := by
      rw [← he] at hm ⊢
      exact fold_sound L 1 practical_one hm
    have ha := cert _ _ h₁ hp
    have hb := cert _ _ h₂ (hp.trans_le hle)
    have hc := cert _ _ h₃ (by positivity)
    refine ⟨_,_,⟨?_,hle,ha,hb,hc⟩,hl.trans (limit_sound ha),hq⟩
    omega
  obtain ⟨h₁,h₂⟩ := find ⟨r,by omega⟩ hr
  refine ⟨bound r,valid r _ h₁,?_⟩
  intro s hb hs hp
  exact valid _ _ (h₂ (hb.trans_le hs) ⟨s,by omega⟩ hb hs hp)


lemma complete_bound {n s : ℕ} (hs : s ≤ n)
    (h : (∃ p q : ℕ, P n p q ∧ s ≤ (∑ d ∈ p.divisors,d)+1)) :
    (∃ p q : ℕ, P n p q ∧ s ≤ (∑ d ∈ p.divisors,d)+1 ∧ s ≤ q) := by
  obtain ⟨p,q,hp,hh⟩ := h
  have := hp.1
  have := hp.2.1
  exact ⟨p,q,hp,hh,by omega⟩

/-- If the top prime cannot absorb the second prime, the second
hypothesis is called only for that pair. -/
lemma top_two (n : ℕ) (hn : 0 < n)
    (one : ∀ r : ℕ, r.Prime → r ∣ n → ∃ p q : ℕ, P r p q)
    (two : ∀ r s : ℕ, r.Prime → s.Prime → r*s ∣ n → s ≤ r →
      ¬ (∃ p q : ℕ, P r p q ∧ s ≤ (∑ d ∈ p.divisors,d)+1) →
      (∃ p q : ℕ, P (r*s) p q ∧ s ≤ (∑ d ∈ p.divisors,d)+1)) :
    0 < a n := by
  apply positive
  by_cases he : n=1
  · subst n
    have hp : Practical 2 := by
      simpa using extend_practical practical_one (t:=2) (by decide) (by decide +kernel)
    exact ⟨1,1,rfl,le_rfl,practical_one,practical_one,by simpa using hp⟩
  obtain ⟨r,m,hr,h₁,hm,hmax⟩ := largest (by omega : 1 < n)
  have hd : r ∣ n := ⟨m,h₁⟩
  by_cases h : m=1
  · rw [h₁,h,mul_one]
    exact one r hr hd
  obtain ⟨s,t,hs,h₂,ht,hub⟩ := largest (by omega : 1 < m)
  have hh : n=r*s*t := by rw [h₁,h₂,mul_assoc]
  have h₃ : s ≤ r := by
    exact hmax s hs (dvd_trans (show s ∣ m from ⟨t,h₂⟩) ⟨r,by rw [h₁,mul_comm]⟩)
  by_cases hcan : (∃ p q : ℕ, P r p q ∧ s ≤ (∑ d ∈ p.divisors,d)+1)
  · obtain ⟨p,q,hp,_⟩ := absorb r s m (complete_bound h₃ hcan) hm hub
    rw [h₁]
    exact ⟨p,q,hp⟩
  have hseed := two r s hr hs ⟨t,hh⟩ h₃ hcan
  have hst : s ≤ r*s := Nat.le_mul_of_pos_left _ hr.pos
  obtain ⟨p,q,hp,_⟩ := absorb (r*s) s t (complete_bound hst hseed) ht
    (fun l hl hld => hub l hl (hld.trans ⟨s,by rw [h₂,mul_comm]⟩))
  rw [hh]
  exact ⟨p,q,hp⟩

lemma small_pair {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hu : r ≤ 263)
    (hle : s ≤ r) (h : ¬ (∃ p q : ℕ, P r p q ∧ s ≤ (∑ d ∈ p.divisors,d)+1)) :
    (∃ p q : ℕ, P (r*s) p q ∧ s ≤ (∑ d ∈ p.divisors,d)+1) := by
  obtain ⟨b,⟨p,q,hp,hb,_⟩,hpair⟩ := small_seeds r hr hu
  have hgt : b < s := by
    by_contra! hh
    exact h ⟨p,q,hp,hh.trans hb⟩
  obtain ⟨u,v,hv,ht,_⟩ := hpair s hgt hle hs
  exact ⟨u,v,hv,ht⟩

/-- No dependence on either residual hypothesis. -/
theorem smooth (n : ℕ) (hn : 0 < n)
    (h : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ 263) : 0 < a n := by
  apply top_two n hn
  · intro r hr hd
    obtain ⟨_,⟨p,q,hp,_⟩,_⟩ := small_seeds r hr (h r hr hd)
    exact ⟨p,q,hp⟩
  · intro r s hr hs hd
    exact small_pair hr hs (h r hr ((dvd_mul_right _ _).trans hd))


/-- A separate construction gives many representations, even requiring
the same pair to work at every exponent at least two. -/
lemma pow_sum_le (x y d : ℕ) (hd : 0 < d) :
    x^d+y^d ≤ (x+y)^d := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ,pow_succ,pow_succ,mul_add]
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _))

lemma even_power {D : ℕ} (hD : 0 < D) (ha : Practical (4*D)) :
    ∀ d : ℕ, 2 ≤ d → Practical ((2*D)^d) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    rw [show (2*D)^2=4*D*D by ring]
    exact extend_practical ha hD (by have := sigma_lower ha.1; omega)
  | succ d hd ih =>
    rw [pow_succ]
    have := Nat.le_self_pow (by omega : d ≠ 0) (2*D)
    have := sigma_lower ih.1
    exact extend_practical ih (by omega) (by omega)

lemma common_pair {D i j : ℕ} (h₄ : Practical (4*D)) (h₆ : Practical (6*D))
    (hi : 0 < i) (hj : 0 < j) (hl : 2*i+3*j ≤ 2*D) :
    Practical (4*D*i) ∧ Practical (6*D*j) ∧
      ∀ d : ℕ, 2 ≤ d → Practical ((4*D*i)^d+(6*D*j)^d) := by
  have ha := sigma_lower h₄.1
  have hb := sigma_lower h₆.1
  refine ⟨extend_practical h₄ hi (by omega),extend_practical h₆ hj (by omega),?_⟩
  intro d hd
  rw [show 4*D*i=2*D*(2*i) by ring,show 6*D*j=2*D*(3*j) by ring,
    mul_pow (2*D),mul_pow (2*D),← mul_add]
  have hp := even_power (by omega : 0 < D) h₄ d hd
  have h := (pow_sum_le (2*i) (3*j) d (by omega)).trans (Nat.pow_le_pow_left hl d)
  exact extend_practical hp (by positivity) (by have := sigma_lower hp.1; omega)

lemma ordered_pair {n x y : ℕ} (h : x+y=2*n)
    (hp : Practical x ∧ Practical y ∧
      ∀ d : ℕ, 2 ≤ d → Practical (x^d+y^d)) :
    P n (min x y) (max x y) := by
  rcases le_total x y with h₁|h₁
  · rw [min_eq_left h₁,max_eq_right h₁]
    exact ⟨h,h₁,hp.1,hp.2.1,hp.2.2 _ (by decide)⟩
  · rw [min_eq_right h₁,max_eq_left h₁]
    exact ⟨by omega,h₁,hp.2.1,hp.1,by rw [add_comm]; exact hp.2.2 _ (by decide)⟩

/-- For t=6k+5 or 6k+7, the k+1 ways used here to write t=2i+3j
lead to distinct unordered pairs. The smaller entry determines
which of the two rows produced it, even if 3 divides D. -/
theorem many (D k c : ℕ) (hc : c=1 ∨ c=2) (h₄ : Practical (4*D))
    (h₆ : Practical (6*D)) (ht : 6*k+2*c+3 ≤ 2*D) :
    k+1 ≤ a (D*(6*k+2*c+3)) := by
  let x := fun u : ℕ => 4*D*(3*u+c)
  let y := fun u : ℕ => 6*D*(2*(k-u)+1)
  let F := fun u => (min (x u) (y u),max (x u) (y u))
  have hD : 0 < D := by omega
  have hinj : Set.InjOn F ↑(range (k+1)) := by
    intro u hu v hv he
    simp only [mem_coe,mem_range] at hu hv
    have eq : min (x u) (y u) = min (x v) (y v) := congrArg Prod.fst he
    have hx (i) : x i=D*(4*(3*i+c)) := by unfold x; ring
    have hy (i) : y i=D*(6*(2*(k-i)+1)) := by unfold y; ring
    simp only [hx,hy] at eq
    rcases le_total (D*(4*(3*u+c))) (D*(6*(2*(k-u)+1))) with h|h <;>
      rcases le_total (D*(4*(3*v+c))) (D*(6*(2*(k-v)+1))) with h'|h' <;>
      simp only [min_eq_left,min_eq_right,h,h'] at eq <;>
      have := Nat.mul_left_cancel hD eq <;> omega
  have hs : ↑((range (k+1)).image F) ⊆
      {t : ℕ × ℕ | P (D*(6*k+2*c+3)) t.1 t.2} := by
    intro t ht'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht'
    rw [mem_range] at hu
    apply ordered_pair (x:=x u) (y:=y u)
    · have hh : 2*(3*u+c)+3*(2*(k-u)+1)=6*k+2*c+3 := by omega
      rw [← hh]
      unfold x y
      ring
    · exact common_pair h₄ h₆ (by omega) (by omega) (by omega)
  have hle := Set.ncard_le_ncard hs (finite_pairs _)
  rw [Set.ncard_coe_finset,card_image_of_injOn hinj,card_range] at hle
  exact hle


/-- Counts are unbounded even among multiples of any prescribed
positive integer. For m coprime to 6, n is again coprime to 6. -/
theorem many_multiples (m k : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, m ∣ n ∧ k < n ∧ k < a n ∧
      (Nat.Coprime m 6 → Nat.Coprime n 6) := by
  let j := Nat.log 5 (m+6*k+5)+1
  have hj : m+6*k+5 < 5^j := Nat.lt_pow_succ_log_self (by decide : 1 < 5) _
  have h₂ : Practical 2 := by
    simpa using extend_practical practical_one (t:=2) (by decide) (by decide +kernel)
  have h₄ : Practical 4 := extend_practical (t:=2) h₂ (by decide) (by decide +kernel)
  have h₆ : Practical 6 := extend_practical (t:=3) h₂ (by decide) (by decide +kernel)
  have a₄ := practical_mul_prime_pow (e:=j) h₄ (by decide : Nat.Prime 5) (by decide +kernel)
  have a₆ := practical_mul_prime_pow (e:=j) h₆ (by decide : Nat.Prime 5) (by decide +kernel)
  let D := 5^j*m
  have hd : 5^j ≤ D := Nat.le_mul_of_pos_right _ hm
  have p₄ : Practical (4*D) := by
    unfold D
    rw [← mul_assoc]
    exact extend_practical a₄ hm (by have := sigma_lower a₄.1; omega)
  have p₆ : Practical (6*D) := by
    unfold D
    rw [← mul_assoc]
    exact extend_practical a₆ hm (by have := sigma_lower a₆.1; omega)
  refine ⟨D*(6*k+2*1+3),(show m ∣ D from dvd_mul_left _ _).trans (dvd_mul_right _ _),
    lt_of_lt_of_le (by omega : k < D) (Nat.le_mul_of_pos_right _ (by omega)),
    many D k 1 (Or.inl rfl) p₄ p₆ (by omega),?_⟩
  intro hc
  have he : Nat.Coprime (6*k+2*1+3) 6 := by
    rw [show 6*k+2*1+3=5+6*k by omega,Nat.coprime_add_mul_left_left]
    decide
  exact (((show Nat.Coprime 5 6 by decide).pow_left j).mul_left hc).mul_left he

/-- Find a representation at the remaining primes. -/
def H1 : Prop :=
  ∀ r : ℕ, r.Prime → 263 < r → ∃ p q : ℕ, P r p q

/-- Only needed if no representation at the larger prime can absorb
the smaller prime. The bound on the new representation is sufficient
for all further factors and is extra to the original conjecture. -/
def H2 : Prop :=
  ∀ r s : ℕ, r.Prime → 263 < r → s.Prime → s ≤ r →
    (∃ p q : ℕ, P r p q) →
    ¬ (∃ p q : ℕ, P r p q ∧ s ≤ (∑ d ∈ p.divisors,d)+1) →
    (∃ p q : ℕ, P (r*s) p q ∧ s ≤ (∑ d ∈ p.divisors,d)+1)

theorem all_positive (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 0 < n) : 0 < a n := by
  apply top_two n hn
  · intro r hr _
    by_cases hu : r ≤ 263
    · obtain ⟨_,⟨p,q,hp,_⟩,_⟩ := small_seeds r hr hu
      exact ⟨p,q,hp⟩
    exact h₁ r hr (by omega)
  · intro r s hr hs _ hle h
    by_cases hu : r ≤ 263
    · exact small_pair hr hs hu hle h
    exact h₂ r s hr (by omega) hs hle (h₁ r hr (by omega)) h

theorem main : H1 → H2 → OMA.R_oeis_a210528_R1.H2 := by
  intro h₁ h₂ n hn _
  exact all_positive h₁ h₂ n (by omega)

end OMA.R_oeis_a210528_R1_H2_R1
