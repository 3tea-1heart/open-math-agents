import OMAStatements.S_oeis_a399821

-- Mathematical source: https://oeis.org/A399821
-- Credit: @Aranduil
-- Related primorial argument for the maximum span: @Air-crypto.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a399292.R1.lean (via LTS Wiki)
namespace OMA.R_oeis_a399821_R1
open Finset OMA.S_oeis_a399821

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
    IsAdmissible T ↔ ∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ t ∈ T, ¬p ∣ r + t :=
  ⟨fun h p hp => (local_shift_iff T p hp).mp (h p hp),
    fun h p hp => (local_shift_iff T p hp).mpr (h p hp)⟩

/-- Assemble all local witnesses through the requested finite cutoff. -/
theorem rough_residue (T : Finset ℕ) (hT : IsAdmissible T) (y : ℕ) :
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
theorem prime_anchor (T : Finset ℕ) (hT : IsAdmissible T) (h : ℕ) (hh : h ∈ T)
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

/-- If the gap bound is zero, a nonempty normalized tuple is a singleton. -/
theorem zero_gaps (T : Finset ℕ) (h0 : 0 ∈ T) (hg : HasGapsAtMost 0 T) : T = {0} := by
  ext t
  rw [mem_singleton]
  constructor
  · intro ht
    by_contra ht0
    obtain ⟨u,_,hu,hu'⟩ := hg 0 h0 ⟨t,ht,Nat.pos_of_ne_zero ht0⟩
    omega
  · rintro rfl
    exact h0

/-- A gap of 2n forbidden offsets bounds a tuple from above. -/
theorem stop_at_gap {n a : ℕ} {T : Finset ℕ} (h0 : 0 ∈ T) (hg : HasGapsAtMost n T)
    (miss : ∀ t ∈ T, a < t → t ≤ a + 2*n → False) :
    ∀ t ∈ T, t ≤ a := by
  let S := T.filter (· ≤ a)
  have hs : S.Nonempty := ⟨0,mem_filter.mpr ⟨h0,Nat.zero_le _⟩⟩
  let u := S.max' hs
  obtain ⟨hu,hua⟩ := mem_filter.mp (S.max'_mem hs)
  intro t ht
  by_contra! hta
  obtain ⟨v,hv,huv,hv'⟩ := hg u hu ⟨t,ht,by omega⟩
  have hav : a < v := by
    by_contra! hva
    exact (not_le_of_gt huv) (S.le_max' v (mem_filter.mpr ⟨hv,hva⟩))
  exact miss v hv hav (by omega)

/-- A finite interval suffices for the search over normalized patterns.
This adapts the primorial idea for the span problem to the OEIS cardinality model. -/
theorem template_bound {n : ℕ} {T : Finset ℕ} (h0 : 0 ∈ T) (ha : IsAdmissible T)
    (hg : HasGapsAtMost n T) : ∀ t ∈ T, t ≤ primorial (2*n+1) := by
  by_cases hn : n = 0
  · subst n
    rw [zero_gaps T h0 hg]
    simp
  obtain ⟨r,hr,havoid⟩ := rough_residue T ha (2*n+1)
  have hr0 : r ≠ 0 := by
    intro he
    apply havoid 0 h0 2 Nat.prime_two (by omega)
    simp [he]
  let a := primorial (2*n+1) + 1 - r
  have hgap : ∀ t ∈ T, a < t → t ≤ a + 2*n → False := by
    intro t ht hlt hub
    let d := r + t - primorial (2*n+1)
    have hd : 2 ≤ d := by dsimp [d,a] at *; omega
    have hu : d ≤ 2*n+1 := by dsimp [d,a] at *; omega
    have hp : Nat.Prime d.minFac := Nat.minFac_prime (by omega)
    have hdp := Nat.minFac_dvd d
    have hpy := (Nat.le_of_dvd (by omega : 0 < d) hdp).trans hu
    apply havoid t ht d.minFac hp hpy
    have he : r+t = primorial (2*n+1) + d := by dsimp [d,a] at *; omega
    rw [he]
    exact dvd_add (hp.dvd_primorial_iff.mpr hpy) hdp
  intro t ht
  have := stop_at_gap h0 hg hgap t ht
  dsimp [a] at this
  omega

/-- The maximum exists, including for the offset n = 0. -/
theorem optimum_exists (n : ℕ) :
    ∃ T : Finset ℕ, 0 ∈ T ∧ IsAdmissible T ∧ HasGapsAtMost n T ∧
      ∀ U : Finset ℕ, 0 ∈ U → IsAdmissible U → HasGapsAtMost n U → U.card ≤ T.card := by
  classical
  let S := (range (primorial (2*n+1)+1)).powerset.filter
    (fun T => 0 ∈ T ∧ IsAdmissible T ∧ HasGapsAtMost n T)
  have memS (T : Finset ℕ) :
      T ∈ S ↔ 0 ∈ T ∧ IsAdmissible T ∧ HasGapsAtMost n T := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    exact mem_powerset.mpr (fun t ht =>
      mem_range.mpr (Nat.lt_succ_of_le (template_bound h.1 h.2.1 h.2.2 t ht)))
  have hs : S.Nonempty := by
    refine ⟨{0}, (memS _).mpr ⟨by simp,?_,?_⟩⟩
    · intro p hp
      simpa using hp.one_lt
    · simp [HasGapsAtMost]
  obtain ⟨T,ht,hmax⟩ := S.exists_max_image Finset.card hs
  obtain ⟨h0,ha,hg⟩ := (memS T).mp ht
  exact ⟨T,h0,ha,hg,fun U hu hv hw => hmax U ((memS U).mpr ⟨hu,hv,hw⟩)⟩

/-- A short local sieve already decides admissibility. -/
theorem rough_admissible {x : ℕ} {T : Finset ℕ}
    (h : ∀ t ∈ T, ∀ p : ℕ, p.Prime → p ≤ T.card → ¬ p ∣ x+t) :
    IsAdmissible T := by
  intro p hp
  by_cases hlt : T.card < p
  · exact lt_of_le_of_lt card_image_le hlt
  exact (local_shift_iff T p hp).mpr ⟨x, fun t ht => h t ht p hp (by omega)⟩

/-- Inserting an offset into the span or just to its right preserves the gap condition. -/
theorem insert_gaps {n t : ℕ} {T : Finset ℕ} (h0 : 0 ∈ T) (hg : HasGapsAtMost n T)
    (ht : t ∉ T) (hu : t ≤ T.max' ⟨0,h0⟩ + 2*n) :
    HasGapsAtMost n (insert t T) := by
  intro u hui hsucc
  rcases mem_insert.mp hui with rfl | huT
  · obtain ⟨v,hv,hv'⟩ := hsucc
    rcases mem_insert.mp hv with rfl | hvT
    · omega
    let S := T.filter (· < u)
    have hu0 : 0 < u := Nat.pos_of_ne_zero (fun he => ht (he.symm ▸ h0))
    have hS : S.Nonempty := ⟨0,mem_filter.mpr ⟨h0,hu0⟩⟩
    let w := S.max' hS
    obtain ⟨hwT,hwu⟩ := mem_filter.mp (S.max'_mem hS)
    obtain ⟨z,hzT,hwz,hz⟩ := hg w hwT ⟨v,hvT,by omega⟩
    have huz : u < z := by
      by_contra! hzu
      have hne : z ≠ u := fun he => ht (he ▸ hzT)
      exact (not_le_of_gt hwz) (S.le_max' z (mem_filter.mpr ⟨hzT,by omega⟩))
    exact ⟨z,mem_insert_of_mem hzT,huz,by omega⟩
  · by_cases hv : ∃ v ∈ T, u < v
    · obtain ⟨w,hw,hw',hw''⟩ := hg u huT hv
      exact ⟨w,mem_insert_of_mem hw,hw',hw''⟩
    obtain ⟨w,hw,hw'⟩ := hsucc
    rcases mem_insert.mp hw with rfl | hwT
    · have hmax : T.max' ⟨0,h0⟩ ≤ u :=
        le_of_not_gt (fun h => hv ⟨_,T.max'_mem _,h⟩)
      exact ⟨w,mem_insert_self _ _,hw',by omega⟩
    · exact (hv ⟨w,hwT,hw'⟩).elim

/-- A maximizing pattern forces composite positions in the gaps and
up to 2n places beyond its right endpoint, using primes at most k+1. -/
theorem forced_right {n x y : ℕ} {T : Finset ℕ}
    (h0 : 0 ∈ T) (hg : HasGapsAtMost n T)
    (hm : ∀ U : Finset ℕ, 0 ∈ U → IsAdmissible U → HasGapsAtMost n U → U.card ≤ T.card)
    (hy : T.card + 1 ≤ y)
    (hr : ∀ t ∈ T, ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ x+t)
    (t : ℕ) (ht : t ∉ T) (hu : t ≤ T.max' ⟨0,h0⟩ + 2*n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ T.card + 1 ∧ p ∣ x+t := by
  by_contra! h
  have ha : IsAdmissible (insert t T) := by
    apply rough_admissible (x := x)
    intro w hw p hp hle
    rw [card_insert_of_notMem ht] at hle
    rcases mem_insert.mp hw with rfl | hwT
    · exact h p hp hle
    · exact hr w hwT p hp (hle.trans hy)
  have hc := hm _ (mem_insert_of_mem h0) ha (insert_gaps h0 hg ht hu)
  rw [card_insert_of_notMem ht] at hc
  omega

/-- The left fringe is forced as well, after re-normalizing at the inserted point. -/
theorem forced_left {n x y : ℕ} {T : Finset ℕ}
    (h0 : 0 ∈ T) (hg : HasGapsAtMost n T)
    (hm : ∀ U : Finset ℕ, 0 ∈ U → IsAdmissible U → HasGapsAtMost n U → U.card ≤ T.card)
    (hy : T.card + 1 ≤ y)
    (hr : ∀ t ∈ T, ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ x+t)
    (d : ℕ) (hd : 0 < d) (hu : d ≤ 2*n) (hdx : d ≤ x) :
    ∃ p : ℕ, p.Prime ∧ p ≤ T.card + 1 ∧ p ∣ x-d := by
  let V := T.image (d + ·)
  let U := insert 0 V
  have h0V : 0 ∉ V := by
    intro h
    obtain ⟨_,_,he⟩ := mem_image.mp h
    omega
  have hc : U.card = T.card + 1 := by
    dsimp [U]
    rw [card_insert_of_notMem h0V, card_image_of_injective]
    exact fun _ _ he => Nat.add_left_cancel he
  have hgU : HasGapsAtMost n U := by
    intro w hw h
    rcases mem_insert.mp hw with rfl | hwV
    · exact ⟨d,mem_insert_of_mem (mem_image.mpr ⟨0,h0,by simp⟩),hd,by omega⟩
    obtain ⟨v,hv,hv'⟩ := h
    rcases mem_insert.mp hv with rfl | hvV
    · omega
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hwV
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hvV
    obtain ⟨c,hc',hc1,hc2⟩ := hg a ha ⟨b,hb,by omega⟩
    exact ⟨d+c,mem_insert_of_mem (mem_image.mpr ⟨c,hc',rfl⟩),by omega,by omega⟩
  by_contra! h
  have ha : IsAdmissible U := by
    apply rough_admissible (x := x-d)
    intro w hw p hp hle
    rw [hc] at hle
    rcases mem_insert.mp hw with rfl | hwV
    · simpa using h p hp hle
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hwV
    rw [show x-d+(d+t) = x+t by omega]
    exact hr t ht p hp (hle.trans hy)
  have hb := hm U (mem_insert_self _ _) ha hgU
  omega

/-- Cardinality and the gap bound give a uniform bound on the diameter,
without any local admissibility hypothesis on the cluster. -/
theorem diameter {n : ℕ} {C : Finset ℕ} (hg : HasGapsAtMost n C)
    (u : ℕ) (hu : u ∈ C) (v : ℕ) (hv : v ∈ C) :
    v ≤ u + 2*n*C.card := by
  suffices ∀ k x : ℕ, x ∈ C → (C.filter (x < ·)).card ≤ k → v ≤ x + 2*n*k from
    this C.card u hu (card_filter_le _ _)
  intro k
  induction k with
  | zero =>
    intro x hx hc
    by_cases h : v ≤ x
    · omega
    have := card_pos.mpr (show (C.filter (x < ·)).Nonempty from
      ⟨v,mem_filter.mpr ⟨hv,by omega⟩⟩)
    omega
  | succ k ih =>
    intro x hx hc
    by_cases h : v ≤ x
    · omega
    obtain ⟨y,hy,hxy,hyu⟩ := hg x hx ⟨v,hv,by omega⟩
    have hlt : (C.filter (y < ·)).card < (C.filter (x < ·)).card := by
      apply card_lt_card
      constructor
      · intro t ht
        obtain ⟨htC,hyt⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨htC,lt_trans hxy hyt⟩
      · intro hsub
        exact (lt_irrefl y) (mem_filter.mp (hsub (mem_filter.mpr ⟨hy,hxy⟩))).2
    have ih' := ih y hy (by omega)
    rw [Nat.mul_succ]
    omega

/-- Infinitely many clusters of one size cannot be concentrated at bounded starts. -/
theorem late_cluster {n k : ℕ}
    (hi : Set.Infinite {C : Finset ℕ | C.card = k ∧ IsPrimeCluster n C}) (B : ℕ) :
    ∃ C : Finset ℕ, C.card = k ∧ IsPrimeCluster n C ∧ ∀ t ∈ C, B < t := by
  by_contra! h
  apply hi
  refine ((range (B+2*n*k+1)).powerset.finite_toSet).subset ?_
  intro C hC
  change C.card = k ∧ IsPrimeCluster n C at hC
  obtain ⟨x,hx,hxB⟩ := h C hC.1 hC.2
  apply mem_powerset.mpr
  intro t ht
  have hd := diameter hC.2.2 x hx t ht
  rw [hC.1] at hd
  exact mem_range.mpr (by omega)

/-- Normalize a late cluster at its least prime. -/
theorem normalize_cluster {n k B : ℕ} {C : Finset ℕ}
    (hc : C.card = k) (hk : 0 < k) (hp : IsPrimeCluster n C)
    (hlate : ∀ t ∈ C, max B k < t) :
    ∃ (T : Finset ℕ) (x : ℕ), T.card = k ∧ 0 ∈ T ∧ IsAdmissible T ∧
      HasGapsAtMost n T ∧ B < x ∧ ∀ t ∈ T, (x+t).Prime := by
  have hs : C.Nonempty := card_pos.mp (by omega)
  let x := C.min' hs
  have hx : x ∈ C := C.min'_mem hs
  have hmin (z : ℕ) (hz : z ∈ C) : x ≤ z := C.min'_le z hz
  let T := C.image (· - x)
  have ht : T.card = k := by
    refine Eq.trans (Finset.card_image_iff.mpr ?_) hc
    intro a ha b hb he
    change a-x = b-x at he
    have := hmin a ha
    have := hmin b hb
    omega
  have h0 : 0 ∈ T := mem_image.mpr ⟨x,hx,Nat.sub_self x⟩
  have hm (t : ℕ) (h : t ∈ T) : x+t ∈ C := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    simpa [Nat.add_sub_of_le (hmin z hz)] using hz
  have hprime (t : ℕ) (h : t ∈ T) : (x+t).Prime := hp.1 _ (hm t h)
  have hX := hlate x hx
  refine ⟨T,x,ht,h0,?_,?_,by omega,hprime⟩
  · apply rough_admissible (x := x)
    intro t h p hpr hle
    exact (Nat.prime_def_lt'.mp (hprime t h)).2 p hpr.two_le (by omega)
  · intro t h he
    obtain ⟨v,hv,htv⟩ := he
    obtain ⟨w,hw,hw',hw''⟩ := hp.2 (x+t) (hm t h) ⟨x+v,hm v hv,by omega⟩
    exact ⟨w-x,mem_image.mpr ⟨w,hw,rfl⟩,by omega,by omega⟩

/-- A finite family of templates with unbounded witnesses contains
one template with unbounded witnesses on its own. -/
theorem fixed_template (S : Finset (Finset ℕ)) (P : Finset ℕ → ℕ → Prop)
    (h : ∀ B : ℕ, ∃ T ∈ S, ∃ x > B, P T x) :
    ∃ T ∈ S, ∀ B : ℕ, ∃ x > B, P T x := by
  classical
  induction S using Finset.induction_on with
  | empty => obtain ⟨T,hT,_⟩ := h 0; simp at hT
  | @insert T S _ ih =>
    by_cases ht : ∀ B : ℕ, ∃ x > B, P T x
    · exact ⟨T,mem_insert_self _ _,ht⟩
    push Not at ht
    obtain ⟨A,hA⟩ := ht
    obtain ⟨U,hU,hU'⟩ := ih (by
      intro B
      obtain ⟨V,hV,x,hx,hx'⟩ := h (max A B)
      rcases mem_insert.mp hV with rfl | hv
      · exact (hA x (by omega) hx').elim
      · exact ⟨V,hv,x,by omega,hx'⟩)
    exact ⟨U,mem_insert_of_mem hU,hU'⟩

/-- Infinite clusters of a given positive size force arbitrarily large prime
translates of a single normalized admissible template of that exact size. -/
theorem one_shape {n k : ℕ} (hk : 0 < k)
    (hi : Set.Infinite {C : Finset ℕ | C.card = k ∧ IsPrimeCluster n C}) :
    ∃ T : Finset ℕ, T.card = k ∧ 0 ∈ T ∧ IsAdmissible T ∧ HasGapsAtMost n T ∧
      ∀ B : ℕ, ∃ x > B, ∀ t ∈ T, Nat.Prime (x+t) := by
  classical
  let S := (range (primorial (2*n+1)+1)).powerset.filter
    (fun T => T.card = k ∧ 0 ∈ T ∧ IsAdmissible T ∧ HasGapsAtMost n T)
  obtain ⟨T,hT,h'⟩ := fixed_template S (fun U x => ∀ t ∈ U, Nat.Prime (x+t)) (by
    intro B
    obtain ⟨C,hc,hp,hl⟩ := late_cluster hi (max B k)
    obtain ⟨U,x,hu,h0,ha,hg,hx,ht⟩ := normalize_cluster hc hk hp hl
    have hmem : U ∈ S := mem_filter.mpr
      ⟨mem_powerset.mpr (fun t h => mem_range.mpr (Nat.lt_succ_of_le
        (template_bound h0 ha hg t h))),hu,h0,ha,hg⟩
    exact ⟨U,hmem,x,hx,ht⟩)
  obtain ⟨hc,h0,ha,hg⟩ := (mem_filter.mp hT).2
  exact ⟨T,hc,h0,ha,hg,h'⟩

/-- Prime translates of a fixed template produce distinct clusters. -/
theorem many_shifts {n : ℕ} {T : Finset ℕ} (h0 : 0 ∈ T) (hg : HasGapsAtMost n T)
    (h : ∀ B : ℕ, ∃ x > B, ∀ t ∈ T, Nat.Prime (x+t)) :
    Set.Infinite {C : Finset ℕ | C.card = T.card ∧ IsPrimeCluster n C} := by
  let X := {x : ℕ | ∀ t ∈ T, Nat.Prime (x+t)}
  have hi : X.Infinite := Set.infinite_of_forall_exists_gt (fun B => by
    obtain ⟨x,hx,hx'⟩ := h B
    exact ⟨x,hx',hx⟩)
  let C := fun x : ℕ => T.image (x + ·)
  have hx (x : ℕ) : x ∈ C x := mem_image.mpr ⟨0,h0,by simp⟩
  have hle (x y : ℕ) (hy : y ∈ C x) : x ≤ y := by
    obtain ⟨_,_,rfl⟩ := mem_image.mp hy
    omega
  have hinj : Function.Injective C := by
    intro x y he
    exact le_antisymm (hle x y (he.symm ▸ hx y)) (hle y x (he ▸ hx x))
  refine (hi.image hinj.injOn).mono ?_
  rintro _ ⟨x,hp,rfl⟩
  refine ⟨Finset.card_image_of_injective T (fun _ _ he => Nat.add_left_cancel he),?_,?_⟩
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact hp t ht
  · intro u hu hv
    obtain ⟨v,hv,hv'⟩ := hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    obtain ⟨c,hc,hc',hc''⟩ := hg a ha ⟨b,hb,by omega⟩
    exact ⟨x+c,mem_image.mpr ⟨c,hc,rfl⟩,by omega,by omega⟩

/-- The offset zero just asks for infinitely many singleton prime clusters. -/
theorem offset_zero (T : Finset ℕ) (h0 : 0 ∈ T) (hg : HasGapsAtMost 0 T) :
    Set.Infinite {C : Finset ℕ | C.card = T.card ∧ IsPrimeCluster 0 C} := by
  apply many_shifts h0 hg
  rw [zero_gaps T h0 hg]
  intro B
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (B+1)
  exact ⟨q,by omega,by simpa⟩

/-- At the square threshold, the sieve has eliminated every composite. -/
theorem prime_at_threshold {x y : ℕ} (hxy : y < x) (hb : x ≤ y^2)
    (h : ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ x) : x.Prime := by
  by_contra hn
  have hx : 1 < x := by
    by_contra! h'
    have hz : y = 0 := by omega
    subst y
    simp at hb
    omega
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  have he := (Nat.minFac_sq_le_self (by omega : 0 < x) hn).trans hb
  have hle : x.minFac ≤ y := by nlinarith
  exact h _ hp hle (Nat.minFac_dvd x)


/-- The good classes modulo a sufficiently large prime have size p-k.
The shift by t allows a direct comparison with the two-variable sieve. -/
theorem local_classes (T : Finset ℕ) {p : ℕ} [Fact p.Prime] (t : ℕ)
    (hT : ∀ u ∈ T, u < p) :
    ((univ : Finset (ZMod p)).filter
      (fun z => ∀ u ∈ T, z + u ≠ (t : ZMod p))).card = p - T.card := by
  let D := T.image (fun u : ℕ => (t : ZMod p) - u)
  have hc : D.card = T.card := by
    refine card_image_iff.mpr ?_
    intro u hu v hv he
    have hh : (u : ZMod p) = (v : ZMod p) := sub_right_inj.mp he
    have hm : u % p = v % p := (ZMod.natCast_eq_natCast_iff u v p).mp hh
    rwa [Nat.mod_eq_of_lt (hT u hu), Nat.mod_eq_of_lt (hT v hv)] at hm
  have he : ((univ : Finset (ZMod p)).filter
      (fun z => ∀ u ∈ T, z + u ≠ (t : ZMod p))) = univ \ D := by
    ext z
    simp only [mem_sdiff,mem_filter,mem_univ,true_and,D,mem_image]
    constructor
    · intro hz hm
      obtain ⟨u,hu,rfl⟩ := hm
      exact hz u hu (sub_add_cancel _ _)
    · intro hz u hu hu'
      exact hz ⟨u,hu,(eq_sub_iff_add_eq.mpr hu').symm⟩
  rw [he,card_sdiff_of_subset (subset_univ D),hc,card_univ,ZMod.card]

/-- At the same primes the pair sieve for position t has (p-1)(p-k)
good residue classes. The map (a,b) ↦ (a,ab) is invertible when a ≠ 0. -/
theorem local_pairs (T : Finset ℕ) {p : ℕ} [Fact p.Prime] (t : ℕ) (ht : t ∈ T)
    (hT : ∀ u ∈ T, u < p) :
    ((univ : Finset (ZMod p × ZMod p)).filter
      (fun z => z.1 ≠ 0 ∧ z.2 ≠ 0 ∧
        ∀ u ∈ T.erase t, z.1*z.2 + u ≠ (t : ZMod p))).card =
      (p-1) * (p-T.card) := by
  let U := (univ : Finset (ZMod p)).erase 0
  let V := (univ : Finset (ZMod p)).filter (fun z => ∀ u ∈ T, z + u ≠ (t : ZMod p))
  have hu : U.card = p-1 := by
    dsimp [U]
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  have hv : V.card = p - T.card := local_classes T t hT
  have hc : (U ×ˢ V).card = (p-1)*(p-T.card) := by rw [card_product,hu,hv]
  rw [← hc]
  refine card_bij (fun z _ => (z.1,z.1*z.2)) ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    obtain ⟨_,ha,hb,hf⟩ := mem_filter.mp h
    refine mem_product.mpr ⟨mem_erase.mpr ⟨ha,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro u hu
    by_cases he : u = t
    · subst u
      simpa using mul_ne_zero ha hb
    · exact hf u (mem_erase.mpr ⟨he,hu⟩)
  · rintro ⟨a,b⟩ h ⟨c,d⟩ _ he
    obtain ⟨_,ha,_⟩ := mem_filter.mp h
    change (a,a*b) = (c,c*d) at he
    obtain ⟨rfl,he⟩ := Prod.mk.inj he
    exact Prod.ext rfl (mul_left_cancel₀ ha he)
  · rintro ⟨a,c⟩ h
    obtain ⟨ha,hc⟩ := mem_product.mp h
    have hne : a ≠ 0 := (mem_erase.mp ha).1
    have hf : ∀ u ∈ T, c+u ≠ (t : ZMod p) := (mem_filter.mp hc).2
    have hc0 : c ≠ 0 := by simpa using hf t ht
    have hprod : a * (c/a) = c := by field_simp
    refine ⟨(a,c/a),mem_filter.mpr
      ⟨mem_univ _,hne,div_ne_zero hc0 hne,?_⟩,Prod.ext rfl hprod⟩
    intro u hu
    change a*(c/a) + u ≠ (t : ZMod p)
    rw [hprod]
    exact hf u (mem_of_mem_erase hu)

/-- A composite survivor below 2y² is a product of two numbers in (y,2y].
The interval and the sieve automatically force both factors to be prime. -/
theorem split_composite {m y : ℕ} (hy : 2 ≤ y) (hm : y < m) (hb : m ≤ 2*y^2)
    (hrough : ∀ p ∈ Nat.primesLE y, ¬p ∣ m) (hn : ¬m.Prime) :
    ∃ a ∈ Ioc y (2*y), ∃ b ∈ Ioc y (2*y), a.Prime ∧ b.Prime ∧ a*b = m := by
  let a := m.minFac
  let b := m/a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hd : a ∣ m := Nat.minFac_dvd m
  have hp : a*b = m := Nat.mul_div_cancel' hd
  have hya : y < a := lt_of_not_ge (fun hl => hrough a
    (Nat.mem_primesLE.mpr ⟨hl,ha⟩) hd)
  have hab : a ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ ha.pos
    rw [hp,← pow_two]
    exact Nat.minFac_sq_le_self (by omega) hn
  have hub : b ≤ 2*y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < y by omega)
    exact le_trans (Nat.mul_le_mul_right b hya.le)
      (by rw [hp]; nlinarith)
  have hpb : b.Prime := by
    apply prime_at_threshold (by omega : y < b) (by nlinarith)
    intro p hpr hle hd'
    apply hrough p (Nat.mem_primesLE.mpr ⟨hle,hpr⟩)
    rw [← hp]
    exact dvd_mul_of_dvd_right hd' a
  exact ⟨a,mem_Ioc.mpr ⟨hya,hab.trans hub⟩,b,mem_Ioc.mpr
      ⟨lt_of_lt_of_le hya hab,hub⟩,ha,hpb,hp⟩

/-- Let L be the binary digit count of y. For the maximal attainable cardinality
k at this gap bound, infinitely many sieve levels should admit some
normalized k-point pattern with more prime starts than the lesser of
the two thresholds k (z/(y+1)-y)² and y²/(C L^k). The first threshold
uses integer division and truncated subtraction.
A different pattern may be used at every level. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n →
    (∃ U : Finset ℕ, 0 ∈ U ∧ IsAdmissible U ∧ HasGapsAtMost n U ∧ U.card = k) →
    (∀ U : Finset ℕ, 0 ∈ U → IsAdmissible U → HasGapsAtMost n U → U.card ≤ k) →
    ∃ C : ℕ, 0 < C ∧ ∀ B : ℕ, ∃ y > B, ∃ z : ℕ,
      y^2 ≤ z ∧ z ≤ 2*y^2 ∧ ∃ T : Finset ℕ,
      0 ∈ T ∧ HasGapsAtMost n T ∧ T.card = k ∧
      let A := C * (Nat.log 2 y + 1)^k
      min (A * (k * (z/(y+1)-y)^2)) (y^2) < A *
        ((Ioc y z).filter (fun x => x.Prime ∧
          ∀ t ∈ T, x+t ≤ z ∧ ∀ p ∈ Nat.primesLE y, ¬p ∣ x+t)).card

/-- An upper sieve estimate in two variables. Count t ≠ 0 and pairs
(a,b) with y < a,b ≤ 2y avoiding zeros of a, b and ab+u-t for u ≠ t.
For each fixed T the estimate asks for o(y²/L^k). The local dimension
is k+1 by local_pairs. No lower bound or prime-cluster hypothesis enters. -/
def H2 : Prop :=
  ∀ T : Finset ℕ, 0 ∈ T → IsAdmissible T → ∀ C : ℕ, 0 < C →
    ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
      C * (Nat.log 2 y + 1)^T.card *
        (((T.erase 0) ×ˢ (Ioc y (2*y) ×ˢ Ioc y (2*y))).filter (fun z =>
          ∀ p ∈ Nat.primesLE y, ¬p ∣ z.2.1 ∧ ¬p ∣ z.2.2 ∧
            ∀ u ∈ T.erase z.1, (z.2.1*z.2.2+u)%p ≠ z.1%p)).card ≤ y^2

/-- Each composite entry of a surviving translate yields a counted triple.
One triple determines its starting point, without requiring the converse. -/
theorem remove_composites {T : Finset ℕ} {y z : ℕ} (hy : 2 ≤ y) (hz : z ≤ 2*y^2) :
    let R := (Ioc y z).filter (fun x => x.Prime ∧
      ∀ t ∈ T, x+t ≤ z ∧ ∀ p ∈ Nat.primesLE y, ¬p ∣ x+t)
    let E := ((T.erase 0) ×ˢ (Ioc y (2*y) ×ˢ Ioc y (2*y))).filter (fun z =>
      ∀ p ∈ Nat.primesLE y, ¬p ∣ z.2.1 ∧ ¬p ∣ z.2.2 ∧
        ∀ u ∈ T.erase z.1, (z.2.1*z.2.2+u)%p ≠ z.1%p)
    (R.filter (fun x => ¬∀ t ∈ T, (x+t).Prime)).card ≤
      min (T.card * (z/(y+1)-y)^2) E.card := by
  intro R E
  let f (z : ℕ × ℕ × ℕ) := z.2.1*z.2.2 - z.1
  let W := Ioc y (z/(y+1))
  let D := T ×ˢ (W ×ˢ W)
  have hc : D.card = T.card * (z/(y+1)-y)^2 := by
    simp [D,W,card_product,Nat.card_Ioc,pow_two]
  have hi : (E ∩ D).card ≤ min (T.card * (z/(y+1)-y)^2) E.card :=
    le_min ((card_le_card inter_subset_right).trans_eq hc) (card_le_card inter_subset_left)
  refine le_trans (card_le_card (t := (E ∩ D).image f) ?_) (le_trans card_image_le hi)
  intro x hx
  obtain ⟨hxR,hbad⟩ := mem_filter.mp hx
  obtain ⟨hxI,hxP,hxT⟩ := mem_filter.mp hxR
  have hyx := (mem_Ioc.mp hxI).1
  push Not at hbad
  obtain ⟨t,ht,htP⟩ := hbad
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact htP (by simpa using hxP)
  obtain ⟨a,ha,b,hb,hpa,hpb,he⟩ := split_composite hy (by omega : y < x+t)
    ((hxT t ht).1.trans hz) (hxT t ht).2 htP
  have ha' : a ∈ W := by
    refine mem_Ioc.mpr ⟨(mem_Ioc.mp ha).1, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
    exact le_trans (Nat.mul_le_mul_left a (mem_Ioc.mp hb).1)
      (by rw [he]; exact (hxT t ht).1)
  have hb' : b ∈ W := by
    refine mem_Ioc.mpr ⟨(mem_Ioc.mp hb).1, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
    rw [Nat.mul_comm]
    exact le_trans (Nat.mul_le_mul_right b (mem_Ioc.mp ha).1)
      (by rw [he]; exact (hxT t ht).1)
  have hd : (t,a,b) ∈ D := mem_product.mpr ⟨ht,mem_product.mpr ⟨ha',hb'⟩⟩
  refine mem_image.mpr ⟨(t,a,b),mem_inter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_erase.mpr ⟨ht0,ht⟩,mem_product.mpr ⟨ha,hb⟩⟩,?_⟩,hd⟩,?_⟩
  · intro p hp
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
    refine ⟨(Nat.prime_def_lt'.mp hpa).2 _ hp'.two_le
        (hle.trans_lt (mem_Ioc.mp ha).1),
      (Nat.prime_def_lt'.mp hpb).2 _ hp'.two_le
        (hle.trans_lt (mem_Ioc.mp hb).1),?_⟩
    intro u hu hres
    apply (hxT u (mem_of_mem_erase hu)).2 p hp
    have hmod : a*b+u ≡ t [MOD p] := hres
    rw [he,show x+t+u = x+u+t by omega] at hmod
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' t
      (by simpa using hmod : x+u+t ≡ 0+t [MOD p]))
  · change a*b-t = x
    omega

/-- The lower estimate is allowed to switch shapes. A positive count
at a level y ≥ k forces admissibility, hence the finite primorial interval
gives one fixed shape with an unbounded sequence of successful levels. -/
theorem fix_lower_shape (lower : H1) {n k : ℕ} (hn : 1 ≤ n)
    (hk : ∃ U : Finset ℕ, 0 ∈ U ∧ IsAdmissible U ∧ HasGapsAtMost n U ∧ U.card = k)
    (hm : ∀ U : Finset ℕ, 0 ∈ U → IsAdmissible U → HasGapsAtMost n U → U.card ≤ k) :
    ∃ (T : Finset ℕ) (C : ℕ), 0 ∈ T ∧ IsAdmissible T ∧ HasGapsAtMost n T ∧
      T.card = k ∧ 0 < C ∧ ∀ B : ℕ, ∃ y > B, ∃ z : ℕ,
      y^2 ≤ z ∧ z ≤ 2*y^2 ∧
      let A := C * (Nat.log 2 y + 1)^k
      min (A * (k * (z/(y+1)-y)^2)) (y^2) < A *
        ((Ioc y z).filter (fun x => x.Prime ∧
          ∀ t ∈ T, x+t ≤ z ∧ ∀ p ∈ Nat.primesLE y, ¬p ∣ x+t)).card := by
  classical
  obtain ⟨C,hC,hlevels⟩ := lower n k hn hk hm
  let S := (range (primorial (2*n+1)+1)).powerset.filter
    (fun T => T.card = k ∧ 0 ∈ T ∧ IsAdmissible T ∧ HasGapsAtMost n T)
  let R (T : Finset ℕ) (y z : ℕ) := (Ioc y z).filter
    (fun x => x.Prime ∧ ∀ t ∈ T, x+t ≤ z ∧ ∀ p ∈ Nat.primesLE y, ¬p ∣ x+t)
  let P (T : Finset ℕ) (y : ℕ) :=
    ∃ z : ℕ, y^2 ≤ z ∧ z ≤ 2*y^2 ∧
      let A := C * (Nat.log 2 y + 1)^k
      min (A * (k * (z/(y+1)-y)^2)) (y^2) < A * (R T y z).card
  obtain ⟨T,hT,h'⟩ := fixed_template S P (by
    intro B
    obtain ⟨y,hy,z,hz,hz',U,h0,hg,hu,hl⟩ := hlevels (max B k)
    have hpos : 0 < (R U y z).card := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hl)
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    have huadm : IsAdmissible U := by
      apply rough_admissible (x := x)
      intro t ht p hp hle
      exact ((mem_filter.mp hx).2.2 t ht).2 p (Nat.mem_primesLE.mpr ⟨by omega,hp⟩)
    have hs : U ∈ S := mem_filter.mpr
      ⟨mem_powerset.mpr (fun t h => mem_range.mpr (Nat.lt_succ_of_le
        (template_bound h0 huadm hg t h))),hu,h0,huadm,hg⟩
    exact ⟨U,hs,y,by omega,z,hz,hz',hl⟩)
  obtain ⟨hc,h0,ha,hg⟩ := (mem_filter.mp hT).2
  exact ⟨T,C,h0,ha,hg,hc,hC,h'⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399821.main := by
  intro lower upper n U hu0 hua hug hum
  by_cases hn : n = 0
  · subst n
    exact offset_zero U hu0 hug
  obtain ⟨T,C,h0,ha,hg,hk,hC,hlevels⟩ :=
    fix_lower_shape lower (by omega : 1 ≤ n) ⟨U,hu0,hua,hug,rfl⟩ hum
  obtain ⟨Y,hupper⟩ := upper T h0 ha C hC
  rw [← hk]
  apply many_shifts h0 hg
  intro B
  obtain ⟨y,hy,z,_,hz,hl⟩ := hlevels (max (max B Y) 2)
  have he := hupper y (by omega)
  rw [← hk] at hl
  let R := (Ioc y z).filter (fun x => x.Prime ∧
    ∀ t ∈ T, x+t ≤ z ∧ ∀ p ∈ Nat.primesLE y, ¬p ∣ x+t)
  let E := ((T.erase 0) ×ˢ (Ioc y (2*y) ×ˢ Ioc y (2*y))).filter (fun z =>
    ∀ p ∈ Nat.primesLE y, ¬p ∣ z.2.1 ∧ ¬p ∣ z.2.2 ∧
      ∀ u ∈ T.erase z.1, (z.2.1*z.2.2+u)%p ≠ z.1%p)
  let A := C * (Nat.log 2 y + 1)^T.card
  let L := T.card * (z/(y+1)-y)^2
  have hb : A * min L E.card ≤ min (A*L) (y^2) := le_min
    (Nat.mul_le_mul_left A (min_le_left _ _))
    (le_trans (Nat.mul_le_mul_left A (min_le_right _ _)) he)
  have hlt : min L E.card < R.card := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hb hl)
  by_contra! h
  have hall : R.filter (fun x => ¬∀ t ∈ T, (x+t).Prime) = R := by
    refine filter_true_of_mem ?_
    intro x hx hprime
    obtain ⟨t,ht,ht'⟩ := h x (by have := (mem_Ioc.mp (mem_filter.mp hx).1).1; omega)
    exact ht' (hprime t ht)
  have hle : (R.filter (fun x => ¬∀ t ∈ T, (x+t).Prime)).card ≤ min L E.card :=
    remove_composites (T := T) (by omega : 2 ≤ y) hz
  rw [hall] at hle
  exact (not_le_of_gt hlt) hle

/-- The lower estimate is necessary even for arbitrarily sparse clusters.
Set z equal to the last prime of a late cluster and y to its integer square
root. Then z < (y+1)², so the elementary threshold vanishes. -/
theorem lower_necessary : (type_of% @OMA.S_oeis_a399821.main) → H1 := by
  intro h n k _ hU hm
  obtain ⟨U,hu0,hua,hug,huk⟩ := hU
  subst k
  obtain ⟨T,hk,h0,_,hg,hlate⟩ :=
    one_shape (card_pos.mpr ⟨0,hu0⟩) (h n U hu0 hua hug hm)
  refine ⟨1,by omega,?_⟩
  intro B
  let M := T.max' ⟨0,h0⟩
  obtain ⟨x,hx,hp⟩ := hlate ((B+M+4)^2)
  let z := x+M
  let y := Nat.sqrt z
  have hy : B+M+4 ≤ y := Nat.le_sqrt'.mpr (by dsimp [z]; omega)
  have hlo : y^2 ≤ z := Nat.sqrt_le' z
  have hup : z < (y+1)^2 := Nat.lt_succ_sqrt' z
  have hyz : z ≤ 2*y^2 := by nlinarith [show 4 ≤ y by omega]
  have hyx : y < x := by
    dsimp [z] at hlo
    nlinarith [show M + 4 ≤ y by omega]
  have hw : z/(y+1)-y = 0 := by
    have := (Nat.div_lt_iff_lt_mul (show 0 < y+1 by omega)).mpr
      (show z < (y+1)*(y+1) by rw [← pow_two]; exact hup)
    omega
  refine ⟨y,by omega,z,hlo,hyz,T,h0,hg,hk,?_⟩
  let R := (Ioc y z).filter (fun x => x.Prime ∧
    ∀ t ∈ T, x+t ≤ z ∧ ∀ p ∈ Nat.primesLE y, ¬p ∣ x+t)
  have hxR : x ∈ R := by
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hyx,by dsimp [z]; omega⟩,?_,?_⟩
    · simpa using hp 0 h0
    intro t ht
    refine ⟨Nat.add_le_add_left (T.le_max' t ht) x,?_⟩
    intro p hpr
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hpr
    exact (Nat.prime_def_lt'.mp (hp t ht)).2 p hp'.two_le (by omega)
  let A := 1 * (Nat.log 2 y + 1)^U.card
  change min (A * (U.card * (z/(y+1)-y)^2)) (y^2) < A * R.card
  rw [hw]
  have hR : 0 < R.card := card_pos.mpr ⟨x,hxR⟩
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_min] using
    (show 0 < A * R.card by dsimp [A]; positivity)

theorem conditional_equivalence (hu : H2) :
    (type_of% @OMA.S_oeis_a399821.main) ↔ H1 :=
  ⟨lower_necessary,fun h => main h hu⟩
end OMA.R_oeis_a399821_R1
