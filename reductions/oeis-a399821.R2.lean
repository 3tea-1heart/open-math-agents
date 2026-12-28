import OMAStatements.S_oeis_a399821

-- Mathematical source: https://oeis.org/A399821
-- Credit: @kumagi
-- Normalization, CRT and recurrence lemmas through offset_zero adapted from the first reduction.
-- Credit: @Aranduil
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a399821.R1.lean (via LTS Wiki)
-- Related primorial argument for the maximum span: @Air-crypto.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a399292.R1.lean (via LTS Wiki)
namespace OMA.R_oeis_a399821_R2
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


/-- A short local sieve already decides admissibility. -/
theorem rough_admissible {x : ℕ} {T : Finset ℕ}
    (h : ∀ t ∈ T, ∀ p : ℕ, p.Prime → p ≤ T.card → ¬ p ∣ x+t) :
    IsAdmissible T := by
  intro p hp
  by_cases hlt : T.card < p
  · exact lt_of_le_of_lt card_image_le hlt
  exact (local_shift_iff T p hp).mpr ⟨x, fun t ht => h t ht p hp (by omega)⟩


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



theorem gap_test (n : ℕ) (L : List ℕ) :
    L.all (fun x => !(L.any (fun z => decide (x < z))) ||
        L.any (fun y => decide (x < y ∧ y ≤ x + 2*n))) = true ↔ HasGapsAtMost n L.toFinset := by
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    decide_eq_true_eq, HasGapsAtMost, List.mem_toFinset]
  grind

/-- Prune a branch as soon as its size drops below k. At each new prime
there is at least one branch retaining every element of the original tuple. -/
theorem prune (k : ℕ) (T : Finset ℕ) (ha : IsAdmissible T) (hk : k ≤ T.card)
    (Q : List ℕ → Bool) (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (L : List ℕ) (sub : T ⊆ L.toFinset)
    (test : ps.foldr (fun p (f : List ℕ → Bool) L =>
        decide (L.length < k) ||
        (List.range p).all (fun r => f (L.filter (fun x => decide (x%p ≠ r))))) Q L = true) :
    ∃ U : List ℕ, T ⊆ U.toFinset ∧ Q U = true := by
  induction ps generalizing L with
  | nil => exact ⟨L,sub,test⟩
  | cons p ps ih =>
    have hle := hk.trans ((card_le_card sub).trans L.toFinset_card_le)
    simp only [List.foldr_cons, decide_eq_false (not_lt.mpr hle), Bool.false_or] at test
    obtain ⟨r,hr,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (T.image (fun t => t % p)).card < (range p).card from
        by rw [card_range]; exact ha p (hp p (by simp)))
    refine ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) _ ?_
      (List.all_eq_true.mp test r (List.mem_range.mpr (mem_range.mp hr)))
    intro t ht
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (sub ht),
      decide_eq_true (fun he => hm (mem_image.mpr ⟨t,ht,he⟩))⟩)

/-- For each possible start on the wheel, find a blocking interval. The
survivors after pruning number at most k. Equality forces a tuple to use
every survivor, so we can discard lists missing zero or violating the gap bound. -/
theorem sieve (n y W k d : ℕ) (P : List (List ℕ)) (ps : List ℕ)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hw : primorial y = W)
    (check : (List.range W).all (fun r => !(decide (r.gcd W = 1)) ||
      (List.range (d+1)).any (fun a =>
        (List.range (2*n)).all (fun j => decide ((r+(a+j+1)).gcd W ≠ 1)) &&
        (let L := (List.range (a+1)).filter (fun x => decide ((r+x).gcd W = 1))
         ps.foldr (fun p (f : List ℕ → Bool) L =>
        decide (L.length < k) ||
        (List.range p).all (fun r => f (L.filter (fun x => decide (x%p ≠ r)))))
        (fun L : List ℕ => decide (L.length < k) ||
        (decide (L.length = k) && (decide (L ∈ P ∨ 0 ∉ L) || !(L.all (fun x => !(L.any (fun z => decide (x < z))) ||
        L.any (fun y => decide (x < y ∧ y ≤ x + 2*n))))))) L))) = true)
    (T : Finset ℕ) (h0 : 0 ∈ T) (ha : IsAdmissible T) (hg : HasGapsAtMost n T) :
    T.card < k ∨ (T.card = k ∧ ∃ L ∈ P, T = L.toFinset) := by
  obtain ⟨r,hr,hs⟩ := rough_residue T ha y
  rw [hw] at hr
  have good (x : ℕ) (hx : x ∈ T) : (r+x).gcd W = 1 := by
    apply Nat.coprime_of_dvd
    intro p hp hpx hpw
    rw [← hw] at hpw
    exact hs x hx p hp (hp.dvd_primorial_iff.mp hpw) hpx
  have hstart : r.gcd W = 1 := by simpa using good 0 h0
  have H := List.all_eq_true.mp check r (List.mem_range.mpr hr)
  simp only [hstart, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true,
    Bool.and_eq_true] at H
  obtain ⟨a,_,hb,hL⟩ := H
  let L := (List.range (a+1)).filter (fun x => decide ((r+x).gcd W = 1))
  have bound : ∀ t ∈ T, t ≤ a := by
    apply stop_at_gap h0 hg
    intro t ht hlt hle
    have h := List.all_eq_true.mp hb (t-(a+1)) (List.mem_range.mpr (by omega))
    rw [show a+(t-(a+1))+1 = t by omega] at h
    exact (of_decide_eq_true h) (good t ht)
  have sub : T ⊆ L.toFinset := by
    intro t ht
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le (bound t ht)), decide_eq_true (good t ht)⟩)
  by_cases hc : T.card < k
  · exact Or.inl hc
  obtain ⟨U,hu,hq⟩ := prune k T ha (le_of_not_gt hc)
    (fun L : List ℕ => decide (L.length < k) ||
        (decide (L.length = k) && (decide (L ∈ P ∨ 0 ∉ L) || !(L.all (fun x => !(L.any (fun z => decide (x < z))) ||
        L.any (fun y => decide (x < y ∧ y ≤ x + 2*n))))))) ps hp L sub hL
  have hcard : T.card ≤ U.length := (card_le_card hu).trans U.toFinset_card_le
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with h | ⟨h,hp'⟩
  · omega
  have he := eq_of_subset_of_card_le hu (U.toFinset_card_le.trans (by omega))
  refine Or.inr ⟨by omega,U,?_,he⟩
  rw [he] at hg
  rcases hp' with hmem | hbad
  · exact hmem.resolve_right (fun h => h (List.mem_toFinset.mp (he ▸ h0 : 0 ∈ U.toFinset)))
  · rw [(gap_test n U).mpr hg] at hbad
    contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem upper1 (T : Finset ℕ) (h0 : 0 ∈ T) (ha : IsAdmissible T)
    (hg : HasGapsAtMost 1 T) :
    T.card < 2 ∨ (T.card = 2 ∧ ∃ L ∈ ([
    [0,2]] : List (List ℕ)), T = L.toFinset) := by
  refine sieve 1 3 6 2 2 _ [] (by decide +kernel) (by decide +kernel) ?_ T h0 ha hg
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem upper2 (T : Finset ℕ) (h0 : 0 ∈ T) (ha : IsAdmissible T)
    (hg : HasGapsAtMost 2 T) :
    T.card < 6 ∨ (T.card = 6 ∧ ∃ L ∈ ([
    [0,4,6,10,12,16]] : List (List ℕ)), T = L.toFinset) := by
  refine sieve 2 5 30 6 16 _ [] (by decide +kernel) (by decide +kernel) ?_ T h0 ha hg
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem upper3 (T : Finset ℕ) (h0 : 0 ∈ T) (ha : IsAdmissible T)
    (hg : HasGapsAtMost 3 T) :
    T.card < 19 ∨ (T.card = 19 ∧ ∃ L ∈ ([
    [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78],
    [0,2,6,8,12,18,20,26,30,36,42,48,50,56,60,62,68,72,78],
    [0,4,6,10,16,18,24,28,30,34,40,46,48,54,58,60,66,70,76],
    [0,6,10,16,18,22,28,30,36,42,46,48,52,58,60,66,70,72,76],
    [0,6,10,16,18,22,28,30,36,42,48,52,58,60,66,70,72,76,78],
    [0,6,10,16,22,28,30,36,42,46,48,52,58,60,66,70,72,76,78]] : List (List ℕ)), T = L.toFinset) := by
  refine sieve 3 7 210 19 78 _ [11] (by decide +kernel) (by decide +kernel) ?_ T h0 ha hg
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
/-- For gaps at most eight the 210-wheel leaves at most 46 offsets.
Refine modulo 11, 13 and 19. Two surviving 41-sets are ruled out by a gap of 14. -/
theorem upper4 (T : Finset ℕ) (h0 : 0 ∈ T) (ha : IsAdmissible T)
    (hg : HasGapsAtMost 4 T) :
    T.card < 41 ∨ (T.card = 41 ∧ ∃ L ∈ ([
    [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140,146,152,156,158,162,168,176,182,186,188],
    [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,102,110,116,120,128,132,138,140,146,152,156,158,162,168,176,180,182,186,188],
    [0,2,6,8,12,20,26,30,32,36,42,48,50,56,60,68,72,78,86,90,92,98,102,110,116,120,126,132,138,140,146,152,156,158,162,168,170,176,182,186,188],
    [0,2,6,8,12,20,26,30,32,36,42,48,50,56,60,68,72,78,86,92,98,102,110,116,120,126,132,138,140,146,152,156,158,162,168,170,176,180,182,186,188],
    [0,2,6,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140,146,152,156,158,162,168,176,180,182,186,188],
    [0,2,6,12,20,26,30,32,36,42,48,50,56,60,68,72,78,86,90,92,98,102,110,116,120,126,132,138,140,146,152,156,158,162,168,170,176,180,182,186,188]] : List (List ℕ)), T = L.toFinset) := by
  refine sieve 4 7 210 41 188 _ [11,13,19] (by decide +kernel) (by decide +kernel) ?_ T h0 ha hg
  decide +kernel


/-- A short certificate checks the lower bound as well. No prime larger
than the size can obstruct admissibility. -/
theorem realize (n k : ℕ) (P : List (List ℕ))
    (check : ∀ L ∈ P, 0 ∈ L ∧ L.length = k ∧ L.Nodup ∧
      L.all (fun x => !(L.any (fun z => decide (x < z))) ||
        L.any (fun y => decide (x < y ∧ y ≤ x + 2*n))) = true ∧
      ∀ p ∈ List.range (k+1), Nat.Prime p →
        ∃ r ∈ List.range p, ∀ t ∈ L, ¬ p ∣ r+t) :
    ∀ L ∈ P, 0 ∈ L.toFinset ∧ IsAdmissible L.toFinset ∧
      HasGapsAtMost n L.toFinset ∧ L.toFinset.card = k := by
  intro L hL
  obtain ⟨h0,hlen,hnd,hg,hp⟩ := check L hL
  have hc := (List.toFinset_card_of_nodup hnd).trans hlen
  refine ⟨List.mem_toFinset.mpr h0,?_,(gap_test n L).mp hg,hc⟩
  intro p hpr
  by_cases h : k < p
  · exact lt_of_le_of_lt card_image_le (hc.symm ▸ h)
  obtain ⟨r,_,hr⟩ := hp p (List.mem_range.mpr (by omega)) hpr
  exact (local_shift_iff _ _ hpr).mpr ⟨r,fun t ht => hr t (List.mem_toFinset.mp ht)⟩


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem lower1 :
    ∀ L ∈ ([
    [0,2]] : List (List ℕ)),
      0 ∈ L.toFinset ∧ IsAdmissible L.toFinset ∧
      HasGapsAtMost 1 L.toFinset ∧ L.toFinset.card = 2 := by
  apply realize
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem lower2 :
    ∀ L ∈ ([
    [0,4,6,10,12,16]] : List (List ℕ)),
      0 ∈ L.toFinset ∧ IsAdmissible L.toFinset ∧
      HasGapsAtMost 2 L.toFinset ∧ L.toFinset.card = 6 := by
  apply realize
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem lower3 :
    ∀ L ∈ ([
    [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78],
    [0,2,6,8,12,18,20,26,30,36,42,48,50,56,60,62,68,72,78],
    [0,4,6,10,16,18,24,28,30,34,40,46,48,54,58,60,66,70,76],
    [0,6,10,16,18,22,28,30,36,42,46,48,52,58,60,66,70,72,76],
    [0,6,10,16,18,22,28,30,36,42,48,52,58,60,66,70,72,76,78],
    [0,6,10,16,22,28,30,36,42,46,48,52,58,60,66,70,72,76,78]] : List (List ℕ)),
      0 ∈ L.toFinset ∧ IsAdmissible L.toFinset ∧
      HasGapsAtMost 3 L.toFinset ∧ L.toFinset.card = 19 := by
  apply realize
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem lower4 :
    ∀ L ∈ ([
    [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140,146,152,156,158,162,168,176,182,186,188],
    [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,102,110,116,120,128,132,138,140,146,152,156,158,162,168,176,180,182,186,188],
    [0,2,6,8,12,20,26,30,32,36,42,48,50,56,60,68,72,78,86,90,92,98,102,110,116,120,126,132,138,140,146,152,156,158,162,168,170,176,182,186,188],
    [0,2,6,8,12,20,26,30,32,36,42,48,50,56,60,68,72,78,86,92,98,102,110,116,120,126,132,138,140,146,152,156,158,162,168,170,176,180,182,186,188],
    [0,2,6,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140,146,152,156,158,162,168,176,180,182,186,188],
    [0,2,6,12,20,26,30,32,36,42,48,50,56,60,68,72,78,86,90,92,98,102,110,116,120,126,132,138,140,146,152,156,158,162,168,170,176,180,182,186,188]] : List (List ℕ)),
      0 ∈ L.toFinset ∧ IsAdmissible L.toFinset ∧
      HasGapsAtMost 4 L.toFinset ∧ L.toFinset.card = 41 := by
  apply realize
  decide +kernel


/-- Thus a finite list of potential maximizers gives an exact equivalence.
Only one member needs to recur, without a conjecture about all admissible tuples. -/
theorem small_iff {n k : ℕ} {P : List (List ℕ)}
    (upper : ∀ T : Finset ℕ, 0 ∈ T → IsAdmissible T → HasGapsAtMost n T →
      T.card < k ∨ (T.card = k ∧ ∃ L ∈ P, T = L.toFinset))
    (lower : ∀ L ∈ P, 0 ∈ L.toFinset ∧ IsAdmissible L.toFinset ∧
      HasGapsAtMost n L.toFinset ∧ L.toFinset.card = k)
    (hne : P ≠ []) :
    (∀ T : Finset ℕ, 0 ∈ T → IsAdmissible T → HasGapsAtMost n T →
      (∀ U : Finset ℕ, 0 ∈ U → IsAdmissible U → HasGapsAtMost n U → U.card ≤ T.card) →
      Set.Infinite {C : Finset ℕ | C.card = T.card ∧ IsPrimeCluster n C}) ↔
      ∃ L ∈ P, ∀ B : ℕ, ∃ x > B, ∀ t ∈ L, Nat.Prime (x+t) := by
  constructor
  · intro h
    obtain ⟨L,hL⟩ := List.exists_mem_of_ne_nil P hne
    obtain ⟨hz,ha,hg,hk⟩ := lower L hL
    have hi := h _ hz ha hg (by
      intro U hu hv hw
      rcases upper U hu hv hw with hlt | ⟨he,_⟩ <;> omega)
    obtain ⟨U,hu,hu0,hua,hug,hp⟩ := one_shape (card_pos.mpr ⟨0,hz⟩) hi
    rcases upper U hu0 hua hug with hlt | ⟨_,V,hV,rfl⟩
    · omega
    exact ⟨V,hV,fun B => by
      obtain ⟨x,hx,ht⟩ := hp B
      exact ⟨x,hx,fun t h => ht t (List.mem_toFinset.mpr h)⟩⟩
  · rintro ⟨L,hL,hp⟩ T h0 ha hg hm
    obtain ⟨hz,hA,hG,hk⟩ := lower L hL
    have hb := hm _ hz hA hG
    have he : T.card = L.toFinset.card := by
      rcases upper T h0 ha hg with hlt | ⟨he,_⟩ <;> omega
    rw [he]
    apply many_shifts hz hG
    intro B
    obtain ⟨x,hx,ht⟩ := hp B
    exact ⟨x,hx,fun t h => ht t (List.mem_toFinset.mp h)⟩

theorem widen {n : ℕ} {T : Finset ℕ} (hg : HasGapsAtMost n T) :
    HasGapsAtMost (n+1) T := by
  intro x hx hy
  obtain ⟨y,h,h',h''⟩ := hg x hx hy
  exact ⟨y,h,h',by omega⟩

/-- Recurrence of the twin and sextuplet patterns. -/
def H1 : Prop :=
  (∃ L ∈ ([
    [0,2]] : List (List ℕ)),
      ∀ B : ℕ, ∃ x > B, ∀ t ∈ L, Nat.Prime (x+t)) ∧
  (∃ L ∈ ([
    [0,4,6,10,12,16]] : List (List ℕ)),
      ∀ B : ℕ, ∃ x > B, ∀ t ∈ L, Nat.Prime (x+t))

/-- One of the six nineteen-element patterns recurs. -/
def H2 : Prop :=
  ∃ L ∈ ([
    [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78],
    [0,2,6,8,12,18,20,26,30,36,42,48,50,56,60,62,68,72,78],
    [0,4,6,10,16,18,24,28,30,34,40,46,48,54,58,60,66,70,76],
    [0,6,10,16,18,22,28,30,36,42,46,48,52,58,60,66,70,72,76],
    [0,6,10,16,18,22,28,30,36,42,48,52,58,60,66,70,72,76,78],
    [0,6,10,16,22,28,30,36,42,46,48,52,58,60,66,70,72,76,78]] : List (List ℕ)),
      ∀ B : ℕ, ∃ x > B, ∀ t ∈ L, Nat.Prime (x+t)

/-- One of the six forty-one-element patterns recurs. -/
def H3 : Prop :=
  ∃ L ∈ ([
    [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140,146,152,156,158,162,168,176,182,186,188],
    [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,102,110,116,120,128,132,138,140,146,152,156,158,162,168,176,180,182,186,188],
    [0,2,6,8,12,20,26,30,32,36,42,48,50,56,60,68,72,78,86,90,92,98,102,110,116,120,126,132,138,140,146,152,156,158,162,168,170,176,182,186,188],
    [0,2,6,8,12,20,26,30,32,36,42,48,50,56,60,68,72,78,86,92,98,102,110,116,120,126,132,138,140,146,152,156,158,162,168,170,176,180,182,186,188],
    [0,2,6,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140,146,152,156,158,162,168,176,180,182,186,188],
    [0,2,6,12,20,26,30,32,36,42,48,50,56,60,68,72,78,86,90,92,98,102,110,116,120,126,132,138,140,146,152,156,158,162,168,170,176,180,182,186,188]] : List (List ℕ)),
      ∀ B : ℕ, ∃ x > B, ∀ t ∈ L, Nat.Prime (x+t)

/-- Larger record widths only. Some single optimal shape has arbitrarily
large prime translates whenever the previous width cannot attain its size. -/
def H4 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ T : Finset ℕ,
    0 ∈ T → IsAdmissible T → HasGapsAtMost n T →
    (∀ U : Finset ℕ, 0 ∈ U → IsAdmissible U → HasGapsAtMost n U → U.card ≤ T.card) →
    (∀ U : Finset ℕ, 0 ∈ U → IsAdmissible U → HasGapsAtMost (n-1) U → U.card < T.card) →
    ∃ U : Finset ℕ, U.card = T.card ∧ 0 ∈ U ∧ IsAdmissible U ∧ HasGapsAtMost n U ∧
      ∀ B : ℕ, ∃ x > B, ∀ t ∈ U, Nat.Prime (x+t)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a399821.main := by
  intro h1 h2 h3 h4 n
  induction n with
  | zero => exact fun T hz _ hg _ => offset_zero T hz hg
  | succ n ih =>
    by_cases hsmall : n < 4
    · interval_cases n
      · exact (small_iff upper1 lower1 (by decide)).mpr h1.1
      · exact (small_iff upper2 lower2 (by decide)).mpr h1.2
      · exact (small_iff upper3 lower3 (by decide)).mpr h2
      · exact (small_iff upper4 lower4 (by decide)).mpr h3
    intro T hz ha hg hm
    by_cases hr : ∀ U : Finset ℕ, 0 ∈ U → IsAdmissible U → HasGapsAtMost n U → U.card < T.card
    · obtain ⟨U,he,h0,_,hgu,hp⟩ := h4 (n+1) (by omega) T hz ha hg hm hr
      rw [← he]
      exact many_shifts h0 hgu hp
    · push Not at hr
      obtain ⟨U,h0,hA,hG,hle⟩ := hr
      have he := le_antisymm (hm U h0 hA (widen hG)) hle
      have hi := ih U h0 hA hG (fun V hv hw hg' => (hm V hv hw (widen hg')).trans hle)
      refine hi.mono ?_
      rintro C ⟨hc,hp,hg'⟩
      exact ⟨hc.trans he,hp,widen hg'⟩

/-- The four recurrence problems are also necessary. -/
theorem exact_reduction :
    (type_of% @OMA.S_oeis_a399821.main) ↔ H1 ∧ H2 ∧ H3 ∧ H4 := by
  refine ⟨fun h => ⟨⟨(small_iff upper1 lower1 (by decide)).mp (h 1),
    (small_iff upper2 lower2 (by decide)).mp (h 2)⟩,
    (small_iff upper3 lower3 (by decide)).mp (h 3),
    (small_iff upper4 lower4 (by decide)).mp (h 4),?_⟩,
    fun ⟨a,b,c,d⟩ => main a b c d⟩
  intro n _ T hz ha hg hm _
  exact one_shape (card_pos.mpr ⟨0,hz⟩) (h n T hz ha hg hm)

end OMA.R_oeis_a399821_R2
