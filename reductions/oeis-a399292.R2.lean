import OMAStatements.S_oeis_a399292

-- Credit: @kumagi
-- Source: https://oeis.org/A399292
-- The gap lemma, primorial bound and sorted enumeration below adapt R1.
-- Credit: @Air-crypto
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a399292.R1.lean (via LTS Wiki)
-- The wheel argument also draws on my A399821 reduction in PR 391219.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/391219

namespace OMA.R_oeis_a399292_R2

/-- An interval of G missing integers cannot lie between the ends of this tuple. -/
lemma impossible_gap {m G : ℕ} {t : Fin (m+1) → ℕ}
    (hd : ∀ i : Fin m, t i.succ - t i.castSucc ≤ G)
    {s : ℕ} (hs : t 0 < s) (he : s ≤ t (Fin.last m))
    (hmiss : ∀ i, ¬ (s ≤ t i ∧ t i < s+G)) : False := by
  let W (i : ℕ) : Prop := ∃ j : Fin (m+1), j.val = i ∧ s ≤ t j
  let (i : ℕ) : Decidable (W i) := Classical.propDecidable _
  have hex : ∃ i, W i := ⟨m, Fin.last m, rfl, he⟩
  obtain ⟨j,hj,hjt⟩ := Nat.find_spec hex
  have hjpos : 0 < j.val := by
    have hj0 : j ≠ 0 := fun h => (not_le.mpr hs) (h ▸ hjt)
    exact Nat.pos_of_ne_zero (fun hz => hj0 (Fin.ext hz))
  let i : Fin m := ⟨j.val-1, by omega⟩
  have hij : i.succ = j := by
    apply Fin.ext
    change j.val-1+1 = j.val
    omega
  have hlt : (i.castSucc : Fin (m+1)).val < Nat.find hex := by
    change j.val-1 < Nat.find hex
    omega
  have hi : t i.castSucc < s := by
    by_contra! h
    exact Nat.find_min hex hlt ⟨_, rfl, h⟩
  have hhigh : s+G ≤ t j := by
    by_contra! h
    exact hmiss j ⟨hjt,h⟩
  have hgap := hd i
  rw [hij] at hgap
  omega

/-- The omitted residue classes give a uniform block immediately beyond a
tuple's left endpoint, within one primorial period. -/
lemma primorial_bound (n m : ℕ) (t : Fin (m+1) → ℕ) (ht : (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r)) :
    (t (Fin.last m) - t 0) ≤ primorial (2*n+1) := by
  classical
  rcases ht with ⟨hmono,hgap,havoid⟩
  choose r hr hmiss using havoid
  let S := Nat.primesLE (2*n+1)
  let R (p : ℕ) := if h : Nat.Prime p then r p h else 0
  let start := t 0
  let residue (p : ℕ) := R p + p - start % p
  have hpp : Set.Pairwise (↑S : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr hpq
  have hpz : ∀ p ∈ S, p ≠ 0 := fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  let z := Nat.chineseRemainderOfFinset residue id S hpz hpp
  have hz : z.val < primorial (2*n+1) := by
    have h := Nat.chineseRemainderOfFinset_lt_prod residue id hpz hpp
    change z.val < ∏ p ∈ S, p at h
    rwa [primorial_eq_prod_primesLE]
  have shift (p : ℕ) (hp : p ∈ S) : start + z.val ≡ R p [MOD p] := by
    have hp' : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
    have hr' : start%p < p := Nat.mod_lt _ hp'
    have he : start%p + residue p = R p+p := by
      dsimp [residue]
      omega
    calc
      _ ≡ start%p + residue p [MOD p] := (Nat.mod_modEq _ _).symm.add (z.property p hp)
      _ = R p+p := he
      _ ≡ R p [MOD p] := Nat.modEq_add_modulus_iff.mp (Nat.ModEq.rfl)
  have avoid_interval (i : Fin (m+1)) (hd : start+z.val+2 ≤ t i)
      (hu : t i < start+z.val+2+2*n) : False := by
    let d := t i - (start+z.val)
    have hd2 : 2 ≤ d := by dsimp [d]; omega
    have hdtop : d ≤ 2*n+1 := by dsimp [d]; omega
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega : d ≠ 1)
    have hdp : p ∣ d := Nat.minFac_dvd d
    have hple : p ≤ 2*n+1 := (Nat.le_of_dvd (by omega : 0 < d) hdp).trans hdtop
    have hpS : p ∈ S := Nat.mem_primesLE.mpr ⟨hple,hp⟩
    have hz' : d ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdp
    have hsum := (shift p hpS).add hz'
    have htEq : start+z.val+d = t i := by dsimp [d]; omega
    rw [htEq, add_zero] at hsum
    change t i % p = R p % p at hsum
    have heq : R p = r p hp := dif_pos hp
    rw [heq, Nat.mod_eq_of_lt (hr p hp)] at hsum
    exact hmiss p hp i hsum
  by_contra! hb
  have he : start+z.val+2 ≤ t (Fin.last m) := by
    dsimp [start] at *
    omega
  exact impossible_gap hgap (by dsimp [start]; omega) he
    (fun i hi => avoid_interval i hi.1 hi.2)


lemma maximum_exists (n : ℕ) : ∃ M : ℕ, (∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M) ∧ (∃ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M) := by
  classical
  let F : Set ℕ := {M | (∃ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M)}
  let P := primorial (2*n+1)
  let S := (Finset.range (P+1)).filter fun M => M ∈ F
  have hm0 : 0 ∈ F := by
    refine ⟨0, fun _ : Fin 1 => 0, ⟨?_, ?_, ?_⟩, by rfl⟩
    · intro i j hij
      exact False.elim (by omega : False)
    · intro i
      exact Fin.elim0 i
    · intro q hq
      exact ⟨1, hq.one_lt, fun i => by simp⟩
  have hS : ∀ M, M ∈ S ↔ M ∈ F := by
    intro M
    change M ∈ (Finset.range (P+1)).filter (fun M => M ∈ F) ↔ _
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact And.right
    · intro h
      obtain ⟨m,t,ht,he⟩ := h
      exact ⟨by rw [← he]; exact Nat.lt_succ_of_le (primorial_bound n m t ht), ⟨m,t,ht,he⟩⟩
  have hne : S.Nonempty := ⟨0,(hS 0).mpr hm0⟩

  refine ⟨S.max' hne,?_,(hS _).mp (Finset.max'_mem _ _)⟩
  intro m t ht
  exact Finset.le_max' _ _ ((hS _).mpr ⟨m,t,ht,rfl⟩)

/-- Express the gap condition as nonempty sliding windows after normalization. -/
lemma hits {m n M : ℕ} {t : Fin (m+1) → ℕ}
    (ht : (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r)) (he : M ≤ (t (Fin.last m) - t 0)) :
    ∀ a < M, ∃ i, a < t i - t 0 ∧ t i - t 0 ≤ a+2*n := by
  intro a ha
  by_contra! h
  apply impossible_gap ht.2.1 (s := t 0+a+1) (by omega) (by omega)
  intro i hi
  have := h i (by omega)
  omega

/-- CRT embeds every tuple, translated to zero, in the units of any wheel. -/
lemma wheel {m n : ℕ} {t : Fin (m+1) → ℕ} (ht : (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r)) (y : ℕ) :
    ∃ b < primorial y, ∀ i, (b+(t i-t 0)).gcd (primorial y) = 1 := by
  classical
  choose r hr hmiss using ht.2.2
  let S := Nat.primesLE y
  let R (p : ℕ) := if h : Nat.Prime p then r p h else 0
  let residue (p : ℕ) := t 0 + (p - R p)
  have hpp : Set.Pairwise (↑S : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr hpq
  have hpz : ∀ p ∈ S, p ≠ 0 := fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  let z := Nat.chineseRemainderOfFinset residue id S hpz hpp
  have hz : z.val < primorial y := by
    have h := Nat.chineseRemainderOfFinset_lt_prod residue id hpz hpp
    change z.val < ∏ p ∈ S, p at h
    rwa [primorial_eq_prod_primesLE]

  refine ⟨z.val,hz,?_⟩
  intro i
  apply Nat.coprime_of_dvd
  intro p hp hd hpw
  have hpS : p ∈ S := Nat.mem_primesLE.mpr ⟨hp.dvd_primorial_iff.mp hpw,hp⟩
  have h := (z.property p hpS).add_right (t i-t 0)
  have hir : t 0 ≤ t i := ht.1.monotone (Fin.zero_le _)
  have hR : R p = r p hp := dif_pos hp
  have he : residue p + (t i-t 0) + r p hp = t i+p := by
    dsimp [residue]
    rw [hR]
    have := hr p hp
    omega
  have hv : t i+p ≡ r p hp [MOD p] := by
    rw [← he]
    simpa using (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)).add_right (r p hp)
  have hh := Nat.modEq_add_modulus_iff.mp hv.symm |>.symm
  exact hmiss p hp i (by simpa [Nat.ModEq,Nat.mod_eq_of_lt (hr p hp)] using hh)

/-- The last window may extend beyond M. Trim the witnesses to the
first chosen endpoint at or beyond M, and use that endpoint in the tail. -/
lemma finish {n M : ℕ} {P : ℕ → Prop} (hz : P 0)
    (h : ∀ a < M, ∃ x, a < x ∧ x ≤ a+2*n ∧ P x) :
    ∃ N, M ≤ N ∧ N ≤ M+2*n ∧ P N ∧
      ∀ a < N, ∃ x, a < x ∧ x ≤ a+2*n ∧ x ≤ N ∧ P x := by
  by_cases hm : M = 0
  · exact ⟨0,by omega,by omega,hz,by simp⟩
  obtain ⟨N,hN,hn,hp⟩ := h (M-1) (by omega)
  refine ⟨N,by omega,by omega,hp,?_⟩
  intro a ha
  by_cases h' : N ≤ a+2*n
  · exact ⟨N,ha,h',le_rfl,hp⟩
  obtain ⟨x,hx,hx',hpx⟩ := h a (by omega)
  exact ⟨x,hx,hx',by omega,hpx⟩

/-- Sort all selected points. In particular, taking P to be primality
includes every prime of the interval and preserves the gap cap. -/
lemma enumerate {n M : ℕ} {P : ℕ → Prop} (hP : P 0) (he : P M)
    (hw : ∀ a < M, ∃ x, a < x ∧ x ≤ a+2*n ∧ x ≤ M ∧ P x)
    (ha : ∀ q : ℕ, q.Prime → ∃ r < q, ∀ x ≤ M, P x → x%q ≠ r) :
    ∃ (m : ℕ) (t : Fin (m+1) → ℕ), t 0 = 0 ∧ (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M ∧
      ∀ x : ℕ, (x ≤ M ∧ P x) ↔ ∃ i, t i = x := by
  classical
  let S := (Finset.range (M+1)).filter P
  have hs (i : ℕ) : i ∈ S ↔ i ≤ M ∧ P i := by simp [S]
  have h0 : 0 ∈ S := (hs _).mpr ⟨Nat.zero_le _,hP⟩
  have hmax : M ∈ S := (hs _).mpr ⟨le_rfl,he⟩
  have hcard : 0 < S.card := Finset.card_pos.mpr ⟨0,h0⟩
  let l := S.card - 1
  have heq : S.card = l+1 := by dsimp [l]; omega
  let u := S.orderEmbOfFin heq
  have huinc : StrictMono u := u.strictMono
  have humem (i) : u i ∈ S := S.orderEmbOfFin_mem _ _
  have huv (x : ℕ) (hx : x ∈ S) : ∃ i, u i = x := by
    have h := S.range_orderEmbOfFin heq
    change Set.range u = S at h
    show x ∈ Set.range u
    rw [h]
    exact hx
  have hu0 : u 0 = 0 := by
    obtain ⟨i,hi⟩ := huv 0 h0
    have h := huinc.monotone (Fin.zero_le i)
    omega
  have huM : u (Fin.last l) = M := by
    obtain ⟨i,hi⟩ := huv M hmax
    have h := huinc.monotone (Fin.le_last i)
    have hmb := (hs _).mp (humem (Fin.last l))
    omega

  have hugap (i : Fin l) : u i.succ - u i.castSucc ≤ 2*n := by
    by_contra! h
    have hi := huinc.monotone (Fin.le_last i.succ)
    obtain ⟨x,hx,hx',hxM,hpx⟩ := hw (u i.castSucc) (by omega)
    obtain ⟨k,hk⟩ := huv x ((hs _).mpr ⟨hxM,hpx⟩)
    have h₁ : i.castSucc < k := huinc.lt_iff_lt.mp (by omega)
    have h₂ : k < i.succ := huinc.lt_iff_lt.mp (by omega)
    change i.val < k.val at h₁
    change k.val < i.val+1 at h₂
    omega
  refine ⟨l,u,hu0,⟨huinc,hugap,?_⟩,by simp [huM,hu0],?_⟩
  · intro q hq
    obtain ⟨r,hr,hm⟩ := ha q hq
    exact ⟨r,hr,fun i => hm _ ((hs _).mp (humem i)).1 ((hs _).mp (humem i)).2⟩
  · intro x
    exact ⟨fun h => huv x ((hs _).mpr h),fun ⟨i,hi⟩ => (hs _).mp (hi ▸ humem i)⟩


/-- A rough translate of the required width can be obtained at a single
finite cutoff, even when the maximizing tuple does not start at zero. -/
lemma local_test {n M : ℕ} (h : (∃ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M)) : (∃ r : ℕ, r.gcd (primorial (M+2*n+1)) = 1 ∧
      ∀ a < M, ∃ x : ℕ, a < x ∧ x ≤ a+2*n ∧ (r+x).gcd (primorial (M+2*n+1)) = 1) := by
  obtain ⟨m,t,ht,he⟩ := h
  obtain ⟨r,_,hr⟩ := wheel ht (M+2*n+1)
  refine ⟨r,by simpa using hr 0,?_⟩
  intro a ha
  obtain ⟨i,hi,hi'⟩ := hits ht he.ge a ha
  exact ⟨_,hi,hi',hr i⟩

lemma local_bound {n M D : ℕ} (h : (∃ r : ℕ, r.gcd (primorial (M+2*n+1)) = 1 ∧
      ∀ a < M, ∃ x : ℕ, a < x ∧ x ≤ a+2*n ∧ (r+x).gcd (primorial (M+2*n+1)) = 1))
    (hc : (∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ D)) : M ≤ D := by
  obtain ⟨r,hr,hw⟩ := h
  let P := fun x : ℕ => (r+x).gcd (primorial (M+2*n+1)) = 1
  have hz : P 0 := by simpa [P] using hr
  obtain ⟨N,hN,hn,hp,hg⟩ := finish hz hw
  have ha : ∀ q : ℕ, q.Prime → ∃ b < q, ∀ x ≤ N, P x → x%q ≠ b := by
    intro q hq
    by_cases h : q ≤ M+2*n+1
    · refine ⟨(q-r%q)%q,Nat.mod_lt _ hq.pos,?_⟩
      intro x _ hx he
      have hd : q ∣ r+x := by
        apply Nat.modEq_zero_iff_dvd.mp
        calc
          r+x ≡ r%q + (q-r%q) [MOD q] := (Nat.mod_modEq _ _).symm.add he
          _ = q := Nat.add_sub_of_le (Nat.mod_lt _ hq.pos).le
          _ ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
      have hd' := Nat.dvd_gcd hd (hq.dvd_primorial_iff.mpr h)
      change (r+x).gcd (primorial (M+2*n+1)) = 1 at hx
      rw [hx] at hd'
      exact hq.ne_one (Nat.dvd_one.mp hd')
    · refine ⟨N+1,by omega,fun x hx _ => ?_⟩
      rw [Nat.mod_eq_of_lt (by omega : x < q)]
      omega
  obtain ⟨m,t,_,ht,he,_⟩ := enumerate hz hp hg ha
  exact hN.trans (he ▸ hc m t ht)

lemma prime_test {n M : ℕ} (hc : (∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M)) (hr : (∀ B : ℕ, ∃ p > B, Nat.Prime p ∧
    ∀ a < M, ∃ x : ℕ, a < x ∧ x ≤ a+2*n ∧ Nat.Prime (p+x))) : (∀ B : ℕ, ∃ (p m : ℕ) (t : Fin (m+1) → ℕ),
      B < p ∧ t 0 = 0 ∧ (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M ∧
      ∀ q : ℕ, (q.Prime ∧ p ≤ q ∧ q ≤ p+M) ↔ ∃ i, q = p+t i) := by
  intro B
  obtain ⟨p,hp,hpr,hw⟩ := hr (max B (M+2*n+1))
  let P := fun x : ℕ => (p+x).Prime
  have hz : P 0 := by simpa [P] using hpr
  obtain ⟨N,hN,hn,hpe,hg⟩ := finish hz hw
  have ha : ∀ q : ℕ, q.Prime → ∃ b < q, ∀ x ≤ N, P x → x%q ≠ b := by
    intro q hq
    by_cases h : q < p
    · refine ⟨(q-p%q)%q,Nat.mod_lt _ hq.pos,?_⟩
      intro x _ hx he
      have hd : q ∣ p+x := by
        apply Nat.modEq_zero_iff_dvd.mp
        calc
          p+x ≡ p%q + (q-p%q) [MOD q] := (Nat.mod_modEq _ _).symm.add he
          _ = q := Nat.add_sub_of_le (Nat.mod_lt _ hq.pos).le
          _ ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
      exact (Nat.prime_def_lt'.mp hx).2 q hq.two_le (by omega) hd
    · refine ⟨N+1,by omega,fun x hx _ => ?_⟩
      rw [Nat.mod_eq_of_lt (by omega : x < q)]
      omega
  obtain ⟨m,t,h0,ht,he,hmem⟩ := enumerate hz hpe hg ha
  have : N ≤ M := he ▸ hc m t ht
  obtain rfl : N = M := by omega
  refine ⟨p,m,t,by omega,h0,ht,he,?_⟩
  intro q
  constructor
  · rintro ⟨hq,hpq,hqe⟩
    obtain ⟨i,hi⟩ := (hmem (q-p)).mp ⟨by omega,by simpa [P,Nat.add_sub_of_le hpq] using hq⟩
    exact ⟨i,by omega⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨hi,hi'⟩ := (hmem (t i)).mpr ⟨i,rfl⟩
    exact ⟨hi',by omega,by omega⟩

lemma hit_primes {n D M : ℕ} (hle : M ≤ D) (h : (∀ B : ℕ, ∃ (p m : ℕ) (t : Fin (m+1) → ℕ),
      B < p ∧ t 0 = 0 ∧ (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = D ∧
      ∀ q : ℕ, (q.Prime ∧ p ≤ q ∧ q ≤ p+D) ↔ ∃ i, q = p+t i)) :
    (∀ B : ℕ, ∃ p > B, Nat.Prime p ∧
    ∀ a < M, ∃ x : ℕ, a < x ∧ x ≤ a+2*n ∧ Nat.Prime (p+x)) := by
  intro B
  obtain ⟨p,m,t,hp,h0,ht,he,hmem⟩ := h B
  have hp' (i) : Nat.Prime (p+t i) := ((hmem _).mpr ⟨i,rfl⟩).1
  refine ⟨p,hp,by simpa [h0] using hp' 0,?_⟩
  intro a ha
  obtain ⟨i,hi,hi'⟩ := hits ht (hle.trans he.ge) a ha
  rw [h0,Nat.sub_zero] at hi hi'
  exact ⟨_,hi,hi',hp' i⟩

/-- Equivalence for an arbitrary gap cap. No maximization appears in the
window implication, and even the final hit may overshoot the threshold. -/
lemma window_iff (n : ℕ) :
    (∃ M : ℕ, (∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M) ∧
    (∀ B : ℕ, ∃ (p m : ℕ) (t : Fin (m+1) → ℕ),
      B < p ∧ t 0 = 0 ∧ (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M ∧
      ∀ q : ℕ, (q.Prime ∧ p ≤ q ∧ q ≤ p+M) ↔ ∃ i, q = p+t i)) ↔
    ∀ M : ℕ, (∃ r : ℕ, r.gcd (primorial (M+2*n+1)) = 1 ∧
      ∀ a < M, ∃ x : ℕ, a < x ∧ x ≤ a+2*n ∧ (r+x).gcd (primorial (M+2*n+1)) = 1) → (∀ B : ℕ, ∃ p > B, Nat.Prime p ∧
    ∀ a < M, ∃ x : ℕ, a < x ∧ x ≤ a+2*n ∧ Nat.Prime (p+x)) := by
  constructor
  · rintro ⟨D,hc,ho⟩ M h
    exact hit_primes (local_bound h hc) ho
  · intro h
    obtain ⟨M,hc,ha⟩ := maximum_exists n
    exact ⟨M,hc,prime_test hc (h M (local_test ha))⟩


/-- A finite positive certificate for an attainable span. -/
lemma lower (n M : ℕ) (L : List ℕ)
    (hl : 0 ∈ L ∧ M ∈ L ∧
      (∀ a ∈ List.range M, ∃ x ∈ L, a < x ∧ x ≤ a+2*n ∧ x ≤ M) ∧
      (∀ p ∈ List.range (M+2), Nat.Prime p →
        ∃ r ∈ List.range p, ∀ x ∈ L, x%p ≠ r)) : (∃ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M) := by
  obtain ⟨h0,hM,hw,hp⟩ := hl
  have ha : ∀ q : ℕ, q.Prime → ∃ b < q, ∀ x ≤ M, x ∈ L → x%q ≠ b := by
    intro q hq
    by_cases h : q < M+2
    · obtain ⟨r,hr,hm⟩ := hp q (List.mem_range.mpr h) hq
      exact ⟨r,List.mem_range.mp hr,fun x _ hx => hm x hx⟩
    refine ⟨M+1,by omega,fun x hx _ => ?_⟩
    rw [Nat.mod_eq_of_lt (by omega : x < q)]
    omega
  obtain ⟨m,t,_,ht,he,_⟩ := enumerate (n := n) (P := fun x => x ∈ L) h0 hM (by
    intro a ha
    obtain ⟨x,hx,hx',hu,hb⟩ := hw a (List.mem_range.mpr ha)
    exact ⟨x,hx',hu,hb,hx⟩) ha
  exact ⟨m,t,ht,he⟩

/-- Each wheel start either stops too soon or is blocked just after M.
In the latter case record small sets of offsets which every reaching
tuple has to hit. Each set contains zero or covers a full window of units. -/
lemma upper (n M W y : ℕ) (Cs : List (List (List ℕ))) (hW : primorial y = W)
    (cert : ∀ r ∈ List.range W, r.gcd W = 1 →
      (∃ a ∈ List.range M, ∀ j ∈ List.range (2*n), (r+(a+j+1)).gcd W ≠ 1) ∨
      ((∀ j ∈ List.range (2*n), (r+(M+j+1)).gcd W ≠ 1) ∧
        ∃ C ∈ Cs, ∀ L ∈ C, 0 ∈ L ∨
          ∃ a ∈ List.range M, ∀ j ∈ List.range (2*n),
            (r+(a+j+1)).gcd W = 1 → a+j+1 ∈ L)) :
    (∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → M ≤ (t (Fin.last m) - t 0) →
    (t (Fin.last m) - t 0) = M ∧ ∃ C ∈ Cs, ∀ L ∈ C, ∃ i, t i - t 0 ∈ L) := by
  intro m t ht hM
  obtain ⟨r,hr,hw⟩ := wheel ht y
  rw [hW] at hr hw
  have hz : r.gcd W = 1 := by simpa using hw 0
  have cross (a : ℕ) (ha : a < (t (Fin.last m) - t 0)) :
      ∃ i, ∃ j ∈ List.range (2*n), t i - t 0 = a+j+1 ∧ (r+(a+j+1)).gcd W = 1 := by
    obtain ⟨i,h,h'⟩ := hits ht le_rfl a ha
    let j := t i - t 0 - a - 1
    have he : t i - t 0 = a+j+1 := by dsimp [j]; omega
    exact ⟨i,j,List.mem_range.mpr (by omega),he,by rw [← he]; exact hw i⟩
  rcases cert r (List.mem_range.mpr hr) hz with ⟨a,ha,hb⟩ | ⟨hb,C,hC,hh⟩
  · obtain ⟨_,j,hj,_,hg⟩ := cross a ((List.mem_range.mp ha).trans_le hM)
    exact (hb j hj hg).elim
  refine ⟨le_antisymm ?_ hM,C,hC,?_⟩
  · by_contra! h
    obtain ⟨_,j,hj,_,hg⟩ := cross M h
    exact hb j hj hg
  · intro L hL
    rcases hh L hL with h | ⟨a,ha,ha'⟩
    · exact ⟨0,by simpa using h⟩
    obtain ⟨i,j,hj,he,hg⟩ := cross a ((List.mem_range.mp ha).trans_le hM)
    exact ⟨i,he.symm ▸ ha' j hj hg⟩

/-- The short clauses are sufficient as well as necessary. -/
lemma small {n M : ℕ} {Cs : List (List (List ℕ))}
    (lo : (∃ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M)) (hi : (∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → M ≤ (t (Fin.last m) - t 0) →
    (t (Fin.last m) - t 0) = M ∧ ∃ C ∈ Cs, ∀ L ∈ C, ∃ i, t i - t 0 ∈ L)) (cover : (∀ C ∈ Cs, [0] ∈ C ∧
      ∀ a ∈ List.range M, ∃ L ∈ C, ∀ x ∈ L, a < x ∧ x ≤ a+2*n)) :
    ((∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M) ∧ (∃ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M)) ∧
    ((∃ M : ℕ, (∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M) ∧
    (∀ B : ℕ, ∃ (p m : ℕ) (t : Fin (m+1) → ℕ),
      B < p ∧ t 0 = 0 ∧ (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M ∧
      ∀ q : ℕ, (q.Prime ∧ p ≤ q ∧ q ≤ p+M) ↔ ∃ i, q = p+t i)) ↔ (∀ B : ℕ, ∃ p > B, ∃ C ∈ Cs, ∀ L ∈ C, ∃ x ∈ L, Nat.Prime (p+x))) := by
  have hc : (∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M) := by
    intro m t ht
    by_cases h : M ≤ (t (Fin.last m) - t 0)
    · exact (hi m t ht h).1.le
    · omega
  refine ⟨⟨hc,lo⟩,?_,?_⟩
  · rintro ⟨D,hD,hout⟩ B
    obtain ⟨l,u,hu,he⟩ := lo
    have hle := hD l u hu
    obtain ⟨p,m,t,hp,h0,ht,hspan,hmem⟩ := hout B
    obtain ⟨_,C,hC,hits'⟩ := hi m t ht (by omega)
    refine ⟨p,hp,C,hC,?_⟩
    intro L hL
    obtain ⟨i,hi'⟩ := hits' L hL
    exact ⟨t i,by simpa [h0] using hi',((hmem _).mpr ⟨i,rfl⟩).1⟩
  · intro h
    refine ⟨M,hc,prime_test hc ?_⟩
    intro B
    obtain ⟨p,hp,C,hC,hp'⟩ := h B
    obtain ⟨hz,hw⟩ := cover C hC
    obtain ⟨x,hx,hpr⟩ := hp' [0] hz
    simp only [List.mem_singleton] at hx
    refine ⟨p,hp,by simpa [hx] using hpr,?_⟩
    intro a ha
    obtain ⟨L,hL,h⟩ := hw a (List.mem_range.mpr ha)
    obtain ⟨y,hy,hpy⟩ := hp' L hL
    exact ⟨y,(h y hy).1,(h y hy).2,hpy⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem classify1 :
    let n : ℕ := 1
    let M : ℕ := 2
    let Cs : List (List (List ℕ)) := [[
      [0],[2]]]
    ((∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M) ∧ (∃ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M)) ∧
    ((∃ M : ℕ, (∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M) ∧
    (∀ B : ℕ, ∃ (p m : ℕ) (t : Fin (m+1) → ℕ),
      B < p ∧ t 0 = 0 ∧ (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M ∧
      ∀ q : ℕ, (q.Prime ∧ p ≤ q ∧ q ≤ p+M) ↔ ∃ i, q = p+t i)) ↔ (∀ B : ℕ, ∃ p > B, ∃ C ∈ Cs, ∀ L ∈ C, ∃ x ∈ L, Nat.Prime (p+x))) := by
  dsimp only
  refine small (lower 1 2 [
      0,2] ?_) (upper 1 2 6 3 _ (by decide +kernel) ?_) ?_
  all_goals decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem classify2 :
    let n : ℕ := 2
    let M : ℕ := 16
    let Cs : List (List (List ℕ)) := [[
      [0],[4],[6],[10],[12],[16]]]
    ((∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M) ∧ (∃ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M)) ∧
    ((∃ M : ℕ, (∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M) ∧
    (∀ B : ℕ, ∃ (p m : ℕ) (t : Fin (m+1) → ℕ),
      B < p ∧ t 0 = 0 ∧ (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M ∧
      ∀ q : ℕ, (q.Prime ∧ p ≤ q ∧ q ≤ p+M) ↔ ∃ i, q = p+t i)) ↔ (∀ B : ℕ, ∃ p > B, ∃ C ∈ Cs, ∀ L ∈ C, ∃ x ∈ L, Nat.Prime (p+x))) := by
  dsimp only
  refine small (lower 2 16 [
      0,4,6,10,12,16] ?_) (upper 2 16 30 5 _ (by decide +kernel) ?_) ?_
  all_goals decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem classify3 :
    let n : ℕ := 3
    let M : ℕ := 78
    let Cs : List (List (List ℕ)) := [[
      [0],[2,6],[6,8],[12],[18],[20],[26],[30,32],[36],[42],[48],[50],
      [56],[62],[68],[72],[78]],
    [
      [0],[6],[10],[16],[22],[28],[30],[36],[42],[46,48],[52],[58],
      [60],[66],[70,72],[72,76],[78]]]
    ((∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M) ∧ (∃ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M)) ∧
    ((∃ M : ℕ, (∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M) ∧
    (∀ B : ℕ, ∃ (p m : ℕ) (t : Fin (m+1) → ℕ),
      B < p ∧ t 0 = 0 ∧ (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M ∧
      ∀ q : ℕ, (q.Prime ∧ p ≤ q ∧ q ≤ p+M) ↔ ∃ i, q = p+t i)) ↔ (∀ B : ℕ, ∃ p > B, ∃ C ∈ Cs, ∀ L ∈ C, ∃ x ∈ L, Nat.Prime (p+x))) := by
  dsimp only
  refine small (lower 3 78 [
      0,2,6,8,12,18,20,26,30,32,36,42,
      48,50,56,62,68,72,78] ?_) (upper 3 78 210 7 _ (by decide +kernel) ?_) ?_
  all_goals decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem classify4 :
    let n : ℕ := 4
    let M : ℕ := 188
    let Cs : List (List (List ℕ)) := [[
      [0],[6,8],[12],[18,20],[26],[30,32],[36],[42],[48,50],[56],[60,62],[68],
      [72],[78],[86],[90,92],[96,98],[102],[110],[116],[120],[126,128],[132],[138,140],
      [146],[152],[156,158],[162],[168,170],[176],[180,182],[188]]]
    ((∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M) ∧ (∃ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M)) ∧
    ((∃ M : ℕ, (∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M) ∧
    (∀ B : ℕ, ∃ (p m : ℕ) (t : Fin (m+1) → ℕ),
      B < p ∧ t 0 = 0 ∧ (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M ∧
      ∀ q : ℕ, (q.Prime ∧ p ≤ q ∧ q ≤ p+M) ↔ ∃ i, q = p+t i)) ↔ (∀ B : ℕ, ∃ p > B, ∃ C ∈ Cs, ∀ L ∈ C, ∃ x ∈ L, Nat.Prime (p+x))) := by
  dsimp only
  refine small (lower 4 188 [
      0,2,6,8,12,18,20,26,30,32,36,42,
      48,50,56,62,68,72,78,86,90,96,102,110,
      116,120,128,132,138,140,146,152,156,158,162,168,
      176,180,182,186,188] ?_) (upper 4 188 210 7 _ (by decide +kernel) ?_) ?_
  all_goals decide +kernel


/-- The two smallest positive caps require twins and prime sextuplets. -/
def H1 : Prop :=
  (let Cs : List (List (List ℕ)) := [[
      [0],[2]]]
   (∀ B : ℕ, ∃ p > B, ∃ C ∈ Cs, ∀ L ∈ C, ∃ x ∈ L, Nat.Prime (p+x))) ∧
  (let Cs : List (List (List ℕ)) := [[
      [0],[4],[6],[10],[12],[16]]]
   (∀ B : ℕ, ∃ p > B, ∃ C ∈ Cs, ∀ L ∈ C, ∃ x ∈ L, Nat.Prime (p+x)))

/-- At gap six there are two alternative systems of tests. In a given
system every singleton must be prime after translation, while a pair only
needs one prime. The same translation is used throughout the system. -/
def H2 : Prop :=
  (let Cs : List (List (List ℕ)) := [[
      [0],[2,6],[6,8],[12],[18],[20],[26],[30,32],[36],[42],[48],[50],
      [56],[62],[68],[72],[78]],
    [
      [0],[6],[10],[16],[22],[28],[30],[36],[42],[46,48],[52],[58],
      [60],[66],[70,72],[72,76],[78]]]
   (∀ B : ℕ, ∃ p > B, ∃ C ∈ Cs, ∀ L ∈ C, ∃ x ∈ L, Nat.Prime (p+x)))

/-- At gap eight a single system of singleton and pair tests suffices. -/
def H3 : Prop :=
  (let Cs : List (List (List ℕ)) := [[
      [0],[6,8],[12],[18,20],[26],[30,32],[36],[42],[48,50],[56],[60,62],[68],
      [72],[78],[86],[90,92],[96,98],[102],[110],[116],[120],[126,128],[132],[138,140],
      [146],[152],[156,158],[162],[168,170],[176],[180,182],[188]]]
   (∀ B : ℕ, ∃ p > B, ∃ C ∈ Cs, ∀ L ∈ C, ∃ x ∈ L, Nat.Prime (p+x)))

/-- For longer intervals and larger gaps, replace a finite test using
units modulo one primorial by a prime in each sliding window. No endpoint
condition or choice of an extremal tuple occurs in this implication. -/
def H4 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ M : ℕ, 188 < M →
    (∃ r : ℕ, r.gcd (primorial (M+2*n+1)) = 1 ∧
      ∀ a < M, ∃ x : ℕ, a < x ∧ x ≤ a+2*n ∧ (r+x).gcd (primorial (M+2*n+1)) = 1) → (∀ B : ℕ, ∃ p > B, Nat.Prime p ∧
    ∀ a < M, ∃ x : ℕ, a < x ∧ x ≤ a+2*n ∧ Nat.Prime (p+x))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a399292.main := by
  intro h1 h2 h3 h4 n
  change (∃ M : ℕ, (∀ (m : ℕ) (t : Fin (m+1) → ℕ), (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) → (t (Fin.last m) - t 0) ≤ M) ∧
    (∀ B : ℕ, ∃ (p m : ℕ) (t : Fin (m+1) → ℕ),
      B < p ∧ t 0 = 0 ∧ (StrictMono t ∧ (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
      ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r) ∧ (t (Fin.last m) - t 0) = M ∧
      ∀ q : ℕ, (q.Prime ∧ p ≤ q ∧ q ≤ p+M) ↔ ∃ i, q = p+t i))
  by_cases h : n ≤ 4
  · interval_cases n
    · apply (window_iff 0).mpr
      intro M hr B
      obtain ⟨r,_,hw⟩ := hr
      obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (B+1)
      refine ⟨p,by omega,hp',?_⟩
      intro a ha
      obtain ⟨x,hx,hx',_⟩ := hw a ha
      omega
    · exact classify1.2.mpr h1.1
    · exact classify2.2.mpr h1.2
    · exact classify3.2.mpr h2
    · exact classify4.2.mpr h3
  apply (window_iff n).mpr
  intro M hr
  by_cases hM : 188 < M
  · exact h4 n (by omega) M hM hr
  obtain ⟨D,hD,ho⟩ := classify4.2.mpr h3
  obtain ⟨m,t,ht,he⟩ := classify4.1.2
  have hb := hD m t ht
  have hm : M ≤ D := by omega
  intro B
  obtain ⟨p,hp,hpr,hw⟩ := hit_primes hm ho B
  refine ⟨p,hp,hpr,?_⟩
  intro a ha
  obtain ⟨x,hx,hu,hx'⟩ := hw a ha
  exact ⟨x,hx,by omega,hx'⟩

theorem exact_reduction :
    (type_of% @OMA.S_oeis_a399292.main) ↔ H1 ∧ H2 ∧ H3 ∧ H4 := by
  constructor
  · intro h
    refine ⟨⟨classify1.2.mp (h 1),classify2.2.mp (h 2)⟩,
      classify3.2.mp (h 3),classify4.2.mp (h 4),?_⟩
    intro n _ M _
    exact (window_iff n).mp (h n) M
  · exact fun ⟨a,b,c,d⟩ => main a b c d

end OMA.R_oeis_a399292_R2
