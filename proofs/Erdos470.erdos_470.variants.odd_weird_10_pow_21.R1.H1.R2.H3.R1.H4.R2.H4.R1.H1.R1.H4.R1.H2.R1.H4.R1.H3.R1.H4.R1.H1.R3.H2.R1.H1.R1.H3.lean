import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Adapted band/chain/extendChain/concludeTopGen/srchG framework for 3^2 * 5^a * 23^b * 31^c * 5 primes >= 43 (depth-14 R3.H2.R1.H1.R1.H3).
-- Uses start0={1,3,5,9,15,23,25}, L=23, K=25, B=160425, S=149079.
-- Missing E in [1,22] are {2,7,11,22}: E in {7,11} die by parity (min_n >= 1.69e25 > 10^21); E in {2,22} die via split srchG decide +kernel lemmas.

open Finset
private def wt (s : Finset ℕ) := ∑ x ∈ s, x
private def hits (s : Finset ℕ) (i : ℕ) := ∃ t ⊆ s, wt t = i
private def band (s : Finset ℕ) (a : ℕ) :=
  ∀ i, a ≤ i → i + a ≤ wt s → hits s i

private lemma add_hit {s : Finset ℕ} {d i : ℕ} (hd : d ∉ s) (h : hits s i) :
    hits (insert d s) (d+i) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨insert d t, insert_subset_insert d ht, sum_insert (fun h => hd (ht h))⟩

private lemma old_hit {s : Finset ℕ} {d i : ℕ} (h : hits s i) :
    hits (insert d s) i := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht.trans (subset_insert _ _), rfl⟩

private lemma add_band {s : Finset ℕ} {d a : ℕ} (hd : d ∉ s) (h : band s a)
    (hb : d + 2*a ≤ wt s + 1) : band (insert d s) a := by
  intro i hi hu
  rw [show wt (insert d s) = d + wt s from sum_insert hd] at hu
  by_cases lo : i+a ≤ wt s
  · exact old_hit (h _ hi lo)
  · rw [show i=d+(i-d) by omega]
    exact add_hit hd (h _ (by omega) (by omega))

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a*b) = sig a * sig b := h.sum_divisors_mul

private def testChain (B K L S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _,u,[] => decide (S ≤ u)
  | p,u,d::ds => decide (p < d ∧ d < B ∧ d ∣ B ∧ (d ≤ K ∨ d+2*L ≤ u)) &&
      testChain B K L S d (u+d) ds

private def testChainStep (B K L : ℕ) : ℕ → ℕ → List ℕ → Option (ℕ × ℕ)
  | p,u,[] => some (p, u)
  | p,u,d::ds => if decide (p < d ∧ d < B ∧ d ∣ B ∧ (d ≤ K ∨ d+2*L ≤ u))
      then testChainStep B K L d (u+d) ds
      else none

private lemma testChain_append {B K L S p u p' u' : ℕ} {xs ys : List ℕ}
    (hx : testChainStep B K L p u xs = some (p', u')) :
    testChain B K L S p u (xs ++ ys) = testChain B K L S p' u' ys := by
  induction xs generalizing p u with
  | nil =>
    simp only [testChainStep, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx; rfl
  | cons d ds ih =>
    simp only [testChainStep] at hx
    split_ifs at hx with h
    · simp only [List.cons_append, testChain, h, Bool.true_and]
      exact ih hx

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (mp : 0 < M) (init : K*v+2*L ≤ wt z)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds) : S*v ≤ wt z := by
  have vM : v ≤ M := Nat.le_of_dvd mp dvd
  suffices ∀ ds p u, testChain B K L S p u ds →
      ∀ t ⊆ z, wt t = u*v → (∀ a ∈ t, a ≤ p*v) → S*v ≤ wt z by
    exact this ds 0 0 cert ∅ (empty_subset _) (by simp [wt]) (by simp)
  intro xs
  induction xs with
  | nil =>
    intro p u h t sub e _
    have le : S ≤ u := by simpa [testChain] using h
    exact (Nat.mul_le_mul_right _ le).trans (e ▸ (show wt t ≤ wt z from sum_le_sum_of_subset sub))
  | cons d ds ih =>
    intro p u h t sub e small
    simp only [testChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lt,dB,div,grow⟩,rest⟩ := h
    have w : wt t ≤ wt z := sum_le_sum_of_subset sub
    have bound : d*v+2*L ≤ wt z := by
      rcases grow with a|a
      · have := Nat.mul_le_mul_right v a; omega
      · have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left (2*L) (show 1 ≤ v from pos)
        rw [mul_one] at a2
        omega
    have lt2 : d*v < B*M :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right dB pos) (Nat.mul_le_mul_left B vM)
    have mem := includeCoin _ (Nat.mul_dvd_mul div dvd) lt2 bound
    have no : d*v ∉ t := fun h => (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos)) (small _ h)
    refine ih _ _ rest (insert (d*v) t) (insert_subset mem sub) ?_ ?_
    · rw [show wt (insert (d*v) t) = d*v+wt t from sum_insert no,e,add_mul,add_comm]
    · intro a ha
      rcases mem_insert.mp ha with rfl | hh
      · exact le_rfl
      · exact (small _ hh).trans (Nat.mul_le_mul_right _ lt.le)

private def bounded (W v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ v → p ≤ W

private lemma bound_prod {W x y : ℕ} (hx : bounded W x) (hy : bounded W y) :
    bounded W (x*y) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (hx p hp) (hy p hp)

private lemma bound_pwr {W x : ℕ} (hx : x.Prime) (hl : x ≤ W) (e : ℕ) :
    bounded W (x^e) := by
  intro p hp hd
  rw [(Nat.prime_dvd_prime_iff_eq hp hx).mp (hp.dvd_of_dvd_pow hd)]
  exact hl

private lemma extendChain {B K L S M W : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
    (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp hp ?_ ds cert
    by_cases one : v = 1
    · simpa [one] using init
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u,rfl⟩ := dv
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega

private lemma sig_pow_succ {s : ℕ} (hs : s.Prime) (h : ℕ) :
    sig (s^(h+1)) = 1 + s * sig (s^h) := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hs, Nat.sum_divisors_prime_pow hs,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma sig_eq (n : ℕ) : sig n = ∑ i ∈ n.properDivisors, i + n := by
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]

private lemma sig_ge (B M : ℕ) (hM : 0 < M) (hB : 0 < B) : sig B * M ≤ sig (B*M) := by
  unfold sig
  rw [Finset.sum_mul]
  have inj : Set.InjOn (fun d => d*M) (B.divisors : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_right hM hxy
  rw [← Finset.sum_image (f := fun x => x) (g := fun d => d*M) (fun x hx y hy h => inj hx hy h)]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
  have := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul this.1 (dvd_refl M), by positivity⟩

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)

private lemma mem_pd {x n : ℕ} (hd : x ∣ n) (hlt : x < n) : x ∈ n.properDivisors :=
  Nat.mem_properDivisors.mpr ⟨hd, hlt⟩

private lemma concludeTopGen {B K L S M s h : ℕ}
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 55 ≤ s)
    (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 56*L ≤ 54*S)
    (big : (s+2)*L ≤ S*M)
    (getFull : ∀ z : Finset ℕ, K+2*L ≤ wt z →
      (∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z) → S*M ≤ wt z)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B ∧ d < B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*(B*M*s^h)+E = sig (B*M*s^h) →
      sig (B*M) < 2*(B*M) → hits b E)
    (hw : (B*M*s^h).Weird) (defi : ∀ d ∈ (B*M*s^h).properDivisors, d.Deficient) : False := by
  classical
  have np : 0 < B*M*s^h := hw.1.pos
  have spos : 0 < s := sP.pos
  have mpos : 0 < B*M := Nat.pos_of_mul_pos_right np
  have Bpos : 0 < B := Nat.pos_of_mul_pos_right mpos
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have mn : B*M < B*M*s^h := by
    have : B*M*1 < B*M*s^h := Nat.mul_lt_mul_of_pos_left (by omega) mpos
    simpa using this
  let m := B*M
  let family := m.properDivisors.powerset.filter (fun u => band u L)
  have bsub : b ⊆ m.properDivisors := by
    intro d hd
    obtain ⟨d1,d2⟩ := sb d hd
    refine Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left d1 M, ?_⟩
    exact lt_of_lt_of_le d2 (Nat.le_mul_of_pos_right B mp)
  have hmc : b ∈ family := mem_filter.mpr ⟨mem_powerset.mpr bsub,hb⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨b,hmc⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have closed (x) (hx : x ∣ B*M) (hxl : x < B*M) (bound : x + 2*L ≤ wt z) : x ∈ z := by
    by_contra hnz
    have hxi : x ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨hx,hxl⟩
    have hh := maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hxi hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos hx mpos
    rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
    omega
  have full := getFull z (wi.trans (maxz b hmc)) closed
  have allin : m.properDivisors ⊆ z := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    obtain ⟨k,hk⟩ := xd
    have k2 : 3 ≤ k := by
      have kpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0|h0
        · rw [h0] at hk; simp at hk; omega
        · exact h0
      have k1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; omega
      have kodd : Odd k := by
        have : Odd (x*k) := hk ▸ oddm
        exact (Nat.odd_mul.mp this).2
      rcases kodd with ⟨j,rfl⟩
      omega
    have x3 : 3*x ≤ B*M := by
      calc 3*x ≤ k*x := Nat.mul_le_mul_right x k2
        _ = B*M := by rw [mul_comm]; exact hk.symm
    have c1 := Nat.mul_le_mul_right M cap1
    have c2 := Nat.mul_le_mul_left (6*L) (show 1 ≤ M from mp)
    rw [mul_one] at c2
    apply closed x ⟨k,hk⟩ xl
    have : (B + 6*L)*M = B*M + 6*L*M := by ring
    have : 3*S*M = 3*(S*M) := by ring
    omega
  have zeq : z = m.properDivisors := Finset.Subset.antisymm hsub allin
  set P := ∑ i ∈ m.properDivisors, i with hPdef
  have wz : wt z = P := by rw [zeq]; rfl
  have bandP : band m.properDivisors L := zeq ▸ bz
  have wP : wt m.properDivisors = P := rfl
  have hsm : sig m = P + m := sig_eq m
  have PSM : S*M ≤ P := by
    have := sig_ge B M mp Bpos
    have h2 := Nat.mul_le_mul_right M hS
    rw [add_mul] at h2
    change sig (B*M) = P + B*M at hsm
    omega
  set n := B*M*s^h with hn
  set Q := ∑ i ∈ n.properDivisors, i with hQ
  have abund : n < Q := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_lt abund
  set E1 := E+1 with hE1
  have sign : sig n = 2*n + E1 := by rw [sig_eq]; omega
  have dm_def : sig (B*M) < 2*(B*M) := by
    have := defi (B*M) (mem_pd ⟨s^h, by rw [hn]⟩ mn)
    unfold Nat.Deficient at this
    have := sig_eq (B*M)
    omega
  obtain ⟨h',rfl⟩ : ∃ h', h = h'+1 := ⟨h-1, by omega⟩
  set n' := B*M*s^h' with hn'
  have nn : n = n'*s := by rw [hn, hn', pow_succ]; ring
  have n'lt : n' < n := by
    rw [nn]
    have : n'*1 < n'*s := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    simpa using this
  have n'mem : n' ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨s, nn⟩, n'lt⟩
  have dn' := defi n' n'mem
  unfold Nat.Deficient at dn'
  have sign' : sig n' + 1 ≤ 2*n' := by rw [sig_eq]; omega
  have copp : Nat.Coprime (B*M) (s^(h'+1)) := Nat.Coprime.pow_right _ cop
  have copp' : Nat.Coprime (B*M) (s^h') := Nat.Coprime.pow_right _ cop
  have sig_n : sig n = sig (B*M) + s * sig n' := by
    rw [hn, sig_mul copp, sig_pow_succ sP, hn', sig_mul copp']
    ring
  have Ebound : E1 + s ≤ sig (B*M) := by
    have t1 := Nat.mul_le_mul_left s sign'
    have t2 : s*(2*n') = 2*n := by rw [nn]; ring
    rw [mul_add, mul_one, t2] at t1
    omega
  change sig (B*M) = P + B*M at hsm
  have mdvd : B*M ∣ n := ⟨s^(h'+1), by rw [hn]⟩
  have pd_m_sub : m.properDivisors ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans xd mdvd, lt_trans xl mn⟩
  have rep : ∃ w ⊆ n.properDivisors, wt w = E1 := by
    by_cases c1 : E1 < L
    · obtain ⟨w,hw',e⟩ := small E1 (by omega) c1 sign.symm dm_def
      exact ⟨w, hw'.trans (bsub.trans pd_m_sub), e⟩
    by_cases c2 : E1 + L ≤ P
    · obtain ⟨w,hw',e⟩ := bandP E1 (by omega) (by rw [wP]; exact c2)
      exact ⟨w, hw'.trans pd_m_sub, e⟩
    push Not at c1 c2
    have Pbig : (s+2)*L ≤ P := big.trans PSM
    set T := E1 + L - P with hT
    set y0 := (T + s - 1)/s with hy0
    have dm := Nat.div_add_mod (T + s - 1) s
    have mlt := Nat.mod_lt (T + s - 1) spos
    have up0 : s*y0 ≤ T + s - 1 := by rw [hy0]; omega
    have lo0 : T ≤ s*y0 := by rw [hy0]; omega
    set y := max L y0 with hy
    have yL : L ≤ y := le_max_left _ _
    have y0y : y0 ≤ y := le_max_right _ _
    have sy_lo : T ≤ s*y := lo0.trans (Nat.mul_le_mul_left s y0y)
    have sL : s*L + L + L ≤ P := by
      have : (s+2)*L = s*L + L + L := by ring
      omega
    have sy_up : s*y + L ≤ E1 := by
      rcases le_total L y0 with h1|h1
      · rw [show y = y0 from max_eq_right h1]
        have : s ≤ s*L := Nat.le_mul_of_pos_right s (by omega)
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    have y_up : y + L ≤ P := by
      rcases le_total L y0 with h1|h1
      · rw [show y = y0 from max_eq_right h1]
        have m_le : B*M + 56*L ≤ 54*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (56*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 56*L)*M = B*M + 56*L*M := by ring
          have : 54*S*M = 54*(S*M) := by ring
          omega
        by_contra hc
        push Not at hc
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 55*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    set x := E1 - s*y with hx
    have xL : L ≤ x := by omega
    have xP : x + L ≤ P := by omega
    obtain ⟨w1,hw1,ew1⟩ := bandP x xL (by rw [wP]; exact xP)
    obtain ⟨w2,hw2,ew2⟩ := bandP y yL (by rw [wP]; exact y_up)
    have sub1 : w1 ⊆ n.properDivisors := hw1.trans pd_m_sub
    have sub2 : w2.image (·*s) ⊆ n.properDivisors := by
      intro a ha
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨d1,d2⟩ := Nat.mem_properDivisors.mp (hw2 hd)
      refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
      · rw [nn]
        have hd' : d ∣ n' := dvd_trans d1 ⟨s^h', by rw [hn']⟩
        exact Nat.mul_dvd_mul hd' (dvd_refl s)
      · have : d < n' := lt_of_lt_of_le d2 (Nat.le_mul_of_pos_right _ (by positivity))
        rw [nn]; exact Nat.mul_lt_mul_of_pos_right this spos
    have disj : Disjoint w1 (w2.image (·*s)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha2
      have hdm : d*s ∣ B*M := (Nat.mem_properDivisors.mp (hw1 ha1)).1
      have hsm : s ∣ B*M := dvd_trans (dvd_mul_left s d) hdm
      exact sP.not_dvd_one (cop.symm.dvd_of_dvd_mul_left (by simpa using hsm))
    have wt2 : wt (w2.image (·*s)) = s * wt w2 := by
      unfold wt
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right spos h),
        Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    refine ⟨w1 ∪ w2.image (·*s), Finset.union_subset sub1 sub2, ?_⟩
    rw [show wt (w1 ∪ w2.image (·*s)) = wt w1 + wt (w2.image (·*s)) from Finset.sum_union disj,
      wt2, ew1, ew2]
    omega
  obtain ⟨w,hw',ew⟩ := rep
  apply hw.2
  refine ⟨np, n.properDivisors \ w, sdiff_subset, ?_⟩
  have eq := sum_sdiff (f := fun i => i) hw'
  unfold wt at ew
  omega

private def geo (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geo q e * q + 1

private lemma geo_mul (q : ℕ) (hq : 1 ≤ q) : ∀ e, (q-1)*geo q e + 1 = q^(e+1)
  | 0 => by simp [geo]; omega
  | e+1 => by
    have ih := geo_mul q hq e
    have hq1 : q = (q-1) + 1 := by omega
    calc (q-1)*geo q (e+1) + 1 = (q-1)*(geo q e * q + 1) + 1 := rfl
      _ = q * ((q-1)*geo q e + 1) := by
          have : (q-1)*(geo q e * q + 1) + 1 = q * ((q-1)*geo q e) + q := by nlinarith
          linarith
      _ = q * q^(e+1) := by rw [ih]
      _ = q^(e+2) := by rw [← pow_succ']

private lemma pow_le_geo (q : ℕ) : ∀ e, q^e ≤ geo q e
  | 0 => by simp [geo]
  | e+1 => by
    simp only [geo, pow_succ]
    have := Nat.mul_le_mul_right q (pow_le_geo q e)
    omega

private lemma sig_pow_geo {s : ℕ} (hs : s.Prime) : ∀ e, sig (s^e) = geo s e
  | 0 => by simp [sig, geo]
  | e+1 => by
    rw [sig_pow_succ hs, sig_pow_geo hs e, geo]
    ring

private lemma nearPerfect {m s h : ℕ} (sP : s.Prime) (cop : Nat.Coprime m s)
    (ab : 2*(m*s^h) < sig (m*s^h)) : 2*m*(s-1) < s * sig m := by
  have s2 : 2 ≤ s := sP.two_le
  have copp : Nat.Coprime m (s^h) := Nat.Coprime.pow_right _ cop
  rw [sig_mul copp, sig_pow_geo sP] at ab
  have g := geo_mul s (by omega) h
  rw [pow_succ] at g
  set A := geo s h
  set T := s^h
  set sm := sig m
  have k1 : 2*(m*T)*(s-1) < sm*A*(s-1) := Nat.mul_lt_mul_of_pos_right ab (by omega)
  have k2 : sm*A*(s-1) ≤ sm*(s*T) := by
    have : A*(s-1) ≤ s*T := by nlinarith
    have := Nat.mul_le_mul_left sm this
    linarith
  have k3 : 2*(m*T)*(s-1) < sm*(s*T) := lt_of_lt_of_le k1 k2
  have hTpos : 0 < T := by rw [show T = s^h from rfl]; positivity
  have k4 : (2*m*(s-1))*T < (s*sm)*T := by linarith
  exact Nat.lt_of_mul_lt_mul_right k4

private def chkE (Bd m sm p E : ℕ) : Bool :=
  if 2*m ≤ sm then true
  else let D := 2*m - sm
    if 2*m ≤ p*D then true
    else
      (decide (sm ≤ E) || (sm - E) % D != 0 || decide ((sm - E)/D < p) || decide (Bd ≤ m * ((sm-E)/D))) &&
      let r := sm / D
      (decide (r + 1 < p) || decide (Bd ≤ m*(r+1)*(r+1)) || decide (sm ≤ E) || (sm - E) % (r+1) != 0 || decide ((((sm-E)/(r+1)) + E) % (r+1) != 0))

private lemma chkE_sound {Bd m sm p s h E : ℕ} (sP : s.Prime) (cop : Nat.Coprime m s) (hp : p ≤ s) (hh : 0 < h)
    (top : m * s^h < Bd) (eq : 2*(m*s^h) + E = sm * sig (s^h)) (hsc : sig m = sm)
    (hdef : sm < 2*m) (hdefn : sig (m*s^(h-1)) < 2*(m*s^(h-1))) (Epos : 0 < E)
    (chk : chkE Bd m sm p E = true) : False := by
  have ab : 2*(m*s^h) < sig (m*s^h) := by
    rw [sig_mul (Nat.Coprime.pow_right _ cop), hsc]; omega
  have np := nearPerfect sP cop ab
  rw [hsc] at np
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h-1, by omega⟩
  simp only [Nat.add_sub_cancel] at hdefn
  rw [sig_pow_succ sP] at eq
  rw [sig_mul (Nat.Coprime.pow_right _ cop), hsc] at hdefn
  set A := sig (s^h') with hA
  set T := s^h' with hT
  have hsT : s^(h'+1) = s*T := by rw [pow_succ, mul_comm]
  rw [hsT] at eq top
  obtain ⟨D, hD⟩ : ∃ D, 2*m = sm + D := ⟨2*m - sm, by omega⟩
  have Dpos : 0 < D := by omega
  obtain ⟨Dn, hDn⟩ : ∃ Dn, 2*(m*T) = sm*A + Dn := ⟨2*(m*T) - sm*A, by omega⟩
  have Dnpos : 0 < Dn := by omega
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s-1, by have := sP.one_lt; omega⟩
  simp only [Nat.add_sub_cancel] at np
  have key : sm = E + (r+1)*Dn := by
    have e1 : sm * (1 + (r+1)*A) = sm + (r+1)*(sm*A) := by ring
    have e2 : 2*(m*((r+1)*T)) = (r+1)*(2*(m*T)) := by ring
    have e3 : (r+1)*(2*(m*T)) = (r+1)*(sm*A) + (r+1)*Dn := by rw [hDn]; ring
    omega
  have e4 : 2*m*r = sm*r + D*r := by rw [hD]; ring
  have rD : D*r < sm := by
    have : sm*r + D*r < (r+1)*sm := by rw [← e4]; exact np
    have e5 : (r+1)*sm = sm*r + sm := by ring
    omega
  unfold chkE at chk
  rw [if_neg (by omega)] at chk
  have hD' : 2*m - sm = D := by omega
  rw [hD'] at chk
  have pD : p*D < 2*m := by
    have : p*D ≤ (r+1)*D := Nat.mul_le_mul_right D (by omega)
    have e6 : (r+1)*D = D*r + D := by ring
    omega
  rw [if_neg (by omega)] at chk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at chk
  obtain ⟨c1, c2⟩ := chk
  have s30 : sm - E = (r+1)*Dn := by omega
  have rDn : 0 < (r+1)*Dn := Nat.mul_pos (by omega) Dnpos
  rcases Nat.eq_zero_or_pos h' with h0 | hpos
  · subst h0
    have T1 : T = 1 := by rw [hT]; simp
    have A1 : A = 1 := by rw [hA, T1]; simp [sig]
    rw [T1, A1] at hDn
    have DnD : Dn = D := by omega
    rw [DnD] at s30
    rcases c1 with ((c | c) | c) | c
    · have : sm = E + (r+1)*D := by rw [← DnD]; exact key
      have : 0 < (r+1)*D := Nat.mul_pos (by omega) Dpos
      omega
    · apply c; rw [s30]; simp
    · rw [s30, Nat.mul_div_cancel _ Dpos] at c; omega
    · rw [s30, Nat.mul_div_cancel _ Dpos] at c
      have htop' : m * (r + 1) < Bd := by simpa [T1] using top
      exact absurd (lt_of_lt_of_le htop' c) (lt_irrefl _)
  · obtain ⟨h'', rfl⟩ : ∃ h'', h' = h'' + 1 := ⟨h'-1, by omega⟩
    have hA2 : A = 1 + (r+1) * sig ((r+1)^h'') := by rw [hA, sig_pow_succ sP]
    set A' := sig ((r+1)^h'') with hA'def
    set T' := (r+1)^h'' with hT'
    have hTT : T = (r+1)*T' := by rw [hT, hT', pow_succ]; ring
    have gm := geo_mul (r+1) (by omega) h''
    rw [← sig_pow_geo sP, ← hA'def, pow_succ] at gm
    simp only [Nat.add_sub_cancel] at gm
    rw [← hT'] at gm
    have A'ge : T' ≤ A' := by rw [hA'def, hT', sig_pow_geo sP]; exact pow_le_geo _ _
    have T'pos : 0 < T' := by rw [hT']; positivity
    have hA3 : A = A' + (r+1)*T' := by
      rw [hA2]
      have : (r+1)*A' = r*A' + A' := by ring
      have : T'*(r+1) = (r+1)*T' := by ring
      omega
    have lower : sm < (r+1)*D := by
      have e7 : 2*(m*T) = (sm + D)*((r+1)*T') := by rw [hTT, ← hD]; ring
      have e8 : (sm + D)*((r+1)*T') = sm*((r+1)*T') + D*(r+1)*T' := by ring
      have e9 : sm*A = sm*A' + sm*((r+1)*T') := by rw [hA3]; ring
      have e10 : sm*T' ≤ sm*A' := Nat.mul_le_mul_left _ A'ge
      have e11 : sm*T' < ((r+1)*D)*T' := by
        have : D*(r+1)*T' = ((r+1)*D)*T' := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right e11
    have sdiv : sm / D = r := by
      apply Nat.div_eq_of_lt_le
      · have : r*D = D*r := by ring
        omega
      · omega
    rw [sdiv] at c2
    have s30' : (sm - E) / (r+1) = Dn := by rw [s30, Nat.mul_div_cancel_left _ (by omega)]
    rcases c2 with ((((c | c) | c) | c) | c)
    · have := c; omega
    · have : m*(r+1)*(r+1) ≤ m*((r+1)*T) := by
        rw [hTT]
        have : (r+1) ≤ (r+1)*T' := Nat.le_mul_of_pos_right _ T'pos
        calc m*(r+1)*(r+1) = m*(r+1)*(r+1) := rfl
          _ ≤ m*(r+1)*((r+1)*T') := Nat.mul_le_mul_left _ this
          _ = m*((r+1)*((r+1)*T')) := by ring
      exact absurd (lt_of_le_of_lt this top) (Nat.not_lt_of_le c)
    · have : sm = E + (r+1)*Dn := key; omega
    · apply c; rw [s30]; simp
    · apply c
      rw [s30']
      have e12 : 2*(m*T) = sm*A + Dn := hDn
      rw [hTT, hA2, key] at e12
      have e13 : Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A') = (r+1)*(2*m*T') := by
        rw [show Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A') = (E + (r+1)*Dn)*(1 + (r+1)*A') + Dn by ring,
          ← e12]
        ring
      have e14 : (Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A')) % (r+1) = 0 := by
        rw [e13]; simp
      rwa [Nat.add_mul_mod_self_left] at e14

private def eLoop (T W q F S : ℕ) (k : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, qk, sq => if W*qk < T then k (F*qk) (S*sq) && eLoop T W q F S k f (qk*q) (sq*q+1) else true

private lemma eLoop_sound {T W q F S : ℕ} {k : ℕ → ℕ → Bool} (hq : 1 ≤ q) :
    ∀ f e, eLoop T W q F S k f (q^e) (geo q e) = true →
      ∀ j, W*q^(e+j) < T → k (F*q^(e+j)) (S*geo q (e+j)) = true := by
  intro f
  induction f with
  | zero => intro e h; simp [eLoop] at h
  | succ f ih =>
    intro e h j hj
    simp only [eLoop] at h
    by_cases hb : W*q^e < T
    · rw [if_pos hb] at h
      simp only [Bool.and_eq_true] at h
      rcases j with _ | j
      · simpa using h.1
      · have h2 : eLoop T W q F S k f (q^(e+1)) (geo q (e+1)) = true := by
          rw [pow_succ]; exact h.2
        have := ih (e+1) h2 j (by rw [show e+1+j = e+(j+1) by omega]; exact hj)
        rwa [show e+1+j = e+(j+1) by omega] at this
    · exfalso; apply hb
      have : q^e ≤ q^(e+j) := Nat.pow_le_pow_right hq (by omega)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left W this) hj

private def start0 : Finset ℕ := {25,23,15,9,5,3,1}
private lemma init0 : band start0 23 := by
  intro i lo hi
  change i+23 ≤ 81 at hi
  have u : i ≤ 58 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{3,5,23},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{3,9,23},by decide,by decide⟩
  · exact ⟨{1,3,9,23},by decide,by decide⟩
  · exact ⟨{5,9,23},by decide,by decide⟩
  · exact ⟨{1,5,9,23},by decide,by decide⟩
  · exact ⟨{1,15,23},by decide,by decide⟩
  · exact ⟨{3,5,9,23},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23},by decide,by decide⟩
  · exact ⟨{1,3,15,23},by decide,by decide⟩
  · exact ⟨{5,15,23},by decide,by decide⟩
  · exact ⟨{1,5,15,23},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{3,5,15,23},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23},by decide,by decide⟩
  · exact ⟨{1,9,15,23},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{3,9,15,23},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23},by decide,by decide⟩
  · exact ⟨{5,9,15,23},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩

private lemma small_hits0 (E : ℕ) (h0 : 0 < E) (h1 : E < 23)
    (hE : ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)) : hits start0 E := by
  interval_cases E
  · exact ⟨{1},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3},by decide,by decide⟩
  · exact ⟨{1,3},by decide,by decide⟩
  · exact ⟨{5},by decide,by decide⟩
  · exact ⟨{1,5},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3,5},by decide,by decide⟩
  · exact ⟨{1,3,5},by decide,by decide⟩
  · exact ⟨{1,9},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3,9},by decide,by decide⟩
  · exact ⟨{1,3,9},by decide,by decide⟩
  · exact ⟨{5,9},by decide,by decide⟩
  · exact ⟨{1,5,9},by decide,by decide⟩
  · exact ⟨{1,15},by decide,by decide⟩
  · exact ⟨{3,5,9},by decide,by decide⟩
  · exact ⟨{1,3,5,9},by decide,by decide⟩
  · exact ⟨{1,3,15},by decide,by decide⟩
  · exact ⟨{5,15},by decide,by decide⟩
  · exact ⟨{1,5,15},by decide,by decide⟩
  · exfalso; exact hE (by simp)


private def okm (x : ℕ) : Bool :=
  x % 3 != 0 && x % 5 != 0 && x % 23 != 0 && x % 31 != 0

private lemma okm_true {x N E sR : ℕ}
    (d3 : 3 ∣ N) (d5 : 5 ∣ N) (d23 : 23 ∣ N) (d31 : 31 ∣ N)
    (eq : x * sR = 2*N + E) (hE : E = 2 ∨ E = 22) : okm x = true := by
  have nd_of : ∀ {q : ℕ}, q ∣ N → ¬ q ∣ E → x % q ≠ 0 := fun hd hnd h =>
    hnd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hd 2)).mp (eq ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) sR))
  have nd3 : x % 3 ≠ 0 := nd_of d3 (by rcases hE with rfl | rfl <;> decide)
  have nd5 : x % 5 ≠ 0 := nd_of d5 (by rcases hE with rfl | rfl <;> decide)
  have nd23 : x % 23 ≠ 0 := nd_of d23 (by rcases hE with rfl | rfl <;> decide)
  have nd31 : x % 31 ≠ 0 := nd_of d31 (by rcases hE with rfl | rfl <;> decide)
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨nd3, nd5⟩, nd23⟩, nd31⟩

private def PL : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
private lemma cop_PRM {p : ℕ} (hp : p.Prime) (h : 43 ≤ p) :
    Nat.gcd p 50708377254535 = 1 := by
  have hd : PL.prod = 50708377254535 := by decide
  rw [← hd]
  have h1 : ∀ q ∈ PL, q.Prime := by decide
  have h2 : ∀ q ∈ PL, q < p := fun q hq => lt_of_le_of_lt (by
    have : ∀ x ∈ PL, x ≤ 41 := by decide
    exact this q hq) (by omega)
  suffices ∀ (L : List ℕ), (∀ q ∈ L, q.Prime ∧ q < p) → Nat.gcd p L.prod = 1 from
    this PL (fun q hq => ⟨h1 q hq, h2 q hq⟩)
  intro L
  induction L with
  | nil => intro _; simp
  | cons q qs ih =>
    intro hq
    simp only [List.prod_cons]
    have c1 : Nat.Coprime p q := (Nat.coprime_primes hp (hq q (by simp)).1).mpr (by have := (hq q (by simp)).2; omega)
    have c2 : Nat.Coprime p qs.prod := ih (fun x hx => hq x (by simp [hx]))
    exact c1.mul_right c2

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h; have := sig_eq d; omega

private lemma dvd_sig_of_odd_exp {p e : ℕ} (hp : p.Prime) (hodd_p : Odd p) (hodd_e : Odd e) :
    2 ∣ sig (p^e) := by
  rw [sig_pow_geo hp]
  have hmod : ∀ k, geo p k % 2 = (k + 1) % 2 := by
    intro k
    induction k with
    | zero => simp [geo]
    | succ k ih =>
      simp only [geo]
      rcases hodd_p with ⟨m, rfl⟩
      have h1 : (geo (2*m+1) k * (2*m+1) + 1) % 2 = ((geo (2*m+1) k % 2) * ((2*m+1) % 2) + 1) % 2 := by
        rw [Nat.add_mod, Nat.mul_mod]; simp
      rw [h1, ih]
      have : (2*m+1) % 2 = 1 := by omega
      rw [this, mul_one]
      omega
  rcases hodd_e with ⟨k, rfl⟩
  exact Nat.dvd_of_mod_eq_zero (by rw [hmod]; omega)

private def Rest : ℕ → ℕ → ℕ → Prop
  | 0, p0, R => ∃ s h, s.Prime ∧ p0 ≤ s ∧ 0 < h ∧ R = s^h
  | j+1, p0, R => ∃ p e R', p.Prime ∧ p0 ≤ p ∧ 0 < e ∧ Rest j (p+2) R' ∧ R = p^e * R'

private lemma rest_zero {s h p0 : ℕ} (sP : s.Prime) (hs : p0 ≤ s) (hh : 0 < h) :
    Rest 0 p0 (s^h) := by
  simp only [Rest]; exact ⟨s, h, sP, hs, hh, rfl⟩

private lemma rest_succ {j p0 p e R' : ℕ} (pP : p.Prime) (hp : p0 ≤ p) (he : 0 < e)
    (hR : Rest j (p+2) R') : Rest (j+1) p0 (p^e*R') := by
  simp only [Rest]; exact ⟨p, e, R', pP, hp, he, hR, rfl⟩

private lemma rest_ndvd : ∀ j p0 R, Rest j p0 R → ∀ q, q.Prime → q < p0 → ¬ q ∣ R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h q qP hq hd
    simp only [Rest] at h
    obtain ⟨s, h, sP, hs, _, rfl⟩ := h
    have := (Nat.prime_dvd_prime_iff_eq qP sP).mp (qP.dvd_of_dvd_pow hd)
    omega
  | succ j ih =>
    intro p0 R h q qP hq hd
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, _, hR', rfl⟩ := h
    rcases (Nat.Prime.dvd_mul qP).mp hd with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq qP pP).mp (qP.dvd_of_dvd_pow h1); omega
    · exact ih (p+2) R' hR' q qP (by omega) h1

private lemma rest_ge : ∀ j p0 R, Rest j p0 R → p0^(j+1) ≤ R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h
    simp only [Rest] at h
    obtain ⟨s, h, sP, hs, hh, rfl⟩ := h
    have : s ≤ s^h := Nat.le_self_pow (by omega) s
    simpa using hs.trans this
  | succ j ih =>
    intro p0 R h
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := h
    have a1 := ih (p+2) R' hR'
    have a2 : p0^(j+1) ≤ (p+2)^(j+1) := Nat.pow_le_pow_left (by omega) _
    have a3 : p ≤ p^e := Nat.le_self_pow (by omega) p
    rw [pow_succ']
    exact Nat.mul_le_mul (hp.trans a3) (a2.trans a1)

private lemma pp_bound {p x : ℕ} (pP : p.Prime) (hx : 2 ≤ x) (hxp : x ≤ p) (e : ℕ) :
    sig (p^e) * (x-1) ≤ x * p^e := by
  rw [sig_pow_geo pP]
  have gm := geo_mul p (by omega) e
  rw [pow_succ] at gm
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x-1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p-1, by have := pP.two_le; omega⟩
  simp only [Nat.add_sub_cancel] at gm ⊢
  set G := geo (r+1) e
  set u := (r+1)^e
  have hyr : y ≤ r := by omega
  have h1 : G*y*(r+1) ≤ (G*r)*(y+1) := by
    have := Nat.mul_le_mul_left G hyr
    nlinarith
  have e1 : (G*r)*(y+1) + (y+1) = ((y+1)*u)*(r+1) := by
    calc (G*r)*(y+1) + (y+1) = (r*G+1)*(y+1) := by ring
      _ = (u*(r+1))*(y+1) := by rw [gm]
      _ = ((y+1)*u)*(r+1) := by ring
  have h3 : G*y*(r+1) < ((y+1)*u)*(r+1) := by omega
  exact le_of_lt (Nat.lt_of_mul_lt_mul_right h3)

private lemma rest_sig : ∀ j p0 R, Rest j p0 R → ∀ x, 2 ≤ x → x ≤ p0 →
    sig R * (x-1)^(j+1) ≤ x^(j+1) * R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h x hx hxp
    simp only [Rest] at h
    obtain ⟨s, k, sP, hs, _, rfl⟩ := h
    simpa using pp_bound sP hx (by omega) k
  | succ j ih =>
    intro p0 R h x hx hxp
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, _, hR', rfl⟩ := h
    have cop : Nat.Coprime (p^e) R' := Nat.Coprime.pow_left e
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
    rw [sig_mul cop]
    have a1 := pp_bound pP hx (by omega) e
    have a2 := ih (p+2) R' hR' x hx (by omega)
    calc sig (p^e) * sig R' * (x-1)^(j+1+1)
        = (sig (p^e) * (x-1)) * (sig R' * (x-1)^(j+1)) := by ring
      _ ≤ (x * p^e) * (x^(j+1) * R') := Nat.mul_le_mul a1 a2
      _ = x^(j+1+1) * (p^e * R') := by ring


private def pL (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => if decide (cap ≤ p) || decide (sc*p^(j+2) ≤ 2*c*(p-1)^(j+2)) || decide (Bd ≤ c*p^(j+2))
      then true
      else (Nat.gcd p 50708377254535 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !okm sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL Bd c sc j k cap f (p+6)

private def Concl (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 43 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 50708377254535 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!okm (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl Bd c sc j k p

private lemma pL_sound {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL Bd c sc j k cap f y = true → 43 ≤ y → Cover Bd c sc j k cap y := by
  intro f
  induction f with
  | zero => intro y h; simp [pL] at h
  | succ f ih =>
    intro y h hy p hp hpc hmod
    unfold Concl
    simp only [pL] at h
    split_ifs at h with hs
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
      rcases hs with (h1 | h1) | h1
      · omega
      · left; exact ⟨y, hy, hp, Or.inl h1⟩
      · left; exact ⟨y, hy, hp, Or.inr h1⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨hc, hr⟩ := h
      by_cases hpy : p = y
      · subst hpy
        rcases hc with h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (eLoop_sound (by omega : 1 ≤ p) 80 1 h1))
      · have hres := ih (y+6) hr (by omega) p (by omega) hpc (by omega)
        unfold Concl at hres
        rcases hres with ⟨x, hx1, hx2, hx3⟩ | hres
        · exact Or.inl ⟨x, hx1, hx2, hx3⟩
        · exact Or.inr hres

private lemma use_concl {Bd c sc j p e R' E : ℕ} {k : ℕ → ℕ → ℕ → Bool}
    (pP : p.Prime) (hp43 : 43 ≤ p) (he : 0 < e) (hR' : Rest j (p+2) R')
    (d3 : 3 ∣ c) (d5 : 5 ∣ c) (d23 : 23 ∣ c) (d31 : 31 ∣ c)
    (top : c * (p^e * R') < Bd)
    (eq : sc * sig (p^e * R') = 2*(c * (p^e * R')) + E)
    (hE : E = 2 ∨ E = 22)
    (hconcl : Concl Bd c sc j k p)
    (hR_sig : ∀ x, 2 ≤ x → x ≤ p → sig (p^e * R') * (x-1)^(j+2) ≤ x^(j+2) * (p^e * R'))
    (hk : ∀ c' sc', c' = c * p^e → sc' = sc * geo p e → k c' sc' (p+2) = true →
      c' * R' < Bd → sc' * sig R' = 2*(c' * R') + E → False) : False := by
  unfold Concl at hconcl
  rcases hconcl with ⟨x, hx1, hx2, hx3⟩ | hg | heL
  · rcases hx3 with hab | hbd
    · have hrs := hR_sig x (by omega) hx2
      have h1 : sc * sig (p^e * R') * (x-1)^(j+2) ≤ sc * x^(j+2) * (p^e * R') := by
        calc sc * sig (p^e * R') * (x-1)^(j+2)
            = sc * (sig (p^e * R') * (x-1)^(j+2)) := by ring
          _ ≤ sc * (x^(j+2) * (p^e * R')) := Nat.mul_le_mul_left sc hrs
          _ = sc * x^(j+2) * (p^e * R') := by ring
      have h2 : sc * x^(j+2) * (p^e * R') ≤ 2*c * (x-1)^(j+2) * (p^e * R') :=
        Nat.mul_le_mul_right _ hab
      have h3 : (2*(c * (p^e * R')) + E) * (x-1)^(j+2) ≤ 2*(c * (p^e * R')) * (x-1)^(j+2) := by
        rw [← eq]; linarith
      have h4 : 0 < (x-1)^(j+2) := pow_pos (by omega) _
      have : E * (x-1)^(j+2) = 0 := by nlinarith
      have hEpos : 0 < E := by rcases hE with rfl | rfl <;> omega
      exact absurd this (Nat.ne_of_gt (Nat.mul_pos hEpos h4))
    · have hge := rest_ge j (p+2) R' hR'
      have hx_le : x^(j+2) ≤ p^e * R' := by
        rw [pow_succ']
        have a1 : x ≤ p^e := le_trans hx2 (Nat.le_self_pow (by omega) p)
        have a2 : x^(j+1) ≤ (p+2)^(j+1) := Nat.pow_le_pow_left (by omega) _
        exact Nat.mul_le_mul a1 (a2.trans hge)
      have : c * x^(j+2) ≤ c * (p^e * R') := Nat.mul_le_mul_left c hx_le
      omega
  · exact hg (cop_PRM pP hp43)
  · obtain ⟨i, hi⟩ : ∃ i, e = 1 + i := ⟨e - 1, by omega⟩
    subst hi
    have hRge : (p+2)^(j+1) ≤ R' := rest_ge j (p+2) R' hR'
    have hlt : c * (p+2)^(j+1) * p^(1+i) < Bd := by
      have : c * (p+2)^(j+1) * p^(1+i) ≤ c * (p^(1+i) * R') := by
        calc c * (p+2)^(j+1) * p^(1+i) = c * (p^(1+i) * (p+2)^(j+1)) := by ring
          _ ≤ c * (p^(1+i) * R') := Nat.mul_le_mul_left c (Nat.mul_le_mul_left _ hRge)
      omega
    have hh := heL i hlt
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hh
    have hcop_pe : Nat.Coprime (p^(1+i)) R' := Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
    have hsig_split : sc * sig (p^(1+i) * R') = (sc * geo p (1+i)) * sig R' := by
      rw [sig_mul hcop_pe, sig_pow_geo pP]; ring
    have heq' : (sc * geo p (1+i)) * sig R' = 2*(c * (p^(1+i) * R')) + E := by
      rw [← hsig_split]; exact eq
    have hokm : okm (sc * geo p (1+i)) = true :=
      okm_true (dvd_mul_right _ _ |> dvd_trans d3)
        (dvd_mul_right _ _ |> dvd_trans d5)
        (dvd_mul_right _ _ |> dvd_trans d23)
        (dvd_mul_right _ _ |> dvd_trans d31)
        heq' hE
    rcases hh with hbad | hgood
    · rw [hokm] at hbad; cases hbad
    · exact hk (c * p^(1+i)) (sc * geo p (1+i)) rfl rfl hgood
        (by rw [mul_assoc]; exact top)
        (by calc sc * geo p (1+i) * sig R' = 2 * (c * (p^(1+i) * R')) + E := heq'
              _ = 2 * (c * p^(1+i) * R') + E := by ring)

private def st (r p0 c sc : ℕ) : ℕ :=
  let m := max p0 (sc / (2*c - sc) + 1)
  m + (r + 6 - m % 6) % 6

private def srchG (Bd E : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, c, sc, p0 => decide (2*c ≤ sc) || chkE Bd c sc p0 E
  | j+1, c, sc, p0 => decide (2*c ≤ sc) ||
      (pL Bd c sc j (srchG Bd E j) Bd 5000 (st 1 p0 c sc) &&
       pL Bd c sc j (srchG Bd E j) Bd 5000 (st 5 p0 c sc))

private lemma mod6_of_prime {p : ℕ} (pP : p.Prime) (hp : 43 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) pP).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3 : p % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pP).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  omega

private lemma st_ge (r p0 c sc : ℕ) (h1 : 43 ≤ p0) : 43 ≤ st r p0 c sc ∧ p0 ≤ st r p0 c sc := by
  unfold st; dsimp only; omega

private lemma st_mod (r p0 c sc : ℕ) (hr : r = 1 ∨ r = 5) : st r p0 c sc % 6 = r := by
  unfold st; dsimp only; rcases hr with rfl | rfl <;> omega

private lemma geo_ge_succ (p : ℕ) : ∀ e, 0 < e → p^e + p^(e-1) ≤ geo p e
  | 0, h => by omega
  | 1, _ => by simp [geo]
  | e+2, _ => by
    have ih := geo_ge_succ p (e+1) (by omega)
    rw [show e + 1 - 1 = e by omega] at ih
    rw [show e + 2 - 1 = e + 1 by omega, geo, pow_succ p (e+1)]
    have hm : (p^(e+1) + p^e) * p ≤ geo p (e+1) * p := Nat.mul_le_mul_right p ih
    have hexp : (p^(e+1) + p^e) * p = p^(e+1) * p + p^(e+1) := by rw [add_mul, ← pow_succ p e]
    omega

private lemma st_le_of_def {r p0 c sc p e : ℕ} (hr : r = 1 ∨ r = 5) (hp : p0 ≤ p)
    (hmod : p % 6 = r) (he : 0 < e) (hdef : sc < 2*c)
    (hdef_pe : sc * geo p e < 2*c * p^e) : st r p0 c sc ≤ p := by
  unfold st; dsimp only
  have hge : p^e + p^(e-1) ≤ geo p e := geo_ge_succ p e he
  have hD : 0 < 2*c - sc := by omega
  have h1 : sc * (p^e + p^(e-1)) < 2*c * p^e :=
    lt_of_le_of_lt (Nat.mul_le_mul_left sc hge) hdef_pe
  have hp_eq : p^e = p * p^(e-1) := by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    simp [pow_succ, mul_comm]
  have hp_pos : 0 < p^(e-1) := pow_pos (by omega) _
  have h1' : (sc * (p + 1)) * p^(e-1) < (2*c * p) * p^(e-1) := by
    calc (sc * (p + 1)) * p^(e-1) = sc * (p * p^(e-1) + p^(e-1)) := by ring
      _ = sc * (p^e + p^(e-1)) := by rw [← hp_eq]
      _ < 2*c * p^e := h1
      _ = (2*c * p) * p^(e-1) := by rw [hp_eq]; ring
  have h1'' : sc * (p + 1) < 2*c * p := Nat.lt_of_mul_lt_mul_right h1'
  have h1''' : sc * p + sc < 2*c * p := by linarith
  have h2 : sc < p * (2*c - sc) := by
    have : p * (2*c - sc) = 2*c*p - sc*p := by rw [Nat.mul_sub_left_distrib]; ring
    rw [this]; omega
  have h3 : sc / (2*c - sc) < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have h4 : max p0 (sc / (2*c - sc) + 1) ≤ p := max_le hp (by omega)
  rcases hr with rfl | rfl <;> omega

private lemma srchG_sound {Bd E : ℕ} (hE : E = 2 ∨ E = 22) :
    ∀ j c sc p0 R, 43 ≤ p0 → E < sc → Rest j p0 R →
      3 ∣ c → 5 ∣ c → 23 ∣ c → 31 ∣ c →
      Nat.Coprime c R → sig c = sc → c * R < Bd →
      2*(c * R) + E = sc * sig R →
      (∀ d ∈ (c * R).properDivisors, sig d < 2*d) →
      srchG Bd E j c sc p0 = true → False := by
  intro j
  induction j with
  | zero =>
    intro c sc p0 R hp0 hElt hR _ _ _ _ hcop hsc top eq hdef hsr
    dsimp only [Rest] at hR
    obtain ⟨s, h, sP, hs, hh, rfl⟩ := hR
    have hc_pos : 0 < c := by
      rcases eq_or_ne c 0 with rfl | hne
      · simp [sig] at hsc; omega
      · exact Nat.pos_of_ne_zero hne
    have hRge_pos : 0 < c * s^h := Nat.mul_pos hc_pos (pow_pos sP.pos h)
    have hc_def : sc < 2*c := by
      have hm_lt : c < c * s^h := by
        have : 1 < s^h := lt_of_lt_of_le sP.one_lt (Nat.le_self_pow (by omega) s)
        simpa using Nat.mul_lt_mul_of_pos_left this (Nat.pos_of_mul_pos_right hRge_pos)
      rw [← hsc]; exact hdef c (mem_pd ⟨s^h, rfl⟩ hm_lt)
    simp only [srchG, Bool.or_eq_true, decide_eq_true_eq] at hsr
    rcases hsr with hab | hchk
    · omega
    · have hcop_s : Nat.Coprime c s := by
        rw [show s^h = s * s^(h-1) by rw [← pow_succ']; congr 1; omega] at hcop
        exact hcop.coprime_mul_right_right
      have hdefn : sig (c * s^(h-1)) < 2 * (c * s^(h-1)) := by
        have hm_lt : c * s^(h-1) < c * s^h := by
          have : s^(h-1) < s^h := Nat.pow_lt_pow_right sP.one_lt (by omega : h - 1 < h)
          exact Nat.mul_lt_mul_of_pos_left this (Nat.pos_of_mul_pos_right hRge_pos)
        exact hdef (c * s^(h-1)) (mem_pd ⟨s, by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hh]⟩ hm_lt)
      exact chkE_sound sP hcop_s hs hh top eq hsc hc_def hdefn (by rcases hE with rfl | rfl <;> omega) hchk
  | succ j ih =>
    intro c sc p0 R hp0 hElt hR d3 d5 d23 d31 hcop hsc top eq hdef hsr
    rw [Rest] at hR
    obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := hR
    have hc_pos : 0 < c := by
      rcases eq_or_ne c 0 with rfl | hne
      · simp [sig] at hsc; omega
      · exact Nat.pos_of_ne_zero hne
    have hc_def : sc < 2*c := by
      have hge := rest_ge j (p+2) R' hR'
      have h1 : 1 < p^e * R' := by
        have a1 : 2 ≤ p^e := le_trans pP.two_le (Nat.le_self_pow (by omega) p)
        have a2 : 1 ≤ R' := le_trans (Nat.one_le_pow _ _ (by omega)) hge
        exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul a1 a2)
      have hm_lt : c < c * (p^e * R') := by simpa using Nat.mul_lt_mul_of_pos_left h1 hc_pos
      rw [← hsc]; exact hdef c (mem_pd ⟨p^e * R', rfl⟩ hm_lt)
    simp only [srchG, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsr
    rcases hsr with hab | ⟨h1, h5⟩
    · exact absurd hab (Nat.not_le_of_gt hc_def)
    · have hmod := mod6_of_prime pP (by omega)
      have hcop_split := Nat.coprime_mul_iff_right.mp hcop
      have hcop_pe : Nat.Coprime c (p^e) := hcop_split.1
      have hcop_R' : Nat.Coprime (c * p^e) R' :=
        Nat.Coprime.mul_left hcop_split.2
          (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega))))
      have hdef_pe : sc * geo p e < 2 * (c * p^e) := by
        have hRge : 1 < R' := by
          have := rest_ge j (p+2) R' hR'
          exact lt_of_lt_of_le (by omega) (le_trans (Nat.le_self_pow (by omega) (p+2)) this)
        have hlt : c * p^e < c * (p^e * R') := by
          rw [← mul_assoc]; simpa using Nat.mul_lt_mul_of_pos_left hRge (Nat.mul_pos hc_pos (pow_pos pP.pos e))
        have := hdef (c * p^e) (mem_pd ⟨R', by ring⟩ hlt)
        rwa [sig_mul hcop_pe, hsc, sig_pow_geo pP] at this
      have hR_sig : ∀ x, 2 ≤ x → x ≤ p → sig (p^e * R') * (x-1)^(j+2) ≤ x^(j+2) * (p^e * R') := by
        intro x hx hxp
        have cp : Nat.Coprime (p^e) R' := Nat.Coprime.pow_left _
          ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
        rw [sig_mul cp]
        have a1 := pp_bound pP hx hxp e
        have a2 := rest_sig j (p+2) R' hR' x hx (by omega)
        calc sig (p^e) * sig R' * (x-1)^(j+2)
            = (sig (p^e) * (x-1)) * (sig R' * (x-1)^(j+1)) := by ring
          _ ≤ (x * p^e) * (x^(j+1) * R') := Nat.mul_le_mul a1 a2
          _ = x^(j+2) * (p^e * R') := by ring
      have hp_lt_bd : p < Bd := by
        have hRge_1 : 1 ≤ R' := le_trans (Nat.one_le_pow _ _ (by omega)) (rest_ge j (p+2) R' hR')
        have hp_le : p ≤ c * (p^e * R') := by
          have a1 : p ≤ p^e := Nat.le_self_pow (by omega) p
          have a2 : p ≤ p^e * R' := le_trans a1 (Nat.le_mul_of_pos_right _ hRge_1)
          exact le_trans a2 (Nat.le_mul_of_pos_left _ hc_pos)
        exact lt_of_le_of_lt hp_le top
      have hconcl : Concl Bd c sc j (srchG Bd E j) p := by
        rcases hmod with hm | hm
        · have hcv := pL_sound 5000 (st 1 p0 c sc) h1 (st_ge 1 p0 c sc hp0).1
          exact hcv p (st_le_of_def (Or.inl rfl) hp hm he hc_def (by linarith)) hp_lt_bd (by rw [hm, st_mod 1 p0 c sc (Or.inl rfl)])
        · have hcv := pL_sound 5000 (st 5 p0 c sc) h5 (st_ge 5 p0 c sc hp0).1
          exact hcv p (st_le_of_def (Or.inr rfl) hp hm he hc_def (by linarith)) hp_lt_bd (by rw [hm, st_mod 5 p0 c sc (Or.inr rfl)])
      exact use_concl pP (by omega) he hR' d3 d5 d23 d31 top eq.symm hE hconcl hR_sig
        (fun c' sc' hc' hsc' hkk htop' heq' =>
          ih c' sc' (p+2) R' (by omega)
            (by rw [hsc']; exact lt_of_lt_of_le hElt (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (pow_pos pP.pos e) (pow_le_geo p e))))
            hR'
            (hc' ▸ dvd_mul_right _ _ |> dvd_trans d3)
            (hc' ▸ dvd_mul_right _ _ |> dvd_trans d5)
            (hc' ▸ dvd_mul_right _ _ |> dvd_trans d23)
            (hc' ▸ dvd_mul_right _ _ |> dvd_trans d31)
            (hc' ▸ hcop_R')
            (by rw [hc', hsc', sig_mul hcop_pe, sig_pow_geo pP, hsc])
            htop' heq'.symm
            (fun d hd => hdef d (by
              rw [hc', mul_assoc] at hd; exact hd))
            hkk)


private lemma sig_B : sig 160425 = 149079 + 160425 := by
  have h1 : (160425 : ℕ) = 3^2 * 5^2 * 23 * 31 := by norm_num
  rw [h1]
  have c3 : Nat.Coprime (3^2) (5^2 * (23 * 31)) := by norm_num
  have c5 : Nat.Coprime (5^2) (23 * 31) := by norm_num
  have c23 : Nat.Coprime 23 31 := by norm_num
  rw [show 3^2 * 5^2 * 23 * 31 = 3^2 * (5^2 * (23 * 31)) by ring,
      sig_mul c3, sig_mul c5, sig_mul c23,
      sig_pow_geo (by norm_num : Nat.Prime 3), sig_pow_geo (by norm_num : Nat.Prime 5),
      sig_prime (by norm_num : Nat.Prime 23), sig_prime (by norm_num : Nat.Prime 31)]
  decide

private lemma chain_B_ok : testChain 160425 25 23 149079 0 0 [1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475] = true := by decide +kernel

private def QuasiPracticalProper (n : ℕ) : Prop :=
  ∀ d, d ∣ n → d < n → 9 ≤ d → d ≤ ∑ x ∈ n.divisors.filter (· < d), x

private lemma dvd_B_mem {x : ℕ} (hx : x ∣ 160425) : x ∈ ([1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475,160425] : List ℕ) := by
  have hx_eq : x ∣ 3^2 * 5^2 * 23 * 31 := by simpa [show (160425 : ℕ) = 3^2 * 5^2 * 23 * 31 by norm_num] using hx
  have h1 : x ∣ 3^2 * (5^2 * (23 * 31)) := by rwa [show 3^2 * (5^2 * (23 * 31)) = 3^2 * 5^2 * 23 * 31 by ring]
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h1
  obtain ⟨c, d, hc, hd, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  obtain ⟨e, f, he, hf, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have ha' : a = 1 ∨ a = 3 ∨ a = 9 := by
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp ha
    interval_cases i <;> decide
  have hc' : c = 1 ∨ c = 5 ∨ c = 25 := by
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hc
    interval_cases i <;> decide
  have he' : e = 1 ∨ e = 23 := (by norm_num : Nat.Prime 23).eq_one_or_self_of_dvd e he
  have hf' : f = 1 ∨ f = 31 := (by norm_num : Nat.Prime 31).eq_one_or_self_of_dvd f hf
  rcases ha' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
    rcases he' with rfl | rfl <;> rcases hf' with rfl | rfl <;> decide

private lemma qp_B_check :
    (([1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475] : List ℕ).filter (fun d => decide (9 ≤ d))).all (fun d =>
      decide (d ≤ (([1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475] : List ℕ).filter (fun y => decide (y < d))).sum)) = true := by decide +kernel

private lemma qp_B_div_check : ([1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475] : List ℕ).all (fun z => decide (z ∣ 160425)) = true := by decide +kernel
private lemma qp_B_nodup : ([1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475] : List ℕ).Nodup := by decide +kernel

private lemma qp_B : QuasiPracticalProper 160425 := by
  intro d hd hdlt h9
  have hmem_all : d ∈ ([1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475,160425] : List ℕ) := dvd_B_mem hd
  have hmem : d ∈ ([1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475] : List ℕ) := by
    by_contra hnot
    have : d = 160425 := by
      have := List.mem_append.mp (show d ∈ ([1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475] : List ℕ) ++ [160425] from hmem_all)
      rcases this with h1 | h2
      · exact absurd h1 hnot
      · simpa using h2
    omega
  have hx_le := of_decide_eq_true (List.all_eq_true.mp qp_B_check d
    (List.mem_filter.mpr ⟨hmem, decide_eq_true h9⟩))
  have hsub : (([1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475] : List ℕ).filter (fun y => decide (y < d))).toFinset ⊆
      (160425 : ℕ).divisors.filter (· < d) := by
    intro y hy
    rw [List.mem_toFinset, List.mem_filter] at hy
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨of_decide_eq_true (List.all_eq_true.mp qp_B_div_check y hy.1), by norm_num⟩, of_decide_eq_true hy.2⟩
  have hnd : (([1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475] : List ℕ).filter (fun y => decide (y < d))).Nodup := qp_B_nodup.filter _
  calc d ≤ (([1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475] : List ℕ).filter (fun y => decide (y < d))).sum := hx_le
    _ = ∑ y ∈ (([1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475] : List ℕ).filter (fun y => decide (y < d))).toFinset, y := by
        simpa using (List.sum_toFinset (fun x : ℕ => x) hnd).symm
    _ ≤ ∑ y ∈ (160425 : ℕ).divisors.filter (· < d), y := Finset.sum_le_sum_of_subset hsub

private lemma sum_proper_B : ∑ d ∈ (160425 : ℕ).properDivisors, d = 149079 := by
  have h1 := sig_B
  have h2 := sig_eq 160425
  omega

private lemma B_proper_step {M u p L : ℕ} {z : Finset ℕ}
    (hMpos : 0 < M) (hu : 0 < u) (hp : p.Prime) (hupd : u * p ∣ M)
    (hcop : Nat.Coprime 160425 p) (h2L : 2 * L ≤ 149079)
    (hwt_base : u * 149079 ≤ wt z)
    (hsub : ∀ w, w ∣ 160425 → w < 160425 → u * w ∈ z)
    (includeCoin : ∀ x, x ∣ 160425 * M → x < 160425 * M → x + 2 * L ≤ wt z → x ∈ z)
    (h1 : u * p + 2 * L ≤ wt z)
    (h3 : u * p ∈ z → u * p * 3 + 2 * L ≤ wt z)
    (h5 : u * p ∈ z → u * p * 3 ∈ z → u * p * 5 + 2 * L ≤ wt z) :
    ∀ e, e ∣ 160425 → e < 160425 → u * p * e ∈ z := by
  have hbase_img : ((160425 : ℕ).properDivisors.image (u * ·)) ⊆ z := by
    intro y hy; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    rw [Nat.mem_properDivisors] at hw; exact hsub w hw.1 hw.2
  have hdisj : ∀ (s : Finset ℕ), Disjoint ((160425 : ℕ).properDivisors.image (u * ·)) (s.image (u * p * ·)) := by
    intro s; rw [Finset.disjoint_left]; intro y hy1 hy2
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨x, _, heq⟩ := Finset.mem_image.mp hy2
    rw [Nat.mem_properDivisors] at hw
    have hw_eq : w = p * x := Nat.eq_of_mul_eq_mul_left hu (by rw [mul_assoc] at heq; exact heq.symm)
    exact (hp.coprime_iff_not_dvd.mp hcop.symm) (dvd_trans (hw_eq ▸ dvd_mul_right p x) hw.1)
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro he_dvd he_lt
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd (by norm_num)
    have hlt_m : u * p * e < 160425 * M := by
      have a2 : u * p ≤ M := Nat.le_of_dvd hMpos hupd
      calc u * p * e < u * p * 160425 := Nat.mul_lt_mul_of_pos_left he_lt (Nat.mul_pos hu hp.pos)
        _ ≤ M * 160425 := Nat.mul_le_mul_right 160425 a2
        _ = 160425 * M := mul_comm M 160425
    have hdvd_m : u * p * e ∣ 160425 * M := by
      rw [mul_comm 160425 M]; exact Nat.mul_dvd_mul hupd he_dvd
    apply includeCoin (u * p * e) hdvd_m hlt_m
    by_cases he9 : 9 ≤ e
    · have hprev : ((160425 : ℕ).divisors.filter (· < e)).image (u * p * ·) ⊆ z := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.mem_filter, Nat.mem_divisors] at hx
        exact ih x hx.2 hx.1.1 (lt_trans hx.2 he_lt)
      have hsum_img : ∑ y ∈ ((160425 : ℕ).divisors.filter (· < e)).image (u * p * ·), y =
          u * p * ∑ x ∈ (160425 : ℕ).divisors.filter (· < e), x := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu hp.pos) h), ← Finset.mul_sum]
      have hsum_base : ∑ y ∈ ((160425 : ℕ).properDivisors.image (u * ·)), y = u * 149079 := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hu h), ← Finset.mul_sum, sum_proper_B]
      have hwt_comb : u * 149079 + u * p * ∑ x ∈ (160425 : ℕ).divisors.filter (· < e), x ≤ wt z := by
        calc u * 149079 + u * p * ∑ x ∈ (160425 : ℕ).divisors.filter (· < e), x
            = ∑ y ∈ ((160425 : ℕ).properDivisors.image (u * ·)), y +
              ∑ y ∈ ((160425 : ℕ).divisors.filter (· < e)).image (u * p * ·), y := by rw [hsum_base, hsum_img]
          _ = ∑ y ∈ ((160425 : ℕ).properDivisors.image (u * ·)) ∪
              ((160425 : ℕ).divisors.filter (· < e)).image (u * p * ·), y :=
              (Finset.sum_union (hdisj _)).symm
          _ ≤ wt z := Finset.sum_le_sum_of_subset (Finset.union_subset hbase_img hprev)
      have hqp_e := Nat.mul_le_mul_left (u * p) (qp_B e he_dvd he_lt he9)
      have h2L_u : 2 * L ≤ u * 149079 := le_trans h2L (Nat.le_mul_of_pos_left 149079 hu)
      omega
    · have he_small : e = 1 ∨ e = 3 ∨ e = 5 := by
        have hlt9 : e < 9 := by omega
        interval_cases e
        · left; rfl
        · exact absurd he_dvd (by norm_num)
        · right; left; rfl
        · exact absurd he_dvd (by norm_num)
        · right; right; rfl
        · exact absurd he_dvd (by norm_num)
        · exact absurd he_dvd (by norm_num)
        · exact absurd he_dvd (by norm_num)
      rcases he_small with rfl | rfl | rfl
      · simpa using h1
      · exact h3 (by simpa using ih 1 (by omega) (one_dvd _) (by norm_num))
      · exact h5 (by simpa using ih 1 (by omega) (one_dvd _) (by norm_num))
          (ih 3 (by omega) (by norm_num) (by norm_num))

private lemma add_ds16 {M p p1 u' : ℕ} {z : Finset ℕ}
    (hMpos : 0 < M) (hp : p.Prime) (hu' : 0 < u') (hp1 : 43 ≤ p1) (hp1_ub : p1 ≤ 191) (hp_ub : p ≤ 242236)
    (hupd : p1 * u' * p ∣ M)
    (hwt_base : p1 * u' * 149079 ≤ wt z)
    (includeCoin : ∀ x, x ∣ 160425 * M → x < 160425 * M → x + 2 * 23 ≤ wt z → x ∈ z) :
    5 * (p1 * u' * p) + 2 * 23 ≤ wt z := by
  have hmem : ∀ d, d ∣ 160425 → d ≤ 225 → d * p * u' + 2 * 23 ≤ wt z → d * p * u' ∈ z := by
    intro d hd hd225 hle
    have hdvd : d * p * u' ∣ 160425 * M := by
      have : p * u' ∣ M := dvd_trans ⟨p1, by ring⟩ hupd
      rw [show d * p * u' = d * (p * u') by ring]; exact Nat.mul_dvd_mul hd this
    have hlt : d * p * u' < 160425 * M := by
      have hpu_le_M : p * u' ≤ M := Nat.le_of_dvd (hMpos) (dvd_trans ⟨p1, by ring⟩ hupd)
      calc d * p * u' = d * (p * u') := by ring
        _ < 160425 * (p * u') := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hp.pos hu')
        _ ≤ 160425 * M := Nat.mul_le_mul_left 160425 hpu_le_M
    exact includeCoin _ hdvd hlt hle
  have hadd_sum : ∀ (ds : List ℕ), ds.Nodup → (∀ d ∈ ds, d ∣ 160425 ∧ d * p * u' ∈ z) →
      ds.sum * (p * u') ≤ wt z := by
    intro ds hnd hall
    have hsub : (ds.map (fun d => d * p * u')).toFinset ⊆ z := by
      intro y hy; rw [List.mem_toFinset, List.mem_map] at hy
      obtain ⟨d, hd, rfl⟩ := hy; exact (hall d hd).2
    have hnd_map : (ds.map (fun d => d * p * u')).Nodup :=
      hnd.map (fun a b h => Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp.pos hu') (by rw [mul_assoc, mul_assoc] at h; exact h))
    have hsum_eq : (ds.map (fun d => d * p * u')).sum = ds.sum * (p * u') := by
      clear hall hsub hnd_map hnd
      induction ds with
      | nil => simp
      | cons d ds ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    calc ds.sum * (p * u') = (ds.map (fun d => d * p * u')).sum := hsum_eq.symm
      _ = ∑ y ∈ (ds.map (fun d => d * p * u')).toFinset, y := by
          have h := List.sum_toFinset id hnd_map
          rw [List.map_id] at h
          exact h.symm
      _ ≤ wt z := Finset.sum_le_sum_of_subset hsub
  have hw0 : 43 * 149079 * u' ≤ wt z := by
    calc 43 * 149079 * u' ≤ p1 * 149079 * u' := Nat.mul_le_mul_right u' (Nat.mul_le_mul_right 149079 hp1)
      _ = p1 * u' * 149079 := by ring
      _ ≤ wt z := hwt_base
  have m1 : 1 * p * u' ∈ z := hmem 1 (by norm_num) (by norm_num) (by
    have : 1 * p * u' + 2 * 23 ≤ (1 * 242236 + 2 * 23) * u' := by nlinarith
    have : 1 * 242236 + 2 * 23 ≤ 43 * 149079 := by norm_num
    nlinarith)
  have m3 : 3 * p * u' ∈ z := hmem 3 (by norm_num) (by norm_num) (by
    have : 3 * p * u' + 2 * 23 ≤ (3 * 242236 + 2 * 23) * u' := by nlinarith
    have : 3 * 242236 + 2 * 23 ≤ 43 * 149079 := by norm_num
    nlinarith)
  have m5 : 5 * p * u' ∈ z := hmem 5 (by norm_num) (by norm_num) (by
    have : 5 * p * u' + 2 * 23 ≤ (5 * 242236 + 2 * 23) * u' := by nlinarith
    have : 5 * 242236 + 2 * 23 ≤ 43 * 149079 := by norm_num
    nlinarith)
  have m9 : 9 * p * u' ∈ z := hmem 9 (by norm_num) (by norm_num) (by
    have : 9 * p * u' + 2 * 23 ≤ (9 * 242236 + 2 * 23) * u' := by nlinarith
    have : 9 * 242236 + 2 * 23 ≤ 43 * 149079 := by norm_num
    nlinarith)
  have m15 : 15 * p * u' ∈ z := hmem 15 (by norm_num) (by norm_num) (by
    have : 15 * p * u' + 2 * 23 ≤ (15 * 242236 + 2 * 23) * u' := by nlinarith
    have : 15 * 242236 + 2 * 23 ≤ 43 * 149079 := by norm_num
    nlinarith)
  have m23 : 23 * p * u' ∈ z := hmem 23 (by norm_num) (by norm_num) (by
    have : 23 * p * u' + 2 * 23 ≤ (23 * 242236 + 2 * 23) * u' := by nlinarith
    have : 23 * 242236 + 2 * 23 ≤ 43 * 149079 := by norm_num
    nlinarith)
  have m25 : 25 * p * u' ∈ z := hmem 25 (by norm_num) (by norm_num) (by
    have : 25 * p * u' + 2 * 23 ≤ (25 * 242236 + 2 * 23) * u' := by nlinarith
    have : 25 * 242236 + 2 * 23 ≤ 43 * 149079 := by norm_num
    nlinarith)
  have w81 : 81 * (p * u') ≤ wt z := hadd_sum [1,3,5,9,15,23,25] (by decide) (by
    intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by norm_num, by assumption⟩)
  have m31 : 31 * p * u' ∈ z := hmem 31 (by norm_num) (by norm_num) (by nlinarith)
  have m45 : 45 * p * u' ∈ z := hmem 45 (by norm_num) (by norm_num) (by nlinarith)
  have m69 : 69 * p * u' ∈ z := hmem 69 (by norm_num) (by norm_num) (by nlinarith)
  have m75 : 75 * p * u' ∈ z := hmem 75 (by norm_num) (by norm_num) (by nlinarith)
  have w301 : 301 * (p * u') ≤ wt z := hadd_sum [1,3,5,9,15,23,25,31,45,69,75] (by decide) (by
    intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by norm_num, by assumption⟩)
  have m93 : 93 * p * u' ∈ z := hmem 93 (by norm_num) (by norm_num) (by nlinarith)
  have m115 : 115 * p * u' ∈ z := hmem 115 (by norm_num) (by norm_num) (by nlinarith)
  have m155 : 155 * p * u' ∈ z := hmem 155 (by norm_num) (by norm_num) (by nlinarith)
  have m207 : 207 * p * u' ∈ z := hmem 207 (by norm_num) (by norm_num) (by nlinarith)
  have m225 : 225 * p * u' ∈ z := hmem 225 (by norm_num) (by norm_num) (by nlinarith)
  have w1096 : 1096 * (p * u') ≤ wt z := hadd_sum [1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225] (by decide) (by
    intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by norm_num, by assumption⟩)
  nlinarith

private lemma h3_4_2_3_E2 : srchG (10^21) 2 4 88646844375 172840123456 43 = true := by decide +kernel
private lemma h3_4_4_1_E2 : srchG (10^21) 2 4 48797274375 95051898656 43 = true := by decide +kernel
private lemma h3_6_2_3_E2 : srchG (10^21) 2 4 2216171109375 4322330923456 43 = true := by decide +kernel
private lemma h3_6_4_1_E2 : srchG (10^21) 2 4 1219931859375 2377027698656 43 = true := by decide +kernel
private lemma h3_10_2_1_E2 : srchG (10^21) 2 4 1441318359375 2808203067488 43 = true := by decide +kernel
private lemma h3_4_2_3_E22 : srchG (10^21) 22 4 88646844375 172840123456 43 = true := by decide +kernel
private lemma h3_4_4_1_E22 : srchG (10^21) 22 4 48797274375 95051898656 43 = true := by decide +kernel
private lemma h3_6_2_3_E22 : srchG (10^21) 22 4 2216171109375 4322330923456 43 = true := by decide +kernel
private lemma h3_6_4_1_E22 : srchG (10^21) 22 4 1219931859375 2377027698656 43 = true := by decide +kernel
private lemma h3_10_2_1_E22 : srchG (10^21) 22 4 1441318359375 2808203067488 43 = true := by decide +kernel
private lemma h3_421_E2_r5 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) (10^21) 40 47 = true := by decide +kernel
private lemma h3_421_E2_r1_0 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) 67 5 43 = true := by decide +kernel
private lemma h3_421_E2_r1_1 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) 73 2 67 = true := by decide +kernel
private lemma h3_421_E2_r1_2 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) 79 2 73 = true := by decide +kernel
private lemma h3_421_E2_r1_3 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) 97 4 79 = true := by decide +kernel
private lemma h3_421_E2_r1_4 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) 103 2 97 = true := by decide +kernel
private lemma h3_421_E2_r1_5 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) 109 2 103 = true := by decide +kernel
private lemma h3_421_E2_r1_6 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) 127 4 109 = true := by decide +kernel
private lemma h3_421_E2_r1_7 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) 151 5 127 = true := by decide +kernel
private lemma h3_421_E2_r1_8 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) 157 2 151 = true := by decide +kernel
private lemma h3_421_E2_r1_9 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) 163 2 157 = true := by decide +kernel
private lemma h3_421_E2_r1_10 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) 181 4 163 = true := by decide +kernel
private lemma h3_421_E2_r1_11 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) 193 3 181 = true := by decide +kernel
private lemma h3_421_E2_r1_12 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) (10^21) 40 193 = true := by decide +kernel
private lemma h3_421_E2_cov1 : Cover (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) (10^21) 43 := by
  intro p hp hpc hmod
  by_cases h0 : p < 67
  · exact pL_sound _ 43 h3_421_E2_r1_0 (by omega) p (by omega) h0 (by omega)
  by_cases h1 : p < 73
  · exact pL_sound _ 67 h3_421_E2_r1_1 (by omega) p (by omega) h1 (by omega)
  by_cases h2 : p < 79
  · exact pL_sound _ 73 h3_421_E2_r1_2 (by omega) p (by omega) h2 (by omega)
  by_cases h3 : p < 97
  · exact pL_sound _ 79 h3_421_E2_r1_3 (by omega) p (by omega) h3 (by omega)
  by_cases h4 : p < 103
  · exact pL_sound _ 97 h3_421_E2_r1_4 (by omega) p (by omega) h4 (by omega)
  by_cases h5 : p < 109
  · exact pL_sound _ 103 h3_421_E2_r1_5 (by omega) p (by omega) h5 (by omega)
  by_cases h6 : p < 127
  · exact pL_sound _ 109 h3_421_E2_r1_6 (by omega) p (by omega) h6 (by omega)
  by_cases h7 : p < 151
  · exact pL_sound _ 127 h3_421_E2_r1_7 (by omega) p (by omega) h7 (by omega)
  by_cases h8 : p < 157
  · exact pL_sound _ 151 h3_421_E2_r1_8 (by omega) p (by omega) h8 (by omega)
  by_cases h9 : p < 163
  · exact pL_sound _ 157 h3_421_E2_r1_9 (by omega) p (by omega) h9 (by omega)
  by_cases h10 : p < 181
  · exact pL_sound _ 163 h3_421_E2_r1_10 (by omega) p (by omega) h10 (by omega)
  by_cases h11 : p < 193
  · exact pL_sound _ 181 h3_421_E2_r1_11 (by omega) p (by omega) h11 (by omega)
  exact pL_sound _ 193 h3_421_E2_r1_12 (by omega) p (by omega) hpc (by omega)
private lemma h3_421_E2_cov5 : Cover (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) (10^21) 47 :=
  pL_sound 40 47 h3_421_E2_r5 (by omega)
private lemma h3_421_E22_r5 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) (10^21) 40 47 = true := by decide +kernel
private lemma h3_421_E22_r1_0 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) 67 5 43 = true := by decide +kernel
private lemma h3_421_E22_r1_1 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) 73 2 67 = true := by decide +kernel
private lemma h3_421_E22_r1_2 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) 79 2 73 = true := by decide +kernel
private lemma h3_421_E22_r1_3 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) 97 4 79 = true := by decide +kernel
private lemma h3_421_E22_r1_4 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) 103 2 97 = true := by decide +kernel
private lemma h3_421_E22_r1_5 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) 109 2 103 = true := by decide +kernel
private lemma h3_421_E22_r1_6 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) 127 4 109 = true := by decide +kernel
private lemma h3_421_E22_r1_7 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) 151 5 127 = true := by decide +kernel
private lemma h3_421_E22_r1_8 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) 157 2 151 = true := by decide +kernel
private lemma h3_421_E22_r1_9 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) 163 2 157 = true := by decide +kernel
private lemma h3_421_E22_r1_10 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) 181 4 163 = true := by decide +kernel
private lemma h3_421_E22_r1_11 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) 193 3 181 = true := by decide +kernel
private lemma h3_421_E22_r1_12 : pL (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) (10^21) 40 193 = true := by decide +kernel
private lemma h3_421_E22_cov1 : Cover (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) (10^21) 43 := by
  intro p hp hpc hmod
  by_cases h0 : p < 67
  · exact pL_sound _ 43 h3_421_E22_r1_0 (by omega) p (by omega) h0 (by omega)
  by_cases h1 : p < 73
  · exact pL_sound _ 67 h3_421_E22_r1_1 (by omega) p (by omega) h1 (by omega)
  by_cases h2 : p < 79
  · exact pL_sound _ 73 h3_421_E22_r1_2 (by omega) p (by omega) h2 (by omega)
  by_cases h3 : p < 97
  · exact pL_sound _ 79 h3_421_E22_r1_3 (by omega) p (by omega) h3 (by omega)
  by_cases h4 : p < 103
  · exact pL_sound _ 97 h3_421_E22_r1_4 (by omega) p (by omega) h4 (by omega)
  by_cases h5 : p < 109
  · exact pL_sound _ 103 h3_421_E22_r1_5 (by omega) p (by omega) h5 (by omega)
  by_cases h6 : p < 127
  · exact pL_sound _ 109 h3_421_E22_r1_6 (by omega) p (by omega) h6 (by omega)
  by_cases h7 : p < 151
  · exact pL_sound _ 127 h3_421_E22_r1_7 (by omega) p (by omega) h7 (by omega)
  by_cases h8 : p < 157
  · exact pL_sound _ 151 h3_421_E22_r1_8 (by omega) p (by omega) h8 (by omega)
  by_cases h9 : p < 163
  · exact pL_sound _ 157 h3_421_E22_r1_9 (by omega) p (by omega) h9 (by omega)
  by_cases h10 : p < 181
  · exact pL_sound _ 163 h3_421_E22_r1_10 (by omega) p (by omega) h10 (by omega)
  by_cases h11 : p < 193
  · exact pL_sound _ 181 h3_421_E22_r1_11 (by omega) p (by omega) h11 (by omega)
  exact pL_sound _ 193 h3_421_E22_r1_12 (by omega) p (by omega) hpc (by omega)
private lemma h3_421_E22_cov5 : Cover (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) (10^21) 47 :=
  pL_sound 40 47 h3_421_E22_r5 (by omega)

private lemma h3_421_sound {E R : ℕ} (hE : E = 2 ∨ E = 22)
    (hR : Rest 4 43 R) (hlt : 92244375 * R < 10^21)
    (heq : 2 * (92244375 * R) + E = 179667488 * sig R)
    (hdef : ∀ d ∈ (92244375 * R).properDivisors, sig d < 2 * d) : False := by
  rw [Rest] at hR
  obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := hR
  have hc_pos : 0 < (92244375 : ℕ) := by norm_num
  have hcop_R : Nat.Coprime 92244375 (p^e * R') := by
    have hcp : ∀ q, q.Prime → q < 43 → Nat.Coprime q (p^e * R') := fun q hq hql =>
      Nat.Coprime.mul_right (((Nat.coprime_primes hq pP).mpr (by omega)).pow_right e)
        (Nat.Coprime.coprime_dvd_right (dvd_refl R') (by
          rw [Nat.Prime.coprime_iff_not_dvd hq]
          exact rest_ndvd 3 (p+2) R' hR' q hq (by omega)))
    have h1 : (92244375 : ℕ) = 3^2 * 5^4 * 23^2 * 31^1 := by norm_num
    rw [h1]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      ((hcp 3 (by norm_num) (by omega)).pow_left 2)
      ((hcp 5 (by norm_num) (by omega)).pow_left 4))
      ((hcp 23 (by norm_num) (by omega)).pow_left 2))
      ((hcp 31 (by norm_num) (by omega)).pow_left 1)
  have hcop_pe : Nat.Coprime 92244375 (p^e) := (Nat.coprime_mul_iff_right.mp hcop_R).1
  have hcop_R' : Nat.Coprime (92244375 * p^e) R' :=
    Nat.Coprime.mul_left (Nat.coprime_mul_iff_right.mp hcop_R).2
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd 3 (p+2) R' hR' p pP (by omega))))
  have hsig_c : sig 92244375 = 179667488 := by
    have h1 : (92244375 : ℕ) = 3^2 * 5^4 * 23^2 * 31^1 := by norm_num
    rw [h1]
    have cp3 : Nat.Coprime (3^2) (5^4 * (23^2 * 31^1)) := by norm_num
    have cp5 : Nat.Coprime (5^4) (23^2 * 31^1) := by norm_num
    have cp23 : Nat.Coprime (23^2) (31^1) := by norm_num
    rw [show 3^2 * 5^4 * 23^2 * 31^1 = 3^2 * (5^4 * (23^2 * 31^1)) by ring,
        sig_mul cp3, sig_mul cp5, sig_mul cp23,
        sig_pow_geo (by norm_num : Nat.Prime 3), sig_pow_geo (by norm_num : Nat.Prime 5),
        sig_pow_geo (by norm_num : Nat.Prime 23), sig_pow_geo (by norm_num : Nat.Prime 31)]
    decide
  have hdef_pe : 179667488 * geo p e < 2 * (92244375 * p^e) := by
    have hRge : 1 < R' := by
      have := rest_ge 3 (p+2) R' hR'
      exact lt_of_lt_of_le (by omega) (le_trans (Nat.le_self_pow (by omega) (p+2)) this)
    have hlt' : 92244375 * p^e < 92244375 * (p^e * R') := by
      rw [← mul_assoc]; simpa using Nat.mul_lt_mul_of_pos_left hRge (Nat.mul_pos hc_pos (pow_pos pP.pos e))
    have h := hdef (92244375 * p^e) (mem_pd ⟨R', by ring⟩ hlt')
    rwa [sig_mul hcop_pe, hsig_c, sig_pow_geo pP] at h
  have hmod := mod6_of_prime pP (by omega)
  have hR_sig : ∀ x, 2 ≤ x → x ≤ p → sig (p^e * R') * (x-1)^5 ≤ x^5 * (p^e * R') := by
    intro x hx hxp
    have cp : Nat.Coprime (p^e) R' := Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd 3 (p+2) R' hR' p pP (by omega)))
    rw [sig_mul cp]
    have a1 := pp_bound pP hx hxp e
    have a2 := rest_sig 3 (p+2) R' hR' x hx (by omega)
    calc sig (p^e) * sig R' * (x-1)^5
        = (sig (p^e) * (x-1)) * (sig R' * (x-1)^4) := by ring
      _ ≤ (x * p^e) * (x^4 * R') := Nat.mul_le_mul a1 a2
      _ = x^5 * (p^e * R') := by ring
  have hp_lt_bd : p < 10^21 := by
    have hRge_1 : 1 ≤ R' := le_trans (Nat.one_le_pow _ _ (by omega)) (rest_ge 3 (p+2) R' hR')
    have hp_le : p ≤ 92244375 * (p^e * R') := by
      have a1 : p ≤ p^e := Nat.le_self_pow (by omega) p
      have a2 : p ≤ p^e * R' := le_trans a1 (Nat.le_mul_of_pos_right _ hRge_1)
      exact le_trans a2 (Nat.le_mul_of_pos_left _ hc_pos)
    exact lt_of_le_of_lt hp_le hlt
  rcases hE with rfl | rfl
  · have hconcl : Concl (10^21) 92244375 179667488 3 (srchG (10^21) 2 3) p := by
      rcases hmod with hm | hm
      · exact h3_421_E2_cov1 p hp hp_lt_bd (by omega)
      · exact h3_421_E2_cov5 p (by omega) hp_lt_bd (by omega)
    exact use_concl pP hp he hR' (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlt heq.symm (Or.inl rfl) hconcl hR_sig
      (fun c' sc' hc' hsc' hkk htop' heq' =>
        srchG_sound (Or.inl rfl) 3 c' sc' (p+2) R' (by omega)
          (by rw [hsc']; exact lt_of_lt_of_le (by decide : 2 < 179667488) (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (pow_pos pP.pos e) (pow_le_geo p e))))
          hR'
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 3 ∣ 92244375))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 5 ∣ 92244375))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 23 ∣ 92244375))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 31 ∣ 92244375))
          (hc' ▸ hcop_R')
          (by rw [hc', hsc', sig_mul hcop_pe, hsig_c, sig_pow_geo pP])
          htop' heq'.symm
          (fun d hd => hdef d (by rw [hc', mul_assoc] at hd; exact hd))
          hkk)
  · have hconcl : Concl (10^21) 92244375 179667488 3 (srchG (10^21) 22 3) p := by
      rcases hmod with hm | hm
      · exact h3_421_E22_cov1 p hp hp_lt_bd (by omega)
      · exact h3_421_E22_cov5 p (by omega) hp_lt_bd (by omega)
    exact use_concl pP hp he hR' (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlt heq.symm (Or.inr rfl) hconcl hR_sig
      (fun c' sc' hc' hsc' hkk htop' heq' =>
        srchG_sound (Or.inr rfl) 3 c' sc' (p+2) R' (by omega)
          (by rw [hsc']; exact lt_of_lt_of_le (by decide : 22 < 179667488) (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (pow_pos pP.pos e) (pow_le_geo p e))))
          hR'
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 3 ∣ 92244375))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 5 ∣ 92244375))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 23 ∣ 92244375))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 31 ∣ 92244375))
          (hc' ▸ hcop_R')
          (by rw [hc', hsc', sig_mul hcop_pe, hsig_c, sig_pow_geo pP])
          htop' heq'.symm
          (fun d hd => hdef d (by rw [hc', mul_assoc] at hd; exact hd))
          hkk)

private lemma h3_621_E2_r5 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 2 3) (10^21) 40 47 = true := by decide +kernel
private lemma h3_621_E2_r1_0 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 2 3) 67 5 43 = true := by decide +kernel
private lemma h3_621_E2_r1_1 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 2 3) 73 2 67 = true := by decide +kernel
private lemma h3_621_E2_r1_2 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 2 3) 97 5 73 = true := by decide +kernel
private lemma h3_621_E2_r1_3 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 2 3) 103 2 97 = true := by decide +kernel
private lemma h3_621_E2_r1_4 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 2 3) 109 2 103 = true := by decide +kernel
private lemma h3_621_E2_r1_5 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 2 3) 127 4 109 = true := by decide +kernel
private lemma h3_621_E2_r1_6 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 2 3) 151 5 127 = true := by decide +kernel
private lemma h3_621_E2_r1_7 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 2 3) 193 8 151 = true := by decide +kernel
private lemma h3_621_E2_r1_8 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 2 3) (10^21) 40 193 = true := by decide +kernel
private lemma h3_621_E2_cov1 : Cover (10^21) 2306109375 4493067488 3 (srchG (10^21) 2 3) (10^21) 43 := by
  intro p hp hpc hmod
  by_cases h0 : p < 67
  · exact pL_sound _ 43 h3_621_E2_r1_0 (by omega) p (by omega) h0 (by omega)
  by_cases h1 : p < 73
  · exact pL_sound _ 67 h3_621_E2_r1_1 (by omega) p (by omega) h1 (by omega)
  by_cases h2 : p < 97
  · exact pL_sound _ 73 h3_621_E2_r1_2 (by omega) p (by omega) h2 (by omega)
  by_cases h3 : p < 103
  · exact pL_sound _ 97 h3_621_E2_r1_3 (by omega) p (by omega) h3 (by omega)
  by_cases h4 : p < 109
  · exact pL_sound _ 103 h3_621_E2_r1_4 (by omega) p (by omega) h4 (by omega)
  by_cases h5 : p < 127
  · exact pL_sound _ 109 h3_621_E2_r1_5 (by omega) p (by omega) h5 (by omega)
  by_cases h6 : p < 151
  · exact pL_sound _ 127 h3_621_E2_r1_6 (by omega) p (by omega) h6 (by omega)
  by_cases h7 : p < 193
  · exact pL_sound _ 151 h3_621_E2_r1_7 (by omega) p (by omega) h7 (by omega)
  exact pL_sound _ 193 h3_621_E2_r1_8 (by omega) p (by omega) hpc (by omega)
private lemma h3_621_E2_cov5 : Cover (10^21) 2306109375 4493067488 3 (srchG (10^21) 2 3) (10^21) 47 :=
  pL_sound 40 47 h3_621_E2_r5 (by omega)
private lemma h3_621_E22_r5 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 22 3) (10^21) 40 47 = true := by decide +kernel
private lemma h3_621_E22_r1_0 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 22 3) 67 5 43 = true := by decide +kernel
private lemma h3_621_E22_r1_1 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 22 3) 73 2 67 = true := by decide +kernel
private lemma h3_621_E22_r1_2 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 22 3) 97 5 73 = true := by decide +kernel
private lemma h3_621_E22_r1_3 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 22 3) 103 2 97 = true := by decide +kernel
private lemma h3_621_E22_r1_4 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 22 3) 109 2 103 = true := by decide +kernel
private lemma h3_621_E22_r1_5 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 22 3) 127 4 109 = true := by decide +kernel
private lemma h3_621_E22_r1_6 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 22 3) 151 5 127 = true := by decide +kernel
private lemma h3_621_E22_r1_7 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 22 3) 193 8 151 = true := by decide +kernel
private lemma h3_621_E22_r1_8 : pL (10^21) 2306109375 4493067488 3 (srchG (10^21) 22 3) (10^21) 40 193 = true := by decide +kernel
private lemma h3_621_E22_cov1 : Cover (10^21) 2306109375 4493067488 3 (srchG (10^21) 22 3) (10^21) 43 := by
  intro p hp hpc hmod
  by_cases h0 : p < 67
  · exact pL_sound _ 43 h3_621_E22_r1_0 (by omega) p (by omega) h0 (by omega)
  by_cases h1 : p < 73
  · exact pL_sound _ 67 h3_621_E22_r1_1 (by omega) p (by omega) h1 (by omega)
  by_cases h2 : p < 97
  · exact pL_sound _ 73 h3_621_E22_r1_2 (by omega) p (by omega) h2 (by omega)
  by_cases h3 : p < 103
  · exact pL_sound _ 97 h3_621_E22_r1_3 (by omega) p (by omega) h3 (by omega)
  by_cases h4 : p < 109
  · exact pL_sound _ 103 h3_621_E22_r1_4 (by omega) p (by omega) h4 (by omega)
  by_cases h5 : p < 127
  · exact pL_sound _ 109 h3_621_E22_r1_5 (by omega) p (by omega) h5 (by omega)
  by_cases h6 : p < 151
  · exact pL_sound _ 127 h3_621_E22_r1_6 (by omega) p (by omega) h6 (by omega)
  by_cases h7 : p < 193
  · exact pL_sound _ 151 h3_621_E22_r1_7 (by omega) p (by omega) h7 (by omega)
  exact pL_sound _ 193 h3_621_E22_r1_8 (by omega) p (by omega) hpc (by omega)
private lemma h3_621_E22_cov5 : Cover (10^21) 2306109375 4493067488 3 (srchG (10^21) 22 3) (10^21) 47 :=
  pL_sound 40 47 h3_621_E22_r5 (by omega)

private lemma h3_621_sound {E R : ℕ} (hE : E = 2 ∨ E = 22)
    (hR : Rest 4 43 R) (hlt : 2306109375 * R < 10^21)
    (heq : 2 * (2306109375 * R) + E = 4493067488 * sig R)
    (hdef : ∀ d ∈ (2306109375 * R).properDivisors, sig d < 2 * d) : False := by
  rw [Rest] at hR
  obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := hR
  have hc_pos : 0 < (2306109375 : ℕ) := by norm_num
  have hcop_R : Nat.Coprime 2306109375 (p^e * R') := by
    have hcp : ∀ q, q.Prime → q < 43 → Nat.Coprime q (p^e * R') := fun q hq hql =>
      Nat.Coprime.mul_right (((Nat.coprime_primes hq pP).mpr (by omega)).pow_right e)
        (Nat.Coprime.coprime_dvd_right (dvd_refl R') (by
          rw [Nat.Prime.coprime_iff_not_dvd hq]
          exact rest_ndvd 3 (p+2) R' hR' q hq (by omega)))
    have h1 : (2306109375 : ℕ) = 3^2 * 5^6 * 23^2 * 31^1 := by norm_num
    rw [h1]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      ((hcp 3 (by norm_num) (by omega)).pow_left 2)
      ((hcp 5 (by norm_num) (by omega)).pow_left 6))
      ((hcp 23 (by norm_num) (by omega)).pow_left 2))
      ((hcp 31 (by norm_num) (by omega)).pow_left 1)
  have hcop_pe : Nat.Coprime 2306109375 (p^e) := (Nat.coprime_mul_iff_right.mp hcop_R).1
  have hcop_R' : Nat.Coprime (2306109375 * p^e) R' :=
    Nat.Coprime.mul_left (Nat.coprime_mul_iff_right.mp hcop_R).2
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd 3 (p+2) R' hR' p pP (by omega))))
  have hsig_c : sig 2306109375 = 4493067488 := by
    have h1 : (2306109375 : ℕ) = 3^2 * 5^6 * 23^2 * 31^1 := by norm_num
    rw [h1]
    have cp3 : Nat.Coprime (3^2) (5^6 * (23^2 * 31^1)) := by norm_num
    have cp5 : Nat.Coprime (5^6) (23^2 * 31^1) := by norm_num
    have cp23 : Nat.Coprime (23^2) (31^1) := by norm_num
    rw [show 3^2 * 5^6 * 23^2 * 31^1 = 3^2 * (5^6 * (23^2 * 31^1)) by ring,
        sig_mul cp3, sig_mul cp5, sig_mul cp23,
        sig_pow_geo (by norm_num : Nat.Prime 3), sig_pow_geo (by norm_num : Nat.Prime 5),
        sig_pow_geo (by norm_num : Nat.Prime 23), sig_pow_geo (by norm_num : Nat.Prime 31)]
    decide
  have hdef_pe : 4493067488 * geo p e < 2 * (2306109375 * p^e) := by
    have hRge : 1 < R' := by
      have := rest_ge 3 (p+2) R' hR'
      exact lt_of_lt_of_le (by omega) (le_trans (Nat.le_self_pow (by omega) (p+2)) this)
    have hlt' : 2306109375 * p^e < 2306109375 * (p^e * R') := by
      rw [← mul_assoc]; simpa using Nat.mul_lt_mul_of_pos_left hRge (Nat.mul_pos hc_pos (pow_pos pP.pos e))
    have h := hdef (2306109375 * p^e) (mem_pd ⟨R', by ring⟩ hlt')
    rwa [sig_mul hcop_pe, hsig_c, sig_pow_geo pP] at h
  have hmod := mod6_of_prime pP (by omega)
  have hR_sig : ∀ x, 2 ≤ x → x ≤ p → sig (p^e * R') * (x-1)^5 ≤ x^5 * (p^e * R') := by
    intro x hx hxp
    have cp : Nat.Coprime (p^e) R' := Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd 3 (p+2) R' hR' p pP (by omega)))
    rw [sig_mul cp]
    have a1 := pp_bound pP hx hxp e
    have a2 := rest_sig 3 (p+2) R' hR' x hx (by omega)
    calc sig (p^e) * sig R' * (x-1)^5
        = (sig (p^e) * (x-1)) * (sig R' * (x-1)^4) := by ring
      _ ≤ (x * p^e) * (x^4 * R') := Nat.mul_le_mul a1 a2
      _ = x^5 * (p^e * R') := by ring
  have hp_lt_bd : p < 10^21 := by
    have hRge_1 : 1 ≤ R' := le_trans (Nat.one_le_pow _ _ (by omega)) (rest_ge 3 (p+2) R' hR')
    have hp_le : p ≤ 2306109375 * (p^e * R') := by
      have a1 : p ≤ p^e := Nat.le_self_pow (by omega) p
      have a2 : p ≤ p^e * R' := le_trans a1 (Nat.le_mul_of_pos_right _ hRge_1)
      exact le_trans a2 (Nat.le_mul_of_pos_left _ hc_pos)
    exact lt_of_le_of_lt hp_le hlt
  rcases hE with rfl | rfl
  · have hconcl : Concl (10^21) 2306109375 4493067488 3 (srchG (10^21) 2 3) p := by
      rcases hmod with hm | hm
      · exact h3_621_E2_cov1 p hp hp_lt_bd (by omega)
      · exact h3_621_E2_cov5 p (by omega) hp_lt_bd (by omega)
    exact use_concl pP hp he hR' (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlt heq.symm (Or.inl rfl) hconcl hR_sig
      (fun c' sc' hc' hsc' hkk htop' heq' =>
        srchG_sound (Or.inl rfl) 3 c' sc' (p+2) R' (by omega)
          (by rw [hsc']; exact lt_of_lt_of_le (by decide : 2 < 4493067488) (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (pow_pos pP.pos e) (pow_le_geo p e))))
          hR'
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 3 ∣ 2306109375))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 5 ∣ 2306109375))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 23 ∣ 2306109375))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 31 ∣ 2306109375))
          (hc' ▸ hcop_R')
          (by rw [hc', hsc', sig_mul hcop_pe, hsig_c, sig_pow_geo pP])
          htop' heq'.symm
          (fun d hd => hdef d (by rw [hc', mul_assoc] at hd; exact hd))
          hkk)
  · have hconcl : Concl (10^21) 2306109375 4493067488 3 (srchG (10^21) 22 3) p := by
      rcases hmod with hm | hm
      · exact h3_621_E22_cov1 p hp hp_lt_bd (by omega)
      · exact h3_621_E22_cov5 p (by omega) hp_lt_bd (by omega)
    exact use_concl pP hp he hR' (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlt heq.symm (Or.inr rfl) hconcl hR_sig
      (fun c' sc' hc' hsc' hkk htop' heq' =>
        srchG_sound (Or.inr rfl) 3 c' sc' (p+2) R' (by omega)
          (by rw [hsc']; exact lt_of_lt_of_le (by decide : 22 < 4493067488) (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (pow_pos pP.pos e) (pow_le_geo p e))))
          hR'
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 3 ∣ 2306109375))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 5 ∣ 2306109375))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 23 ∣ 2306109375))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by norm_num : 31 ∣ 2306109375))
          (hc' ▸ hcop_R')
          (by rw [hc', hsc', sig_mul hcop_pe, hsig_c, sig_pow_geo pP])
          htop' heq'.symm
          (fun d hd => hdef d (by rw [hc', mul_assoc] at hd; exact hd))
          hkk)


private lemma odd_pow_mul {a b : ℕ} (ha : Odd a) (hb : Odd b) : Odd (a * b) := ha.mul hb

private lemma sig_pre_eq (e5 e23 e31 : ℕ) :
    sig (9 * 5^e5 * 23^e23 * 31^e31) = 13 * geo 5 e5 * geo 23 e23 * geo 31 e31 := by
  have cp3_5 : Nat.Coprime 9 (5^e5) := (by norm_num : Nat.Coprime 9 5).pow_right e5
  have cp3_23 : Nat.Coprime 9 (23^e23) := (by norm_num : Nat.Coprime 9 23).pow_right e23
  have cp3_31 : Nat.Coprime 9 (31^e31) := (by norm_num : Nat.Coprime 9 31).pow_right e31
  have cp5_23 : Nat.Coprime (5^e5) (23^e23) := (by norm_num : Nat.Coprime 5 23).pow e5 e23
  have cp5_31 : Nat.Coprime (5^e5) (31^e31) := (by norm_num : Nat.Coprime 5 31).pow e5 e31
  have cp23_31 : Nat.Coprime (23^e23) (31^e31) := (by norm_num : Nat.Coprime 23 31).pow e23 e31
  have c_31 : Nat.Coprime (9 * 5^e5 * 23^e23) (31^e31) := (cp3_31.mul_left cp5_31).mul_left cp23_31
  have c_23 : Nat.Coprime (9 * 5^e5) (23^e23) := cp3_23.mul_left cp5_23
  rw [sig_mul c_31, sig_mul c_23, sig_mul cp3_5,
      show sig (9 : ℕ) = 13 by rw [show (9:ℕ)=3^2 by norm_num, sig_pow_geo (by norm_num : Nat.Prime 3)]; decide,
      sig_pow_geo (by norm_num : Nat.Prime 5), sig_pow_geo (by norm_num : Nat.Prime 23),
      sig_pow_geo (by norm_num : Nat.Prime 31)]

private lemma sig_full_eq (e5 e23 e31 p1 p2 p3 p4 p5 e1 e2 e3 e4 e5' : ℕ)
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime) (P5 : p5.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hcop_R : Nat.Coprime (9 * 5^e5 * 23^e23 * 31^e31) (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5')) :
    sig (9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5')) =
      13 * sig (5^e5) * sig (23^e23) * sig (31^e31) *
        sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5') := by
  have cp4 : Nat.Coprime (p4^e4) (p5^e5') := ((Nat.coprime_primes P4 P5).mpr (by omega)).pow _ _
  have cp3 : Nat.Coprime (p3^e3) (p4^e4 * p5^e5') :=
    Nat.Coprime.mul_right (((Nat.coprime_primes P3 P4).mpr (by omega)).pow _ _)
      (((Nat.coprime_primes P3 P5).mpr (by omega)).pow _ _)
  have cp2 : Nat.Coprime (p2^e2) (p3^e3 * (p4^e4 * p5^e5')) :=
    Nat.Coprime.mul_right (((Nat.coprime_primes P2 P3).mpr (by omega)).pow _ _)
      (Nat.Coprime.mul_right (((Nat.coprime_primes P2 P4).mpr (by omega)).pow _ _)
        (((Nat.coprime_primes P2 P5).mpr (by omega)).pow _ _))
  have cp1 : Nat.Coprime (p1^e1) (p2^e2 * (p3^e3 * (p4^e4 * p5^e5'))) :=
    Nat.Coprime.mul_right (((Nat.coprime_primes P1 P2).mpr (by omega)).pow _ _)
      (Nat.Coprime.mul_right (((Nat.coprime_primes P1 P3).mpr (by omega)).pow _ _)
        (Nat.Coprime.mul_right (((Nat.coprime_primes P1 P4).mpr (by omega)).pow _ _)
          (((Nat.coprime_primes P1 P5).mpr (by omega)).pow _ _)))
  rw [sig_mul hcop_R, sig_pre_eq e5 e23 e31,
      show p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' = p1^e1 * (p2^e2 * (p3^e3 * (p4^e4 * p5^e5'))) by ring,
      sig_mul cp1, sig_mul cp2, sig_mul cp3, sig_mul cp4,
      ← sig_pow_geo (by norm_num : Nat.Prime 5),
      ← sig_pow_geo (by norm_num : Nat.Prime 23),
      ← sig_pow_geo (by norm_num : Nat.Prime 31)]
  ring

private lemma odd_exp_contra {e5 e23 e31 p1 p2 p3 p4 p5 e1 e2 e3 e4 e5' : ℕ}
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime) (P5 : p5.Prime)
    (h1g : 43 ≤ p1) (h2g : 47 ≤ p2) (h3g : 53 ≤ p3) (h4g : 59 ≤ p4) (h5g : 61 ≤ p5)
    (he5 : 2 ≤ e5) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4) (he5' : 0 < e5')
    (hlt : 9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5') < 10^21)
    (hodd : Odd (sig (9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5'))))
    (hsig : sig (9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5')) =
      13 * sig (5^e5) * sig (23^e23) * sig (31^e31) *
        sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5')) : False := by
  have ev_of : ∀ {p e : ℕ}, p.Prime → Odd p → sig (p^e) ∣ sig (9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5')) → Even e := by
    intro p e hp hop hd
    by_contra hne
    have h2 := dvd_trans (dvd_sig_of_odd_exp hp hop (Nat.not_even_iff_odd.mp hne)) hd
    rcases hodd with ⟨m, hm⟩; rcases h2 with ⟨k, hk⟩; omega
  have d23 : sig (23^e23) ∣ sig (9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5')) := by rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _
  have d31 : sig (31^e31) ∣ sig (9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5')) := by rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
  have dp1 : sig (p1^e1) ∣ sig (9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5')) := by rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
  have dp2 : sig (p2^e2) ∣ sig (9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5')) := by rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have dp3 : sig (p3^e3) ∣ sig (9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5')) := by rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have dp4 : sig (p4^e4) ∣ sig (9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5')) := by rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dp5 : sig (p5^e5') ∣ sig (9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5')) := by rw [hsig]; exact dvd_mul_left _ _
  have ev23 := ev_of (by norm_num : Nat.Prime 23) (by decide) d23
  have ev31 := ev_of (by norm_num : Nat.Prime 31) (by decide) d31
  have ev1 := ev_of P1 (Nat.Prime.odd_of_ne_two P1 (by omega)) dp1
  have ev2 := ev_of P2 (Nat.Prime.odd_of_ne_two P2 (by omega)) dp2
  have ev3 := ev_of P3 (Nat.Prime.odd_of_ne_two P3 (by omega)) dp3
  have ev4 := ev_of P4 (Nat.Prime.odd_of_ne_two P4 (by omega)) dp4
  have ev5 := ev_of P5 (Nat.Prime.odd_of_ne_two P5 (by omega)) dp5
  have g2 : ∀ {e}, Even e → 0 < e → 2 ≤ e := fun ⟨k, hk⟩ h => by omega
  have b23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) (g2 ev23 he23)
  have b31 : 31^2 ≤ 31^e31 := Nat.pow_le_pow_right (by norm_num) (g2 ev31 he31)
  have b5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5
  have b1 : 43^2 ≤ p1^e1 := le_trans (Nat.pow_le_pow_left h1g 2) (Nat.pow_le_pow_right (by omega) (g2 ev1 he1))
  have b2 : 47^2 ≤ p2^e2 := le_trans (Nat.pow_le_pow_left h2g 2) (Nat.pow_le_pow_right (by omega) (g2 ev2 he2))
  have b3 : 53^2 ≤ p3^e3 := le_trans (Nat.pow_le_pow_left h3g 2) (Nat.pow_le_pow_right (by omega) (g2 ev3 he3))
  have b4 : 59^2 ≤ p4^e4 := le_trans (Nat.pow_le_pow_left h4g 2) (Nat.pow_le_pow_right (by omega) (g2 ev4 he4))
  have b5' : 61^2 ≤ p5^e5' := le_trans (Nat.pow_le_pow_left h5g 2) (Nat.pow_le_pow_right (by omega) (g2 ev5 he5'))
  have hge : 9 * 5^2 * 23^2 * 31^2 * (43^2 * 47^2 * 53^2 * 59^2 * 61^2) ≤
      9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5') :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 b5) b23) b31)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b1 b2) b3) b4) b5')
  have hbad : 9 * 5^2 * 23^2 * 31^2 * (43^2 * 47^2 * 53^2 * 59^2 * 61^2) < 10^21 :=
    lt_of_le_of_lt hge hlt
  norm_num at hbad


private lemma excl_even_H3 {e5 e23 e31 R E : ℕ} (he5 : 2 ≤ e5) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31)
    (hR : Rest 4 43 R) (hRge_p : 385499687 ≤ R) (hE : E = 2 ∨ E = 22)
    (hcop : Nat.Coprime (9 * 5^e5 * 23^e23 * 31^e31) R)
    (hlt : 9 * 5^e5 * 23^e23 * 31^e31 * R < 10^21)
    (heq : 2 * (9 * 5^e5 * 23^e23 * 31^e31 * R) + E = sig (9 * 5^e5 * 23^e23 * 31^e31 * R))
    (hdef : ∀ d ∈ (9 * 5^e5 * 23^e23 * 31^e31 * R).properDivisors, sig d < 2*d) : False := by
  have hsig_pre := sig_pre_eq e5 e23 e31
  have d3_c : 3 ∣ 9 * 5^e5 * 23^e23 * 31^e31 :=
    dvd_trans (by norm_num : 3 ∣ 9) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have d5_c : 5 ∣ 9 * 5^e5 * 23^e23 * 31^e31 :=
    dvd_trans (dvd_pow_self 5 (by omega)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have d23_c : 23 ∣ 9 * 5^e5 * 23^e23 * 31^e31 :=
    dvd_trans (dvd_pow_self 23 (by omega)) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have d31_c : 31 ∣ 9 * 5^e5 * 23^e23 * 31^e31 :=
    dvd_trans (dvd_pow_self 31 (by omega)) (dvd_mul_left _ _)
  have hokm : okm (13 * geo 5 e5 * geo 23 e23 * geo 31 e31) = true := by
    rw [sig_mul hcop, hsig_pre] at heq
    exact okm_true (dvd_mul_of_dvd_left d3_c R) (dvd_mul_of_dvd_left d5_c R)
      (dvd_mul_of_dvd_left d23_c R) (dvd_mul_of_dvd_left d31_c R) heq.symm hE
  have he5_ub : e5 ≤ 12 := by
    by_contra hc; have hc' : 13 ≤ e5 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^13 * 23 * 31 ≤ 9 * 5^e5 * 23^e23 * 31^e31 :=
      Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) hc'))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 23) he23))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 31) he31)
    have : 9 * 5^13 * 23 * 31 * 385499687 < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  have he23_ub : e23 ≤ 6 := by
    by_contra hc; have hc' : 7 ≤ e23 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^2 * 23^7 * 31 ≤ 9 * 5^e5 * 23^e23 * 31^e31 :=
      Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) he5))
        (Nat.pow_le_pow_right (by norm_num) hc'))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 31) he31)
    have : 9 * 5^2 * 23^7 * 31 * 385499687 < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  have he31_ub : e31 ≤ 5 := by
    by_contra hc; have hc' : 6 ≤ e31 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^2 * 23 * 31^6 ≤ 9 * 5^e5 * 23^e23 * 31^e31 :=
      Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) he5))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 23) he23))
        (Nat.pow_le_pow_right (by norm_num) hc')
    have : 9 * 5^2 * 23 * 31^6 * 385499687 < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  interval_cases e5 <;> interval_cases e23 <;> interval_cases e31
  all_goals try (exfalso; revert hokm; decide +kernel)
  all_goals try (have hbad : _ < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hRge_p) hlt; norm_num at hbad)
  · exact h3_421_sound hE hR (by norm_num at hlt ⊢; exact hlt)
      (by rw [sig_mul hcop, hsig_pre] at heq; norm_num [geo] at heq ⊢; exact heq) hdef
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inl rfl) 4 _ _ 43 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d31_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef h3_4_2_3_E2
    · exact srchG_sound (Or.inr rfl) 4 _ _ 43 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d31_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef h3_4_2_3_E22
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inl rfl) 4 _ _ 43 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d31_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef h3_4_4_1_E2
    · exact srchG_sound (Or.inr rfl) 4 _ _ 43 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d31_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef h3_4_4_1_E22
  · exact h3_621_sound hE hR (by norm_num at hlt ⊢; exact hlt)
      (by rw [sig_mul hcop, hsig_pre] at heq; norm_num [geo] at heq ⊢; exact heq) hdef
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inl rfl) 4 _ _ 43 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d31_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef h3_6_2_3_E2
    · exact srchG_sound (Or.inr rfl) 4 _ _ 43 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d31_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef h3_6_2_3_E22
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inl rfl) 4 _ _ 43 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d31_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef h3_6_4_1_E2
    · exact srchG_sound (Or.inr rfl) 4 _ _ 43 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d31_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef h3_6_4_1_E22
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inl rfl) 4 _ _ 43 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d31_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef h3_10_2_1_E2
    · exact srchG_sound (Or.inr rfl) 4 _ _ 43 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d31_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef h3_10_2_1_E22


private lemma close_H3 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3,2,true),(5,2,false),(23,1,false),(31,1,false)] 43 5 (10^21) := by
  intro closes xs ys ⟨hslots, hys, hlen⟩ ⟨_, _⟩
  dsimp only
  intro hlt hweird hdef
  match xs, hslots with
  | [x3, x5, x23, x31], .cons h3 (.cons h5 (.cons h23 (.cons h31 .nil))) =>
    match ys, hlen, hys with
    | [y1, y2, y3, y4, y5], _, hy =>
      simp only [List.foldr_cons, List.foldr_nil] at hy
      obtain ⟨h1lo, _, P1, _, e1pos, h2lo, _, P2, _, e2pos, h3lo, _, P3, _, e3pos,
              h4lo, _, P4, _, e4pos, h5lo, _, P5, _, e5pos, _⟩ := hy
      rcases h3 with ⟨_, h3p, _, h3f⟩
      rcases h5 with ⟨_, h5p, h5e, _⟩
      rcases h23 with ⟨_, h23p, h23e, _⟩
      rcases h31 with ⟨_, h31p, h31e, _⟩
      have h3e' : x3.2 = 2 := (h3f rfl).symm
      have hp1g : 43 ≤ y1.1 := h1lo
      have hp2g : 47 ≤ y2.1 := by
        by_contra hc; interval_cases y2.1 <;> try omega
        all_goals norm_num at P2
      have hp3g : 53 ≤ y3.1 := by
        by_contra hc; interval_cases y3.1 <;> try omega
        all_goals norm_num at P3
      have hp4g : 59 ≤ y4.1 := by
        by_contra hc; interval_cases y4.1 <;> try omega
        all_goals norm_num at P4
      have hp5g : 61 ≤ y5.1 := by
        by_contra hc; interval_cases y5.1 <;> try omega
        all_goals norm_num at P5
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, h3p.symm, h3e', h5p.symm, h23p.symm,
        h31p.symm] at hlt hweird hdef
      set e5 := x5.2; set e23 := x23.2; set e31 := x31.2
      change 2 ≤ e5 at h5e; change 1 ≤ e23 at h23e; change 1 ≤ e31 at h31e
      set p1 := y1.1; set p2 := y2.1; set p3 := y3.1; set p4 := y4.1; set p5 := y5.1
      set e1 := y1.2; set e2 := y2.2; set e3 := y3.2; set e4 := y4.2; set e5' := y5.2
      change p1 + 2 ≤ p2 at h2lo; change p2 + 2 ≤ p3 at h3lo
      change p3 + 2 ≤ p4 at h4lo; change p4 + 2 ≤ p5 at h5lo
      change 0 < e1 at e1pos; change 0 < e2 at e2pos; change 0 < e3 at e3pos
      change 0 < e4 at e4pos; change 0 < e5' at e5pos
      set M := 5^(e5-2) * 23^(e23-1) * 31^(e31-1) * p1^e1 * p2^e2 * p3^e3 * p4^e4 with hMdef
      have heq_n : 160425 * M * p5^e5' =
          3^2 * (5^e5 * (23^e23 * (31^e31 * (p1^e1 * (p2^e2 * (p3^e3 * (p4^e4 * p5^e5'))))))) := by
        have h1 : 5^2 * 5^(e5-2) = 5^e5 := by rw [← pow_add]; congr 1; omega
        have h2 : 23^1 * 23^(e23-1) = 23^e23 := by rw [← pow_add]; congr 1; omega
        have h3 : 31^1 * 31^(e31-1) = 31^e31 := by rw [← pow_add]; congr 1; omega
        rw [hMdef]
        calc 160425 * (5^(e5-2) * 23^(e23-1) * 31^(e31-1) * p1^e1 * p2^e2 * p3^e3 * p4^e4) * p5^e5'
            = 3^2 * (5^2 * 5^(e5-2)) * (23^1 * 23^(e23-1)) * (31^1 * 31^(e31-1)) * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5') := by ring
          _ = _ := by rw [h1, h2, h3]; ring
      have hdef' : ∀ d ∈ (160425 * M * p5^e5').properDivisors, d.Deficient := by
        intro d hd; apply hdef d; rw [heq_n] at hd; exact hd
      have hMpos : 0 < M := by rw [hMdef]; positivity
      have hMge : 43 * 47 * 53 * 59 ≤ M := by
        rw [hMdef]
        have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 31^(e31-1) :=
          Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
        calc 43 * 47 * 53 * 59 = 1 * 43 * 47 * 53 * 59 := by ring
          _ ≤ (5^(e5-2) * 23^(e23-1) * 31^(e31-1)) * p1^e1 * p2^e2 * p3^e3 * p4^e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
              (le_trans hp1g (Nat.le_self_pow (by omega) p1)))
              (le_trans hp2g (Nat.le_self_pow (by omega) p2)))
              (le_trans hp3g (Nat.le_self_pow (by omega) p3)))
              (le_trans hp4g (Nat.le_self_pow (by omega) p4))
      have hlt' : 160425 * M * p5^e5' < 10^21 := by rwa [heq_n]
      have hbig : (p5 + 2) * 23 ≤ 149079 * M := by
        have h1 : 160425 * (6319667) * p5 < 10^21 :=
          lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) p5)) hlt'
        have hp5_ub : p5 < 987356151 := by
          by_contra hc; push Not at hc
          have : 160425 * (6319667) * 987356151 < 10^21 :=
            lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) h1
          norm_num at this
        have hS_lo : 942129636693 ≤ 149079 * M :=
          le_trans (by norm_num) (Nat.mul_le_mul_left 149079 hMge)
        calc (p5 + 2) * 23 ≤ (987356151 + 2) * 23 := Nat.mul_le_mul_right 23 (by omega)
          _ ≤ 942129636693 := by norm_num
          _ ≤ 149079 * M := hS_lo
      have hW_bd : bounded 242236 M := by
        have hpr_ub : p4 < 242236 := by
          by_contra hc; push Not at hc
          have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 31^(e31-1) :=
            Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
          have hm : 43 * 47 * 53 * 242236 ≤ M := by
            rw [hMdef]
            calc 43 * 47 * 53 * 242236 = 1 * 43 * 47 * 53 * 242236 := by ring
              _ ≤ (5^(e5-2) * 23^(e23-1) * 31^(e31-1)) * p1^e1 * p2^e2 * p3^e3 * p4^e4 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
                  (le_trans hp1g (Nat.le_self_pow (by omega) p1)))
                  (le_trans hp2g (Nat.le_self_pow (by omega) p2)))
                  (le_trans hp3g (Nat.le_self_pow (by omega) p3)))
                  (le_trans hc (Nat.le_self_pow (by omega) p4))
          have hbad : 160425 * (43 * 47 * 53 * 242236) * (242236 + 2) < 10^21 :=
            lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
              (le_trans (by omega) (Nat.le_self_pow (by omega) p5))) hlt'
          norm_num at hbad
        rw [hMdef]
        exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
          (bound_pwr (by norm_num) (by omega) _) (bound_pwr (by norm_num) (by omega) _))
          (bound_pwr (by norm_num) (by omega) _)) (bound_pwr P1 (by omega) _))
          (bound_pwr P2 (by omega) _)) (bound_pwr P3 (by omega) _)) (bound_pwr P4 (by omega) _)
      have hcop5 : Nat.Coprime (160425 * M) p5 := by
        have cp : ∀ q, q.Prime → q < p5 → Nat.Coprime q p5 := fun q hq hqlt =>
          (Nat.coprime_primes hq P5).mpr (by omega)
        rw [hMdef, show (160425 : ℕ) = 3^2 * 5^2 * 23 * 31 by norm_num]
        exact Nat.Coprime.mul_left
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            ((cp 3 (by norm_num) (by omega)).pow_left 2) ((cp 5 (by norm_num) (by omega)).pow_left 2))
            (cp 23 (by norm_num) (by omega))) (cp 31 (by norm_num) (by omega)))
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            (Nat.Coprime.mul_left (Nat.Coprime.mul_left
              ((cp 5 (by norm_num) (by omega)).pow_left _) ((cp 23 (by norm_num) (by omega)).pow_left _))
              ((cp 31 (by norm_num) (by omega)).pow_left _)) ((cp p1 P1 (by omega)).pow_left _))
              ((cp p2 P2 (by omega)).pow_left _)) ((cp p3 P3 (by omega)).pow_left _))
            ((cp p4 P4 (by omega)).pow_left _))
      have hoddM : Odd (160425 * M) := by
        rw [hMdef]
        exact odd_pow_mul (by decide : Odd 160425)
          (odd_pow_mul (odd_pow_mul (odd_pow_mul (odd_pow_mul (odd_pow_mul (odd_pow_mul
            ((by decide : Odd 5).pow) ((by decide : Odd 23).pow))
            ((by decide : Odd 31).pow))
            ((Nat.Prime.odd_of_ne_two P1 (by omega)).pow))
            ((Nat.Prime.odd_of_ne_two P2 (by omega)).pow))
            ((Nat.Prime.odd_of_ne_two P3 (by omega)).pow))
            ((Nat.Prime.odd_of_ne_two P4 (by omega)).pow))
      have hsmall : ∀ E : ℕ, 0 < E → E < 23 → 2 * (160425 * M * p5^e5') + E = sig (160425 * M * p5^e5') →
          sig (160425 * M) < 2 * (160425 * M) → hits start0 E := by
        intro E hE0 hE1 heq _
        by_contra hnh
        have hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 := by
          by_contra hc; exact hnh (small_hits0 E hE0 hE1 hc)
        have heq_fac : 9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5') = 160425 * M * p5^e5' := by
          rw [heq_n]; ring
        have hcop_R : Nat.Coprime (9 * 5^e5 * 23^e23 * 31^e31) (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5') := by
          have cp : ∀ q, q.Prime → q < 43 → Nat.Coprime q (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5') := fun q hq hqlt =>
            Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
              (((Nat.coprime_primes hq P1).mpr (by omega)).pow_right _)
              (((Nat.coprime_primes hq P2).mpr (by omega)).pow_right _))
              (((Nat.coprime_primes hq P3).mpr (by omega)).pow_right _))
              (((Nat.coprime_primes hq P4).mpr (by omega)).pow_right _))
              (((Nat.coprime_primes hq P5).mpr (by omega)).pow_right _)
          exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            (by simpa using (cp 3 (by norm_num) (by omega)).pow_left 2)
            ((cp 5 (by norm_num) (by omega)).pow_left e5))
            ((cp 23 (by norm_num) (by omega)).pow_left e23))
            ((cp 31 (by norm_num) (by omega)).pow_left e31)
        have hR4 : Rest 4 43 (p1^e1 * (p2^e2 * (p3^e3 * (p4^e4 * p5^e5')))) :=
          rest_succ P1 hp1g e1pos (rest_succ P2 (by omega) e2pos
            (rest_succ P3 (by omega) e3pos (rest_succ P4 (by omega) e4pos (rest_zero P5 (by omega) e5pos))))
        have hcop_R' : Nat.Coprime (9 * 5^e5 * 23^e23 * 31^e31) (p1^e1 * (p2^e2 * (p3^e3 * (p4^e4 * p5^e5')))) := by
          rwa [show p1^e1 * (p2^e2 * (p3^e3 * (p4^e4 * p5^e5'))) = p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' by ring]
        have hlt_f : 9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * (p2^e2 * (p3^e3 * (p4^e4 * p5^e5')))) < 10^21 := by
          rw [show p1^e1 * (p2^e2 * (p3^e3 * (p4^e4 * p5^e5'))) = p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' by ring, heq_fac]; exact hlt'
        have hdef_f : ∀ d ∈ (9 * 5^e5 * 23^e23 * 31^e31 * (p1^e1 * (p2^e2 * (p3^e3 * (p4^e4 * p5^e5'))))).properDivisors, sig d < 2*d := by
          intro d hd; apply deficient_sig; apply hdef' d
          rw [show p1^e1 * (p2^e2 * (p3^e3 * (p4^e4 * p5^e5'))) = p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' by ring, heq_fac] at hd; exact hd
        have hRge_p : 385499687 ≤ p1^e1 * (p2^e2 * (p3^e3 * (p4^e4 * p5^e5'))) := by
          rw [show (385499687 : ℕ) = 43 * (47 * (53 * (59 * 61))) by norm_num]
          exact Nat.mul_le_mul (le_trans hp1g (Nat.le_self_pow (Nat.ne_of_gt e1pos) p1))
            (Nat.mul_le_mul (le_trans hp2g (Nat.le_self_pow (Nat.ne_of_gt e2pos) p2))
              (Nat.mul_le_mul (le_trans hp3g (Nat.le_self_pow (Nat.ne_of_gt e3pos) p3))
                (Nat.mul_le_mul (le_trans hp4g (Nat.le_self_pow (Nat.ne_of_gt e4pos) p4))
                  (le_trans hp5g (Nat.le_self_pow (Nat.ne_of_gt e5pos) p5)))))
        rcases hE with rfl | rfl | rfl | rfl
        · exact excl_even_H3 h5e h23e h31e hR4 hRge_p (Or.inl rfl) hcop_R' hlt_f
            (by rw [show p1^e1 * (p2^e2 * (p3^e3 * (p4^e4 * p5^e5'))) = p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' by ring, heq_fac]; exact heq) hdef_f
        · exact odd_exp_contra P1 P2 P3 P4 P5 hp1g hp2g hp3g hp4g hp5g h5e h23e h31e e1pos e2pos e3pos e4pos e5pos
            (by rwa [heq_fac]) ⟨160425 * M * p5^e5' + 3, by rw [heq_fac, ← heq]; omega⟩
            (sig_full_eq e5 e23 e31 p1 p2 p3 p4 p5 e1 e2 e3 e4 e5' P1 P2 P3 P4 P5 (by omega) (by omega) (by omega) (by omega) hcop_R)
        · exact odd_exp_contra P1 P2 P3 P4 P5 hp1g hp2g hp3g hp4g hp5g h5e h23e h31e e1pos e2pos e3pos e4pos e5pos
            (by rwa [heq_fac]) ⟨160425 * M * p5^e5' + 5, by rw [heq_fac, ← heq]; omega⟩
            (sig_full_eq e5 e23 e31 p1 p2 p3 p4 p5 e1 e2 e3 e4 e5' P1 P2 P3 P4 P5 (by omega) (by omega) (by omega) (by omega) hcop_R)
        · exact excl_even_H3 h5e h23e h31e hR4 hRge_p (Or.inr rfl) hcop_R' hlt_f
            (by rw [show p1^e1 * (p2^e2 * (p3^e3 * (p4^e4 * p5^e5'))) = p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' by ring, heq_fac]; exact heq) hdef_f
      exact concludeTopGen (B:=160425) (K:=25) (L:=23) (S:=149079) (M:=M) (s:=p5) (h:=e5')
        P5 hcop5 e5pos (by omega) hMpos hoddM (by omega)
        (by rw [sig_B]) (by norm_num) (by norm_num) hbig
        (fun z hinit hcl => by
          set M0 := 5^(e5-2) * 23^(e23-1) * 31^(e31-1) with hM0def
          set r := p2^e2 * p3^e3 * p4^e4 with hrdef
          have hM_eq : M = M0 * p1^e1 * r := by rw [hMdef, hM0def, hrdef]; ring
          have hM0pos : 0 < M0 := by
            rw [hM0def]
            exact Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
          have hrpos : 0 < r := by
            rw [hrdef]
            exact Nat.mul_pos (Nat.mul_pos (pow_pos P2.pos _) (pow_pos P3.pos _)) (pow_pos P4.pos _)
          have hp1_ub : p1 < 5750 := by
            by_contra hc; push Not at hc
            have hbad : 160425 * 5750^5 < 10^21 := by
              have h1 : 5750^5 ≤ M * p5^e5' := by
                rw [hMdef]
                have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 31^(e31-1) :=
                  Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
                have g1 : 5750 ≤ p1^e1 := le_trans hc (Nat.le_self_pow (by omega) p1)
                have g2 : 5750 ≤ p2^e2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
                have g3 : 5750 ≤ p3^e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
                have g4 : 5750 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
                have g5 : 5750 ≤ p5^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
                calc 5750^5 = 1 * 5750 * 5750 * 5750 * 5750 * 5750 := by ring
                  _ ≤ (5^(e5-2) * 23^(e23-1) * 31^(e31-1)) * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' :=
                    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1 g1) g2) g3) g4) g5
              calc 160425 * 5750^5 ≤ 160425 * (M * p5^e5') := Nat.mul_le_mul_left _ h1
                _ = 160425 * M * p5^e5' := by ring
                _ < 10^21 := hlt'
            norm_num at hbad
          have hp4_ub : p4 < 242236 := by
            by_contra hc; push Not at hc
            have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 31^(e31-1) :=
              Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
            have hm : 43 * 47 * 53 * 242236 ≤ M := by
              rw [hMdef]
              calc 43 * 47 * 53 * 242236 = 1 * 43 * 47 * 53 * 242236 := by ring
                _ ≤ (5^(e5-2) * 23^(e23-1) * 31^(e31-1)) * p1^e1 * p2^e2 * p3^e3 * p4^e4 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
                    (le_trans hp1g (Nat.le_self_pow (by omega) p1)))
                    (le_trans hp2g (Nat.le_self_pow (by omega) p2)))
                    (le_trans hp3g (Nat.le_self_pow (by omega) p3)))
                    (le_trans hc (Nat.le_self_pow (by omega) p4))
            have hbad : 160425 * (43 * 47 * 53 * 242236) * (242236 + 2) < 10^21 :=
              lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
                (le_trans (by omega) (Nat.le_self_pow (by omega) p5))) hlt'
            norm_num at hbad
          have hp2_ub : p2 ≤ 29806 := by
            by_contra hc; push Not at hc
            have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 31^(e31-1) :=
              Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
            have hm : 43 * 29806^3 ≤ M := by
              rw [hMdef]
              calc 43 * 29806^3 = 1 * 43 * 29806 * 29806 * 29806 := by ring
                _ ≤ (5^(e5-2) * 23^(e23-1) * 31^(e31-1)) * p1^e1 * p2^e2 * p3^e3 * p4^e4 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
                    (le_trans hp1g (Nat.le_self_pow (by omega) p1)))
                    (le_trans (by omega) (Nat.le_self_pow (by omega) p2)))
                    (le_trans (by omega) (Nat.le_self_pow (by omega) p3)))
                    (le_trans (by omega) (Nat.le_self_pow (by omega) p4))
            have hbad : 160425 * (43 * 29806^3) * 29806 < 10^21 :=
              lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
                (le_trans (by omega) (Nat.le_self_pow (by omega) p5))) hlt'
            norm_num at hbad
          have hp3_ub : p3 ≤ 29806 := by
            by_contra hc; push Not at hc
            have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 31^(e31-1) :=
              Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
            have hm : 43 * 47 * 29806^2 ≤ M := by
              rw [hMdef]
              calc 43 * 47 * 29806^2 = 1 * 43 * 47 * 29806 * 29806 := by ring
                _ ≤ (5^(e5-2) * 23^(e23-1) * 31^(e31-1)) * p1^e1 * p2^e2 * p3^e3 * p4^e4 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
                    (le_trans hp1g (Nat.le_self_pow (by omega) p1)))
                    (le_trans hp2g (Nat.le_self_pow (by omega) p2)))
                    (le_trans (by omega) (Nat.le_self_pow (by omega) p3)))
                    (le_trans (by omega) (Nat.le_self_pow (by omega) p4))
            have hbad : 160425 * (43 * 47 * 29806^2) * 29806 < 10^21 :=
              lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
                (le_trans (by omega) (Nat.le_self_pow (by omega) p5))) hlt'
            norm_num at hbad
          have hW0 : bounded 5750 (M0 * p1^e1) := by
            rw [hM0def]
            exact bound_prod (bound_prod (bound_prod
              (bound_pwr (by norm_num) (by omega) _) (bound_pwr (by norm_num) (by omega) _))
              (bound_pwr (by norm_num) (by omega) _)) (bound_pwr P1 (by omega) _)
          have hcl0 : ∀ x, x ∣ 160425 * (M0 * p1^e1) → x < 160425 * (M0 * p1^e1) → x + 2 * 23 ≤ wt z → x ∈ z :=
            fun x hx hxl hb => hcl x (dvd_trans hx (by rw [hM_eq]; exact Nat.mul_dvd_mul_left 160425 (dvd_mul_right (M0 * p1^e1) r)))
              (lt_of_lt_of_le hxl (by rw [hM_eq]; exact Nat.mul_le_mul_left 160425 (Nat.le_mul_of_pos_right _ hrpos))) hb
          have hwt0 : 149079 * (M0 * p1^e1) ≤ wt z :=
            extendChain hcl0 hinit (by norm_num) [1,3,5,9,15,23,25,31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475] chain_B_ok hW0 (Nat.mul_pos hM0pos (pow_pos P1.pos e1))
          have hsub0 : ∀ w, w ∣ 160425 → w < 160425 → (M0 * p1^e1) * w ∈ z := fun w hw hwlt =>
            hcl ((M0 * p1^e1) * w)
              (by rw [hM_eq, mul_comm 160425 _]; exact Nat.mul_dvd_mul (dvd_mul_right _ r) hw)
              (by
                calc (M0 * p1^e1) * w < (M0 * p1^e1) * 160425 := Nat.mul_lt_mul_of_pos_left hwlt (Nat.mul_pos hM0pos (pow_pos P1.pos e1))
                  _ ≤ M * 160425 := Nat.mul_le_mul_right 160425 (by rw [hM_eq]; exact Nat.le_mul_of_pos_right _ hrpos)
                  _ = 160425 * M := mul_comm M 160425)
              (by
                have h1 : (M0 * p1^e1) * w + 2 * 23 ≤ (M0 * p1^e1) * (w + 2 * 23) := by
                  rw [mul_add]
                  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left (2 * 23) (Nat.mul_pos hM0pos (pow_pos P1.pos e1))) _
                have h2 : w ≤ 53475 := by
                  have := dvd_B_mem hw
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
                  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
                have h3 : (M0 * p1^e1) * (w + 2 * 23) ≤ 149079 * (M0 * p1^e1) := by
                  rw [mul_comm 149079]; exact Nat.mul_le_mul_left _ (by omega)
                exact le_trans h1 (le_trans h3 hwt0))
          have hcop_B : ∀ p, p.Prime → 43 ≤ p → Nat.Coprime 160425 p := fun p hp h43 => by
            rw [show (160425 : ℕ) = 3^2 * 5^2 * 23 * 31 by norm_num]
            exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
              (((Nat.coprime_primes (by norm_num) hp).mpr (by omega)).pow_left 2)
              (((Nat.coprime_primes (by norm_num) hp).mpr (by omega)).pow_left 2))
              ((Nat.coprime_primes (by norm_num) hp).mpr (by omega)))
              ((Nat.coprime_primes (by norm_num) hp).mpr (by omega))
          have step_small : ∀ u p, 0 < u → p.Prime → 43 ≤ p → u * p ∣ M → p ≤ 29806 →
              u * 149079 ≤ wt z → (∀ w, w ∣ 160425 → w < 160425 → u * w ∈ z) →
              (∀ w, w ∣ 160425 → w < 160425 → u * p * w ∈ z) ∧ (u * p) * 149079 ≤ wt z := by
            intro u p hu hp h43 hupd hp_le hwt_u hsub_u
            have hall := B_proper_step hMpos hu hp hupd (hcop_B p hp h43) (by norm_num) hwt_u hsub_u hcl
              (by
                have h1 : u * p + 2 * 23 ≤ u * (p + 2 * 23) := by
                  rw [mul_add]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left (2 * 23) hu) _
                exact le_trans h1 (le_trans (Nat.mul_le_mul_left u (by omega : p + 2 * 23 ≤ 149079)) hwt_u))
              (fun _ => by
                have h1 : u * p * 3 + 2 * 23 ≤ u * (3 * p + 2 * 23) := by
                  have := Nat.le_mul_of_pos_left (2 * 23) hu; linarith
                exact le_trans h1 (le_trans (Nat.mul_le_mul_left u (by omega : 3 * p + 2 * 23 ≤ 149079)) hwt_u))
              (fun _ _ => by
                have h1 : u * p * 5 + 2 * 23 ≤ u * (5 * p + 2 * 23) := by
                  have := Nat.le_mul_of_pos_left (2 * 23) hu; linarith
                exact le_trans h1 (le_trans (Nat.mul_le_mul_left u (by omega : 5 * p + 2 * 23 ≤ 149079)) hwt_u))
            refine ⟨hall, ?_⟩
            have himg : ((160425 : ℕ).properDivisors.image (u * p * ·)) ⊆ z := by
              intro y hy; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
              rw [Nat.mem_properDivisors] at hw; exact hall w hw.1 hw.2
            calc (u * p) * 149079 = (u * p) * ∑ w ∈ (160425 : ℕ).properDivisors, w := by rw [sum_proper_B]
              _ = ∑ y ∈ ((160425 : ℕ).properDivisors.image (u * p * ·)), y := by
                  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu hp.pos) h), ← Finset.mul_sum]
              _ ≤ wt z := Finset.sum_le_sum_of_subset himg
          have step_pow_small : ∀ u p k, 0 < u → p.Prime → 43 ≤ p → u * p^k ∣ M → p ≤ 29806 →
              u * 149079 ≤ wt z → (∀ w, w ∣ 160425 → w < 160425 → u * w ∈ z) →
              (∀ w, w ∣ 160425 → w < 160425 → (u * p^k) * w ∈ z) ∧ (u * p^k) * 149079 ≤ wt z := by
            intro u p k hu hp h43 hupd hp_le hwt_u hsub_u
            induction k with
            | zero => simpa using And.intro hsub_u hwt_u
            | succ k ih =>
              obtain ⟨hsub_k, hwt_k⟩ := ih (dvd_trans (Nat.mul_dvd_mul_left u (Nat.pow_dvd_pow p (Nat.le_succ k))) hupd)
              have := step_small (u * p^k) p (Nat.mul_pos hu (pow_pos hp.pos k)) hp h43
                (by rwa [show u * p^k * p = u * p^(k+1) by rw [pow_succ]; ring]) hp_le hwt_k hsub_k
              rwa [show u * p^k * p = u * p^(k+1) by rw [pow_succ]; ring] at this
          obtain ⟨hsub_2, hwt_2⟩ := step_pow_small (M0 * p1^e1) p2 e2 (Nat.mul_pos hM0pos (pow_pos P1.pos e1)) P2 (by omega)
            (by rw [hM_eq, hrdef]; exact ⟨p3^e3 * p4^e4, by ring⟩) hp2_ub (by rwa [mul_comm 149079] at hwt0) hsub0
          obtain ⟨hsub_3, hwt_3⟩ := step_pow_small (M0 * p1^e1 * p2^e2) p3 e3
            (Nat.mul_pos (Nat.mul_pos hM0pos (pow_pos P1.pos e1)) (pow_pos P2.pos e2)) P3 (by omega)
            (by rw [hM_eq, hrdef]; exact ⟨p4^e4, by ring⟩) hp3_ub hwt_2 hsub_2
          by_cases hp4_small : p4 ≤ 29806
          · obtain ⟨_, hwt_4⟩ := step_pow_small (M0 * p1^e1 * p2^e2 * p3^e3) p4 e4
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM0pos (pow_pos P1.pos e1)) (pow_pos P2.pos e2)) (pow_pos P3.pos e3)) P4 (by omega)
              (by rw [hM_eq, hrdef]; exact dvd_of_eq (by ring)) hp4_small hwt_3 hsub_3
            have : M0 * p1^e1 * p2^e2 * p3^e3 * p4^e4 = M := by rw [hM_eq, hrdef]; ring
            rwa [this, mul_comm] at hwt_4
          · -- p4 > 29806 => e4 = 1 and p1 ≤ 189! Use add_ds16!
            have he4_1 : e4 = 1 := by
              by_contra hc; have he4_2 : 2 ≤ e4 := by omega
              have hm : 43 * 47 * 53 * 29806^2 ≤ M := by
                rw [hMdef]
                have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 31^(e31-1) :=
                  Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
                calc 43 * 47 * 53 * 29806^2 = 1 * 43 * 47 * 53 * 29806^2 := by ring
                  _ ≤ (5^(e5-2) * 23^(e23-1) * 31^(e31-1)) * p1^e1 * p2^e2 * p3^e3 * p4^e4 :=
                    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
                      (le_trans hp1g (Nat.le_self_pow (by omega) p1)))
                      (le_trans hp2g (Nat.le_self_pow (by omega) p2)))
                      (le_trans hp3g (Nat.le_self_pow (by omega) p3)))
                      (le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right P4.pos he4_2))
              have hbad : 160425 * (43 * 47 * 53 * 29806^2) * 29806 < 10^21 :=
                lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
                  (le_trans (by omega) (Nat.le_self_pow (by omega) p5))) hlt'
              norm_num at hbad
            have hp1_189 : p1 ≤ 191 := by
              by_contra hc; push Not at hc
              have hm : 192^3 * 29806 ≤ M := by
                rw [hMdef]
                have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 31^(e31-1) :=
                  Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
                calc 192^3 * 29806 = 1 * 192 * 192 * 192 * 29806 := by ring
                  _ ≤ (5^(e5-2) * 23^(e23-1) * 31^(e31-1)) * p1^e1 * p2^e2 * p3^e3 * p4^e4 :=
                    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
                      (le_trans (by omega) (Nat.le_self_pow (by omega) p1)))
                      (le_trans (by omega) (Nat.le_self_pow (by omega) p2)))
                      (le_trans (by omega) (Nat.le_self_pow (by omega) p3)))
                      (le_trans (by omega) (Nat.le_self_pow (by omega) p4))
              have hbad : 160425 * (192^3 * 29806) * 29806 < 10^21 :=
                lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
                  (le_trans (by omega) (Nat.le_self_pow (by omega) p5))) hlt'
              norm_num at hbad
            set u := M0 * p1^e1 * p2^e2 * p3^e3 with hudef
            set u' := M0 * p1^(e1-1) * p2^e2 * p3^e3 with hu'def
            have hu_eq : u = p1 * u' := by
              rw [hudef, hu'def]
              have : p1 * p1^(e1-1) = p1^e1 := by
                obtain ⟨k, hk⟩ : ∃ k, e1 = k + 1 := ⟨e1 - 1, by omega⟩
                rw [hk, Nat.add_sub_cancel, pow_succ']
              calc M0 * p1^e1 * p2^e2 * p3^e3 = M0 * (p1 * p1^(e1-1)) * p2^e2 * p3^e3 := by rw [this]
                _ = p1 * (M0 * p1^(e1-1) * p2^e2 * p3^e3) := by ring
            have hu_pos : 0 < u := by
              rw [hudef]
              exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM0pos (pow_pos P1.pos e1)) (pow_pos P2.pos e2)) (pow_pos P3.pos e3)
            have hu'_pos : 0 < u' := by
              rw [hu'def]
              exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM0pos (pow_pos P1.pos _)) (pow_pos P2.pos e2)) (pow_pos P3.pos e3)
            have hM_up : u * p4 = M := by
              rw [hudef, hM_eq, hrdef, he4_1, pow_one]; ring
            have h5_bd : 5 * (u * p4) + 2 * 23 ≤ wt z := by
              rw [hu_eq] at hwt_3 ⊢
              exact add_ds16 hMpos P4 hu'_pos hp1g hp1_189 (le_of_lt hp4_ub)
                (by rw [← hu_eq, hM_up]) hwt_3 hcl
            have hall4 := B_proper_step hMpos hu_pos P4 (by rw [hM_up]) (hcop_B p4 P4 (by omega)) (by norm_num) hwt_3 hsub_3 hcl
              (by omega) (fun _ => by omega) (fun _ _ => by omega)
            have himg : ((160425 : ℕ).properDivisors.image (M * ·)) ⊆ z := by
              intro y hy; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
              rw [Nat.mem_properDivisors] at hw
              rw [← hM_up]; exact hall4 w hw.1 hw.2
            calc 149079 * M = M * ∑ w ∈ (160425 : ℕ).properDivisors, w := by rw [sum_proper_B, mul_comm]
              _ = ∑ y ∈ ((160425 : ℕ).properDivisors.image (M * ·)), y := by
                  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hMpos h), ← Finset.mul_sum]
              _ ≤ wt z := Finset.sum_le_sum_of_subset himg)
        start0
        (by intro d hd; simp only [start0, Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, by norm_num⟩)
        init0 (by decide) hsmall (by rwa [heq_n]) hdef'

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1.H3 := close_H3
