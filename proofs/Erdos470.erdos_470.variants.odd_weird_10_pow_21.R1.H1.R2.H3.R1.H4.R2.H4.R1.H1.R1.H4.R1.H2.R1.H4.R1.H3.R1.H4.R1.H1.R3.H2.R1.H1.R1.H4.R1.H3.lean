import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTopGen/srchG framework for 3^2 * 5^a * 23^b * 29^2 * p3^c * 4 primes (depth-15 R3.H2.R1.H1.R1.H4.R1.H3).
-- Both branches (p3=47, next=49 and p3=61, next=63) share start0={1,3,5,9,15,23,25}, L=23, K=25.
-- concludeTopGen applies directly (no concludeTopD needed) since (s+2)*23 <= S*M holds for all M >= minR3.
-- Missing E in [1,22] are {2,7,11,22}: E in {7,11} die by parity (min_n >= 3.6e25 > 10^21); E in {2,22} die via split srchG decide +kernel lemmas.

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

private def okm (p3 x : ℕ) : Bool :=
  x % 3 != 0 && x % 5 != 0 && x % 23 != 0 && x % 29 != 0 && x % p3 != 0

private lemma okm_true {p3 x N E sR : ℕ}
    (d3 : 3 ∣ N) (d5 : 5 ∣ N) (d23 : 23 ∣ N) (d29 : 29 ∣ N) (dp3 : p3 ∣ N)
    (hp3 : p3 = 47 ∨ p3 = 61)
    (eq : x * sR = 2*N + E) (hE : E = 2 ∨ E = 22) : okm p3 x = true := by
  have nd_of : ∀ {q : ℕ}, q ∣ N → ¬ q ∣ E → x % q ≠ 0 := fun hd hnd h =>
    hnd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hd 2)).mp (eq ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) sR))
  have nd3 : x % 3 ≠ 0 := nd_of d3 (by rcases hE with rfl | rfl <;> decide)
  have nd5 : x % 5 ≠ 0 := nd_of d5 (by rcases hE with rfl | rfl <;> decide)
  have nd23 : x % 23 ≠ 0 := nd_of d23 (by rcases hE with rfl | rfl <;> decide)
  have nd29 : x % 29 ≠ 0 := nd_of d29 (by rcases hE with rfl | rfl <;> decide)
  have ndp3 : x % p3 ≠ 0 := nd_of dp3 (by rcases hp3 with rfl | rfl <;> rcases hE with rfl | rfl <;> decide)
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨nd3, nd5⟩, nd23⟩, nd29⟩, ndp3⟩

private def PL : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
private lemma cop_PRM {p : ℕ} (hp : p.Prime) (h : 49 ≤ p) :
    Nat.gcd p 102481630431415235 = 1 := by
  have hd : PL.prod = 102481630431415235 := by decide
  rw [← hd]
  have h1 : ∀ q ∈ PL, q.Prime := by decide
  have h2 : ∀ q ∈ PL, q < p := fun q hq => lt_of_le_of_lt (by
    have : ∀ x ∈ PL, x ≤ 47 := by decide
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

private def pL (Bd c sc j p3 : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => if decide (cap ≤ p) || decide (sc*p^(j+2) ≤ 2*c*(p-1)^(j+2)) || decide (Bd ≤ c*p^(j+2))
      then true
      else (Nat.gcd p 102481630431415235 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !okm p3 sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL Bd c sc j p3 k cap f (p+6)

private def Concl (Bd c sc j p3 : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 49 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 102481630431415235 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!okm p3 (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (Bd c sc j p3 : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl Bd c sc j p3 k p

private lemma pL_sound {Bd c sc j p3 cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL Bd c sc j p3 k cap f y = true → 49 ≤ y → Cover Bd c sc j p3 k cap y := by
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

private lemma use_concl {Bd c sc j p3 p e R' E : ℕ} {k : ℕ → ℕ → ℕ → Bool}
    (pP : p.Prime) (hp49 : 49 ≤ p) (he : 0 < e) (hR' : Rest j (p+2) R')
    (d3 : 3 ∣ c) (d5 : 5 ∣ c) (d23 : 23 ∣ c) (d29 : 29 ∣ c) (dp3 : p3 ∣ c)
    (hp3 : p3 = 47 ∨ p3 = 61)
    (top : c * (p^e * R') < Bd)
    (eq : sc * sig (p^e * R') = 2*(c * (p^e * R')) + E)
    (hE : E = 2 ∨ E = 22)
    (hconcl : Concl Bd c sc j p3 k p)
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
  · exact hg (cop_PRM pP hp49)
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
    have hokm : okm p3 (sc * geo p (1+i)) = true :=
      okm_true (dvd_mul_right _ _ |> dvd_trans d3)
        (dvd_mul_right _ _ |> dvd_trans d5)
        (dvd_mul_right _ _ |> dvd_trans d23)
        (dvd_mul_right _ _ |> dvd_trans d29)
        (dvd_mul_right _ _ |> dvd_trans dp3)
        hp3 heq' hE
    rcases hh with hbad | hgood
    · rw [hokm] at hbad; cases hbad
    · exact hk (c * p^(1+i)) (sc * geo p (1+i)) rfl rfl hgood
        (by rw [mul_assoc]; exact top)
        (by calc sc * geo p (1+i) * sig R' = 2 * (c * (p^(1+i) * R')) + E := heq'
              _ = 2 * (c * p^(1+i) * R') + E := by ring)

private def st (r p0 c sc : ℕ) : ℕ :=
  let m := max p0 (sc / (2*c - sc) + 1)
  m + (r + 6 - m % 6) % 6

private def srchG (Bd p3 E : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, c, sc, p0 => decide (2*c ≤ sc) || chkE Bd c sc p0 E
  | j+1, c, sc, p0 => decide (2*c ≤ sc) ||
      (pL Bd c sc j p3 (srchG Bd p3 E j) Bd 5000 (st 1 p0 c sc) &&
       pL Bd c sc j p3 (srchG Bd p3 E j) Bd 5000 (st 5 p0 c sc))

private lemma mod6_of_prime {p : ℕ} (pP : p.Prime) (hp : 49 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) pP).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3 : p % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pP).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  omega

private lemma st_ge (r p0 c sc : ℕ) (h1 : 49 ≤ p0) : 49 ≤ st r p0 c sc ∧ p0 ≤ st r p0 c sc := by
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

private lemma srchG_sound {Bd p3 E : ℕ} (hp3 : p3 = 47 ∨ p3 = 61) (hE : E = 2 ∨ E = 22) :
    ∀ j c sc p0 R, 49 ≤ p0 → E < sc → Rest j p0 R →
      3 ∣ c → 5 ∣ c → 23 ∣ c → 29 ∣ c → p3 ∣ c →
      Nat.Coprime c R → sig c = sc → c * R < Bd →
      2*(c * R) + E = sc * sig R →
      (∀ d ∈ (c * R).properDivisors, sig d < 2*d) →
      srchG Bd p3 E j c sc p0 = true → False := by
  intro j
  induction j with
  | zero =>
    intro c sc p0 R hp0 hElt hR _ _ _ _ _ hcop hsc top eq hdef hsr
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
    intro c sc p0 R hp0 hElt hR d3 d5 d23 d29 dp3 hcop hsc top eq hdef hsr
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
      have hconcl : Concl Bd c sc j p3 (srchG Bd p3 E j) p := by
        rcases hmod with hm | hm
        · have hcv := pL_sound 5000 (st 1 p0 c sc) h1 (st_ge 1 p0 c sc hp0).1
          exact hcv p (st_le_of_def (Or.inl rfl) hp hm he hc_def (by linarith)) hp_lt_bd (by rw [hm, st_mod 1 p0 c sc (Or.inl rfl)])
        · have hcv := pL_sound 5000 (st 5 p0 c sc) h5 (st_ge 5 p0 c sc hp0).1
          exact hcv p (st_le_of_def (Or.inr rfl) hp hm he hc_def (by linarith)) hp_lt_bd (by rw [hm, st_mod 5 p0 c sc (Or.inr rfl)])
      exact use_concl pP (by omega) he hR' d3 d5 d23 d29 dp3 hp3 top eq.symm hE hconcl hR_sig
        (fun c' sc' hc' hsc' hkk htop' heq' =>
          ih c' sc' (p+2) R' (by omega)
            (by rw [hsc']; exact lt_of_lt_of_le hElt (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (pow_pos pP.pos e) (pow_le_geo p e))))
            hR'
            (hc' ▸ dvd_mul_right _ _ |> dvd_trans d3)
            (hc' ▸ dvd_mul_right _ _ |> dvd_trans d5)
            (hc' ▸ dvd_mul_right _ _ |> dvd_trans d23)
            (hc' ▸ dvd_mul_right _ _ |> dvd_trans d29)
            (hc' ▸ dvd_mul_right _ _ |> dvd_trans dp3)
            (hc' ▸ hcop_R')
            (by rw [hc', hsc', sig_mul hcop_pe, sig_pow_geo pP, hsc])
            htop' heq'.symm
            (fun d hd => hdef d (by
              rw [hc', mul_assoc] at hd; exact hd))
            hkk)

-- ===================== BRANCH A: B47 = 3^2 * 5^2 * 23 * 29^2 * 47 =====================

private lemma sig_B47 : sig 204552225 = 404366976 := by
  have c1 : Nat.Coprime (3^2) (5^2) := by decide
  have c2 : Nat.Coprime (3^2 * 5^2) 23 := by decide
  have c3 : Nat.Coprime (3^2 * 5^2 * 23) (29^2) := by decide
  have c4 : Nat.Coprime (3^2 * 5^2 * 23 * 29^2) 47 := by decide
  rw [show (204552225 : ℕ) = 3^2 * 5^2 * 23 * 29^2 * 47 by norm_num,
      sig_mul c4, sig_mul c3, sig_mul c2, sig_mul c1,
      sig_pow_geo (by decide : Nat.Prime 3), sig_pow_geo (by decide : Nat.Prime 5),
      sig_prime (by decide : Nat.Prime 23), sig_pow_geo (by decide : Nat.Prime 29),
      sig_prime (by decide : Nat.Prime 47)]
  decide

private lemma chain_B47_ok_c0 : testChainStep 204552225 25 23 0 0 [1,3,5,9,15,23,25,29,45,47,69,75,87,115,141,145,207,225,235,261,345,423,435,575,667,705,725,841,1035,1081,1175,1305,1363,1725,2001,2115] = some (2115, 18278) := by decide +kernel
private lemma chain_B47_ok_c1 : testChainStep 204552225 25 23 2115 18278 [2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047] = some (94047, 883826) := by decide +kernel
private lemma chain_B47_ok_c2 : testChain 204552225 25 23 199814751 94047 883826 [96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075] = true := by decide +kernel

private lemma chain_B47_ok : testChain 204552225 25 23 199814751 0 0 [1,3,5,9,15,23,25,29,45,47,69,75,87,115,141,145,207,225,235,261,345,423,435,575,667,705,725,841,1035,1081,1175,1305,1363,1725,2001,2115,2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047,96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075] = true := by
  have h0 : testChain 204552225 25 23 199814751 0 0 ([1,3,5,9,15,23,25,29,45,47,69,75,87,115,141,145,207,225,235,261,345,423,435,575,667,705,725,841,1035,1081,1175,1305,1363,1725,2001,2115] ++ [2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047,96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075]) = _ := rfl
  rw [show [1,3,5,9,15,23,25,29,45,47,69,75,87,115,141,145,207,225,235,261,345,423,435,575,667,705,725,841,1035,1081,1175,1305,1363,1725,2001,2115,2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047,96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075] = [1,3,5,9,15,23,25,29,45,47,69,75,87,115,141,145,207,225,235,261,345,423,435,575,667,705,725,841,1035,1081,1175,1305,1363,1725,2001,2115] ++ [2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047,96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075] from rfl]
  rw [testChain_append chain_B47_ok_c0]
  have h1 : testChain 204552225 25 23 199814751 2115 18278 ([2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047] ++ [96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075]) = _ := rfl
  rw [show [2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047,96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075] = [2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047] ++ [96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075] from rfl]
  rw [testChain_append chain_B47_ok_c1]
  exact chain_B47_ok_c2


private lemma b47_2_2_2_E2 : srchG (10^21) 47 2 3 221120955225 438106696573 53 = true := by decide +kernel
private lemma b47_4_2_2_E2 : srchG (10^21) 47 2 3 5528023880625 11037462258823 53 = true := by decide +kernel
private lemma b47_2_2_2_E22 : srchG (10^21) 47 22 3 221120955225 438106696573 53 = true := by decide +kernel
private lemma b47_4_2_2_E22 : srchG (10^21) 47 22 3 5528023880625 11037462258823 53 = true := by decide +kernel

-- ===================== BRANCH B: B61 = 3^2 * 5^2 * 23 * 29^2 * 61 =====================

private lemma sig_B61 : sig 265482675 = 522307344 := by
  have c1 : Nat.Coprime (3^2) (5^2) := by decide
  have c2 : Nat.Coprime (3^2 * 5^2) 23 := by decide
  have c3 : Nat.Coprime (3^2 * 5^2 * 23) (29^2) := by decide
  have c4 : Nat.Coprime (3^2 * 5^2 * 23 * 29^2) 61 := by decide
  rw [show (265482675 : ℕ) = 3^2 * 5^2 * 23 * 29^2 * 61 by norm_num,
      sig_mul c4, sig_mul c3, sig_mul c2, sig_mul c1,
      sig_pow_geo (by decide : Nat.Prime 3), sig_pow_geo (by decide : Nat.Prime 5),
      sig_prime (by decide : Nat.Prime 23), sig_pow_geo (by decide : Nat.Prime 29),
      sig_prime (by decide : Nat.Prime 61)]
  decide

private lemma chain_B61_ok_c0 : testChainStep 265482675 25 23 0 0 [1,3,5,9,15,23,25,29,45,61,69,75,87,115,145,183,207,225,261,305,345,435,549,575,667,725,841,915,1035,1305,1403,1525,1725,1769,2001,2175] = some (2175, 19878) := by decide +kernel
private lemma chain_B61_ok_c1 : testChainStep 265482675 25 23 2175 19878 [2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225] = some (105225, 1012382) := by decide +kernel
private lemma chain_B61_ok_c2 : testChain 265482675 25 23 256824669 105225 1012382 [122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225] = true := by decide +kernel

private lemma chain_B61_ok : testChain 265482675 25 23 256824669 0 0 [1,3,5,9,15,23,25,29,45,61,69,75,87,115,145,183,207,225,261,305,345,435,549,575,667,725,841,915,1035,1305,1403,1525,1725,1769,2001,2175,2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225,122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225] = true := by
  have h0 : testChain 265482675 25 23 256824669 0 0 ([1,3,5,9,15,23,25,29,45,61,69,75,87,115,145,183,207,225,261,305,345,435,549,575,667,725,841,915,1035,1305,1403,1525,1725,1769,2001,2175] ++ [2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225,122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225]) = _ := rfl
  rw [show [1,3,5,9,15,23,25,29,45,61,69,75,87,115,145,183,207,225,261,305,345,435,549,575,667,725,841,915,1035,1305,1403,1525,1725,1769,2001,2175,2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225,122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225] = [1,3,5,9,15,23,25,29,45,61,69,75,87,115,145,183,207,225,261,305,345,435,549,575,667,725,841,915,1035,1305,1403,1525,1725,1769,2001,2175] ++ [2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225,122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225] from rfl]
  rw [testChain_append chain_B61_ok_c0]
  have h1 : testChain 265482675 25 23 256824669 2175 19878 ([2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225] ++ [122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225]) = _ := rfl
  rw [show [2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225,122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225] = [2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225] ++ [122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225] from rfl]
  rw [testChain_append chain_B61_ok_c1]
  exact chain_B61_ok_c2


private lemma b61_2_2_3_E2 : srchG (10^21) 61 2 3 22720803774525 44793643654396 67 = true := by decide +kernel
private lemma b61_2_4_1_E2 : srchG (10^21) 61 2 3 3230127706725 6366948286166 67 = true := by decide +kernel
private lemma b61_4_2_1_E2 : srchG (10^21) 61 2 3 152652538125 303200115218 67 = true := by decide +kernel
private lemma b61_6_2_1_E2 : srchG (10^21) 61 2 3 3816313453125 7582332202718 67 = true := by decide +kernel
private lemma b61_2_2_3_E22 : srchG (10^21) 61 22 3 22720803774525 44793643654396 67 = true := by decide +kernel
private lemma b61_2_4_1_E22 : srchG (10^21) 61 22 3 3230127706725 6366948286166 67 = true := by decide +kernel
private lemma b61_4_2_1_E22 : srchG (10^21) 61 22 3 152652538125 303200115218 67 = true := by decide +kernel
private lemma b61_6_2_1_E22 : srchG (10^21) 61 22 3 3816313453125 7582332202718 67 = true := by decide +kernel
private lemma b61_221_E2_r5 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) (10^21) 40 71 = true := by decide +kernel
private lemma b61_221_E2_r1_0 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 79 10 73 = true := by decide +kernel
private lemma b61_221_E2_r1_1 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 97 10 79 = true := by decide +kernel
private lemma b61_221_E2_r1_2 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 103 10 97 = true := by decide +kernel
private lemma b61_221_E2_r1_3 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 109 10 103 = true := by decide +kernel
private lemma b61_221_E2_r1_4 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 127 10 109 = true := by decide +kernel
private lemma b61_221_E2_r1_5 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 133 10 127 = true := by decide +kernel
private lemma b61_221_E2_r1_6 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 151 10 133 = true := by decide +kernel
private lemma b61_221_E2_r1_7 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 157 10 151 = true := by decide +kernel
private lemma b61_221_E2_r1_8 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 163 10 157 = true := by decide +kernel
private lemma b61_221_E2_r1_9 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 169 10 163 = true := by decide +kernel
private lemma b61_221_E2_r1_10 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 181 10 169 = true := by decide +kernel
private lemma b61_221_E2_r1_11 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 187 10 181 = true := by decide +kernel
private lemma b61_221_E2_r1_12 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 193 10 187 = true := by decide +kernel
private lemma b61_221_E2_r1_13 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 199 10 193 = true := by decide +kernel
private lemma b61_221_E2_r1_14 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 211 10 199 = true := by decide +kernel
private lemma b61_221_E2_r1_15 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 217 10 211 = true := by decide +kernel
private lemma b61_221_E2_r1_16 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 223 10 217 = true := by decide +kernel
private lemma b61_221_E2_r1_17 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 229 10 223 = true := by decide +kernel
private lemma b61_221_E2_r1_18 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 241 10 229 = true := by decide +kernel
private lemma b61_221_E2_r1_19 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 247 10 241 = true := by decide +kernel
private lemma b61_221_E2_r1_20 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) (10^21) 40 247 = true := by decide +kernel

private lemma b61_221_E2_cov1 : Cover (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) (10^21) 73 := by
  intro p hp hpc hmod
  by_cases h0 : p < 79
  · exact pL_sound _ 73 b61_221_E2_r1_0 (by omega) p (by omega) h0 (by omega)
  by_cases h1 : p < 97
  · exact pL_sound _ 79 b61_221_E2_r1_1 (by omega) p (by omega) h1 (by omega)
  by_cases h2 : p < 103
  · exact pL_sound _ 97 b61_221_E2_r1_2 (by omega) p (by omega) h2 (by omega)
  by_cases h3 : p < 109
  · exact pL_sound _ 103 b61_221_E2_r1_3 (by omega) p (by omega) h3 (by omega)
  by_cases h4 : p < 127
  · exact pL_sound _ 109 b61_221_E2_r1_4 (by omega) p (by omega) h4 (by omega)
  by_cases h5 : p < 133
  · exact pL_sound _ 127 b61_221_E2_r1_5 (by omega) p (by omega) h5 (by omega)
  by_cases h6 : p < 151
  · exact pL_sound _ 133 b61_221_E2_r1_6 (by omega) p (by omega) h6 (by omega)
  by_cases h7 : p < 157
  · exact pL_sound _ 151 b61_221_E2_r1_7 (by omega) p (by omega) h7 (by omega)
  by_cases h8 : p < 163
  · exact pL_sound _ 157 b61_221_E2_r1_8 (by omega) p (by omega) h8 (by omega)
  by_cases h9 : p < 169
  · exact pL_sound _ 163 b61_221_E2_r1_9 (by omega) p (by omega) h9 (by omega)
  by_cases h10 : p < 181
  · exact pL_sound _ 169 b61_221_E2_r1_10 (by omega) p (by omega) h10 (by omega)
  by_cases h11 : p < 187
  · exact pL_sound _ 181 b61_221_E2_r1_11 (by omega) p (by omega) h11 (by omega)
  by_cases h12 : p < 193
  · exact pL_sound _ 187 b61_221_E2_r1_12 (by omega) p (by omega) h12 (by omega)
  by_cases h13 : p < 199
  · exact pL_sound _ 193 b61_221_E2_r1_13 (by omega) p (by omega) h13 (by omega)
  by_cases h14 : p < 211
  · exact pL_sound _ 199 b61_221_E2_r1_14 (by omega) p (by omega) h14 (by omega)
  by_cases h15 : p < 217
  · exact pL_sound _ 211 b61_221_E2_r1_15 (by omega) p (by omega) h15 (by omega)
  by_cases h16 : p < 223
  · exact pL_sound _ 217 b61_221_E2_r1_16 (by omega) p (by omega) h16 (by omega)
  by_cases h17 : p < 229
  · exact pL_sound _ 223 b61_221_E2_r1_17 (by omega) p (by omega) h17 (by omega)
  by_cases h18 : p < 241
  · exact pL_sound _ 229 b61_221_E2_r1_18 (by omega) p (by omega) h18 (by omega)
  by_cases h19 : p < 247
  · exact pL_sound _ 241 b61_221_E2_r1_19 (by omega) p (by omega) h19 (by omega)
  exact pL_sound _ 247 b61_221_E2_r1_20 (by omega) p (by omega) hpc (by omega)

private lemma b61_221_E2_cov5 : Cover (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) (10^21) 71 :=
  pL_sound 40 71 b61_221_E2_r5 (by omega)
private lemma b61_221_E22_r5 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) (10^21) 40 71 = true := by decide +kernel
private lemma b61_221_E22_r1_0 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 79 10 73 = true := by decide +kernel
private lemma b61_221_E22_r1_1 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 97 10 79 = true := by decide +kernel
private lemma b61_221_E22_r1_2 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 103 10 97 = true := by decide +kernel
private lemma b61_221_E22_r1_3 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 109 10 103 = true := by decide +kernel
private lemma b61_221_E22_r1_4 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 127 10 109 = true := by decide +kernel
private lemma b61_221_E22_r1_5 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 133 10 127 = true := by decide +kernel
private lemma b61_221_E22_r1_6 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 151 10 133 = true := by decide +kernel
private lemma b61_221_E22_r1_7 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 157 10 151 = true := by decide +kernel
private lemma b61_221_E22_r1_8 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 163 10 157 = true := by decide +kernel
private lemma b61_221_E22_r1_9 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 169 10 163 = true := by decide +kernel
private lemma b61_221_E22_r1_10 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 181 10 169 = true := by decide +kernel
private lemma b61_221_E22_r1_11 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 187 10 181 = true := by decide +kernel
private lemma b61_221_E22_r1_12 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 193 10 187 = true := by decide +kernel
private lemma b61_221_E22_r1_13 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 199 10 193 = true := by decide +kernel
private lemma b61_221_E22_r1_14 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 211 10 199 = true := by decide +kernel
private lemma b61_221_E22_r1_15 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 217 10 211 = true := by decide +kernel
private lemma b61_221_E22_r1_16 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 223 10 217 = true := by decide +kernel
private lemma b61_221_E22_r1_17 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 229 10 223 = true := by decide +kernel
private lemma b61_221_E22_r1_18 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 241 10 229 = true := by decide +kernel
private lemma b61_221_E22_r1_19 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 247 10 241 = true := by decide +kernel
private lemma b61_221_E22_r1_20 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) (10^21) 40 247 = true := by decide +kernel

private lemma b61_221_E22_cov1 : Cover (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) (10^21) 73 := by
  intro p hp hpc hmod
  by_cases h0 : p < 79
  · exact pL_sound _ 73 b61_221_E22_r1_0 (by omega) p (by omega) h0 (by omega)
  by_cases h1 : p < 97
  · exact pL_sound _ 79 b61_221_E22_r1_1 (by omega) p (by omega) h1 (by omega)
  by_cases h2 : p < 103
  · exact pL_sound _ 97 b61_221_E22_r1_2 (by omega) p (by omega) h2 (by omega)
  by_cases h3 : p < 109
  · exact pL_sound _ 103 b61_221_E22_r1_3 (by omega) p (by omega) h3 (by omega)
  by_cases h4 : p < 127
  · exact pL_sound _ 109 b61_221_E22_r1_4 (by omega) p (by omega) h4 (by omega)
  by_cases h5 : p < 133
  · exact pL_sound _ 127 b61_221_E22_r1_5 (by omega) p (by omega) h5 (by omega)
  by_cases h6 : p < 151
  · exact pL_sound _ 133 b61_221_E22_r1_6 (by omega) p (by omega) h6 (by omega)
  by_cases h7 : p < 157
  · exact pL_sound _ 151 b61_221_E22_r1_7 (by omega) p (by omega) h7 (by omega)
  by_cases h8 : p < 163
  · exact pL_sound _ 157 b61_221_E22_r1_8 (by omega) p (by omega) h8 (by omega)
  by_cases h9 : p < 169
  · exact pL_sound _ 163 b61_221_E22_r1_9 (by omega) p (by omega) h9 (by omega)
  by_cases h10 : p < 181
  · exact pL_sound _ 169 b61_221_E22_r1_10 (by omega) p (by omega) h10 (by omega)
  by_cases h11 : p < 187
  · exact pL_sound _ 181 b61_221_E22_r1_11 (by omega) p (by omega) h11 (by omega)
  by_cases h12 : p < 193
  · exact pL_sound _ 187 b61_221_E22_r1_12 (by omega) p (by omega) h12 (by omega)
  by_cases h13 : p < 199
  · exact pL_sound _ 193 b61_221_E22_r1_13 (by omega) p (by omega) h13 (by omega)
  by_cases h14 : p < 211
  · exact pL_sound _ 199 b61_221_E22_r1_14 (by omega) p (by omega) h14 (by omega)
  by_cases h15 : p < 217
  · exact pL_sound _ 211 b61_221_E22_r1_15 (by omega) p (by omega) h15 (by omega)
  by_cases h16 : p < 223
  · exact pL_sound _ 217 b61_221_E22_r1_16 (by omega) p (by omega) h16 (by omega)
  by_cases h17 : p < 229
  · exact pL_sound _ 223 b61_221_E22_r1_17 (by omega) p (by omega) h17 (by omega)
  by_cases h18 : p < 241
  · exact pL_sound _ 229 b61_221_E22_r1_18 (by omega) p (by omega) h18 (by omega)
  by_cases h19 : p < 247
  · exact pL_sound _ 241 b61_221_E22_r1_19 (by omega) p (by omega) h19 (by omega)
  exact pL_sound _ 247 b61_221_E22_r1_20 (by omega) p (by omega) hpc (by omega)

private lemma b61_221_E22_cov5 : Cover (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) (10^21) 71 :=
  pL_sound 40 71 b61_221_E22_r5 (by omega)

private lemma b61_221_sound {E R : ℕ} (hE : E = 2 ∨ E = 22)
    (hR : Rest 3 67 R)
    (hlt : 6106101525 * R < 10^21)
    (heq : 2 * (6106101525 * R) + E = 12034831718 * sig R)
    (hdef : ∀ d ∈ (6106101525 * R).properDivisors, sig d < 2*d) : False := by
  rw [Rest] at hR
  obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := hR
  have hc_def : 12034831718 < 2 * 6106101525 := by norm_num
  have hmod := mod6_of_prime pP (by omega)
  have hcop_pe : Nat.Coprime 6106101525 (p^e) := by
    have cp : ∀ q, q.Prime → q < 67 → Nat.Coprime q (p^e) := fun q hq hltq =>
      ((Nat.coprime_primes hq pP).mpr (by omega)).pow_right e
    rw [show (6106101525 : ℕ) = 3^2 * 5^2 * 23^2 * 29^2 * 61 by norm_num]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      ((cp 3 (by decide) (by omega)).pow_left 2)
      ((cp 5 (by decide) (by omega)).pow_left 2))
      ((cp 23 (by decide) (by omega)).pow_left 2))
      ((cp 29 (by decide) (by omega)).pow_left 2))
      (cp 61 (by decide) (by omega))
  have hcop_R' : Nat.Coprime (6106101525 * p^e) R' := by
    have cp : ∀ q, q.Prime → q < 67 → Nat.Coprime q R' := fun q hq hltq =>
      (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 2 (p+2) R' hR' q hq (by omega))
    refine Nat.Coprime.mul_left ?_
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd 2 (p+2) R' hR' p pP (by omega))))
    rw [show (6106101525 : ℕ) = 3^2 * 5^2 * 23^2 * 29^2 * 61 by norm_num]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      ((cp 3 (by decide) (by omega)).pow_left 2)
      ((cp 5 (by decide) (by omega)).pow_left 2))
      ((cp 23 (by decide) (by omega)).pow_left 2))
      ((cp 29 (by decide) (by omega)).pow_left 2))
      (cp 61 (by decide) (by omega))
  have hsc61 : sig 6106101525 = 12034831718 := by
    rw [show (6106101525 : ℕ) = 3^2 * 5^2 * 23^2 * 29^2 * 61 by norm_num]
    have c1 : Nat.Coprime (3^2) (5^2) := by decide
    have c2 : Nat.Coprime (3^2 * 5^2) (23^2) := by decide
    have c3 : Nat.Coprime (3^2 * 5^2 * 23^2) (29^2) := by decide
    have c4 : Nat.Coprime (3^2 * 5^2 * 23^2 * 29^2) 61 := by decide
    rw [sig_mul c4, sig_mul c3, sig_mul c2, sig_mul c1,
        sig_pow_geo (by decide : Nat.Prime 3), sig_pow_geo (by decide : Nat.Prime 5),
        sig_pow_geo (by decide : Nat.Prime 23), sig_pow_geo (by decide : Nat.Prime 29),
        sig_prime (by decide : Nat.Prime 61)]
    decide
  have hdef_pe : 12034831718 * geo p e < 2 * 6106101525 * p^e := by
    have hRge : 1 < R' := by
      have := rest_ge 2 (p+2) R' hR'
      exact lt_of_lt_of_le (by omega) (le_trans (Nat.le_self_pow (by omega) (p+2)) this)
    have hlt_pe : 6106101525 * p^e < 6106101525 * (p^e * R') := by
      rw [← mul_assoc]; simpa using Nat.mul_lt_mul_of_pos_left hRge (by positivity)
    have := hdef (6106101525 * p^e) (mem_pd ⟨R', by ring⟩ hlt_pe)
    rw [sig_mul hcop_pe, hsc61, sig_pow_geo pP] at this
    linarith
  have hR_sig : ∀ x, 2 ≤ x → x ≤ p → sig (p^e * R') * (x-1)^4 ≤ x^4 * (p^e * R') := by
    intro x hx hxp
    have cp : Nat.Coprime (p^e) R' := Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd 2 (p+2) R' hR' p pP (by omega)))
    rw [sig_mul cp]
    have a1 := pp_bound pP hx hxp e
    have a2 := rest_sig 2 (p+2) R' hR' x hx (by omega)
    calc sig (p^e) * sig R' * (x-1)^4
        = (sig (p^e) * (x-1)) * (sig R' * (x-1)^3) := by ring
      _ ≤ (x * p^e) * (x^3 * R') := Nat.mul_le_mul a1 a2
      _ = x^4 * (p^e * R') := by ring
  have hst1_eq : st 1 67 6106101525 12034831718 = 73 := by decide +kernel
  have hst5_eq : st 5 67 6106101525 12034831718 = 71 := by decide +kernel
  have hp_ge_st1 : p % 6 = 1 → 73 ≤ p := fun hm => by
    rw [← hst1_eq]; exact st_le_of_def (Or.inl rfl) hp hm he hc_def hdef_pe
  have hp_ge_st5 : p % 6 = 5 → 71 ≤ p := fun hm => by
    rw [← hst5_eq]; exact st_le_of_def (Or.inr rfl) hp hm he hc_def hdef_pe
  have hRge_1 : 1 ≤ R' := le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (p+2)) (rest_ge 2 (p+2) R' hR'))
  have hp_lt_bd : p < 10^21 := by
    have hp_le : p ≤ 6106101525 * (p^e * R') := by
      have a1 : p ≤ p^e := Nat.le_self_pow (by omega) p
      nlinarith
    exact lt_of_le_of_lt hp_le hlt
  rcases hE with rfl | rfl
  · have hconcl : Concl (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) p := by
      rcases hmod with hm | hm
      · exact b61_221_E2_cov1 p (hp_ge_st1 hm) hp_lt_bd (by rw [hm])
      · exact b61_221_E2_cov5 p (hp_ge_st5 hm) hp_lt_bd (by rw [hm])
    exact use_concl pP (by omega) he hR' (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr rfl) hlt heq.symm (Or.inl rfl) hconcl hR_sig
      (fun c' sc' hc' hsc' hkk htop' heq' =>
        srchG_sound (Or.inr rfl) (Or.inl rfl) 2 c' sc' (p+2) R' (by omega)
          (by rw [hsc']; have := pow_le_geo p e; have := pP.pos; omega) (show Rest 2 (p+2) R' from hR')
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ hcop_R')
          (by rw [hc', hsc', sig_mul hcop_pe, sig_pow_geo pP, hsc61])
          htop' heq'.symm
          (fun d hd => hdef d (by
            rw [hc', mul_assoc] at hd; exact hd))
          hkk)
  · have hconcl : Concl (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) p := by
      rcases hmod with hm | hm
      · exact b61_221_E22_cov1 p (hp_ge_st1 hm) hp_lt_bd (by rw [hm])
      · exact b61_221_E22_cov5 p (hp_ge_st5 hm) hp_lt_bd (by rw [hm])
    exact use_concl pP (by omega) he hR' (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr rfl) hlt heq.symm (Or.inr rfl) hconcl hR_sig
      (fun c' sc' hc' hsc' hkk htop' heq' =>
        srchG_sound (Or.inr rfl) (Or.inr rfl) 2 c' sc' (p+2) R' (by omega)
          (by rw [hsc']; have := pow_le_geo p e; have := pP.pos; omega) (show Rest 2 (p+2) R' from hR')
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ hcop_R')
          (by rw [hc', hsc', sig_mul hcop_pe, sig_pow_geo pP, hsc61])
          htop' heq'.symm
          (fun d hd => hdef d (by
            rw [hc', mul_assoc] at hd; exact hd))
          hkk)

-- ===================== MAIN BRANCH CLOSERS =====================

private lemma odd_exp_contra {p3 e5 e23 ep3 p1 p2 p3' p4 e1 e2 e3 e4 : ℕ}
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3'.Prime) (P4 : p4.Prime)
    (hp3_ge : 47 ≤ p3) (hp1g : 53 ≤ p1) (hp2g : 59 ≤ p2) (hp3g : 61 ≤ p3') (hp4g : 67 ≤ p4)
    (he5 : 2 ≤ e5) (he23 : 1 ≤ e23) (hep3 : 1 ≤ ep3)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hlt : 9 * 5^e5 * 23^e23 * 841 * p3^ep3 * (p1^e1 * p2^e2 * p3'^e3 * p4^e4) < 10^21)
    (hodd : Odd (sig (9 * 5^e5 * 23^e23 * 841 * p3^ep3 * (p1^e1 * p2^e2 * p3'^e3 * p4^e4))))
    (hfac : sig (9 * 5^e5 * 23^e23 * 841 * p3^ep3 * (p1^e1 * p2^e2 * p3'^e3 * p4^e4)) =
      13 * sig (5^e5) * sig (23^e23) * 871 * sig (p3^ep3) *
        sig (p1^e1) * sig (p2^e2) * sig (p3'^e3) * sig (p4^e4))
    (hp3P : p3.Prime) : False := by
  have hex_odd : Odd e5 ∨ Odd e23 ∨ Odd ep3 ∨ Odd e1 ∨ Odd e2 ∨ Odd e3 ∨ Odd e4 := by
    by_contra hc; push Not at hc
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hc
    have ev_ge : ∀ {x : ℕ}, 1 ≤ x → ¬ Odd x → 2 ≤ x := by
      intro x hx hno
      have : x % 2 = 0 := by rw [Nat.odd_iff] at hno; omega
      omega
    have g5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by decide) (ev_ge (by omega) h1)
    have g23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by decide) (ev_ge (by omega) h2)
    have gp3 : 47^2 ≤ p3^ep3 := le_trans (Nat.pow_le_pow_left hp3_ge 2) (Nat.pow_le_pow_right hp3P.pos (ev_ge (by omega) h3))
    have g1 : 53^2 ≤ p1^e1 := le_trans (Nat.pow_le_pow_left hp1g 2) (Nat.pow_le_pow_right P1.pos (ev_ge (by omega) h4))
    have g2 : 59^2 ≤ p2^e2 := le_trans (Nat.pow_le_pow_left hp2g 2) (Nat.pow_le_pow_right P2.pos (ev_ge (by omega) h5))
    have g3 : 61^2 ≤ p3'^e3 := le_trans (Nat.pow_le_pow_left hp3g 2) (Nat.pow_le_pow_right P3.pos (ev_ge (by omega) h6))
    have g4 : 67^2 ≤ p4^e4 := le_trans (Nat.pow_le_pow_left hp4g 2) (Nat.pow_le_pow_right P4.pos (ev_ge (by omega) h7))
    have hm1 : 9 * 5^2 * 23^2 * 841 * 47^2 ≤ 9 * 5^e5 * 23^e23 * 841 * p3^ep3 := by gcongr
    have hm2 : 53^2 * 59^2 * 61^2 * 67^2 ≤ p1^e1 * p2^e2 * p3'^e3 * p4^e4 := by gcongr
    have hbig : 9 * 5^2 * 23^2 * 841 * 47^2 * (53^2 * 59^2 * 61^2 * 67^2) ≤
        9 * 5^e5 * 23^e23 * 841 * p3^ep3 * (p1^e1 * p2^e2 * p3'^e3 * p4^e4) := Nat.mul_le_mul hm1 hm2
    norm_num at hbig; omega
  have odd_of_ge3 : ∀ {q : ℕ}, q.Prime → 3 ≤ q → Odd q := fun hq h3 =>
    Nat.Prime.odd_of_ne_two hq (by omega)
  have h2 : 2 ∣ sig (9 * 5^e5 * 23^e23 * 841 * p3^ep3 * (p1^e1 * p2^e2 * p3'^e3 * p4^e4)) := by
    rw [hfac]
    rcases hex_odd with h|h|h|h|h|h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp (by decide) (by decide) h) _) _) _) _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp (by decide) (by decide) h) _) _) _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp hp3P (odd_of_ge3 hp3P (by omega)) h) _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P1 (odd_of_ge3 P1 (by omega)) h) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P2 (odd_of_ge3 P2 (by omega)) h) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P3 (odd_of_ge3 P3 (by omega)) h) _) _
    · exact dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P4 (odd_of_ge3 P4 (by omega)) h) _
  rcases h2 with ⟨k, hk⟩
  rcases hodd with ⟨m, hm⟩
  omega


private lemma odd_pow_mul {a b : ℕ} (ha : Odd a) (hb : Odd b) : Odd (a * b) := ha.mul hb

private lemma sig_pre_eq {p3 : ℕ} (hp3 : p3 = 47 ∨ p3 = 61) (e5 e23 ep3 : ℕ) :
    sig (9 * 5^e5 * 23^e23 * 841 * p3^ep3) = 13 * geo 5 e5 * geo 23 e23 * 871 * geo p3 ep3 := by
  have cp3_5 : Nat.Coprime 9 (5^e5) := (by norm_num : Nat.Coprime 9 5).pow_right e5
  have cp3_23 : Nat.Coprime 9 (23^e23) := (by norm_num : Nat.Coprime 9 23).pow_right e23
  have cp3_29 : Nat.Coprime 9 841 := by norm_num
  have cp5_23 : Nat.Coprime (5^e5) (23^e23) := (by norm_num : Nat.Coprime 5 23).pow e5 e23
  have cp5_29 : Nat.Coprime (5^e5) 841 := (by norm_num : Nat.Coprime 5 841).pow_left e5
  have cp23_29 : Nat.Coprime (23^e23) 841 := (by norm_num : Nat.Coprime 23 841).pow_left e23
  have cp_p3_9 : Nat.Coprime 9 (p3^ep3) := (show Nat.Coprime 9 p3 by rcases hp3 with rfl | rfl <;> norm_num).pow_right ep3
  have cp_p3_5 : Nat.Coprime (5^e5) (p3^ep3) := (show Nat.Coprime 5 p3 by rcases hp3 with rfl | rfl <;> norm_num).pow e5 ep3
  have cp_p3_23 : Nat.Coprime (23^e23) (p3^ep3) := (show Nat.Coprime 23 p3 by rcases hp3 with rfl | rfl <;> norm_num).pow e23 ep3
  have cp_p3_29 : Nat.Coprime 841 (p3^ep3) := (show Nat.Coprime 841 p3 by rcases hp3 with rfl | rfl <;> norm_num).pow_right ep3
  have hp3P : p3.Prime := by rcases hp3 with rfl | rfl <;> norm_num
  have c_p3 : Nat.Coprime (9 * 5^e5 * 23^e23 * 841) (p3^ep3) :=
    ((cp_p3_9.mul_left cp_p3_5).mul_left cp_p3_23).mul_left cp_p3_29
  have c_23 : Nat.Coprime (9 * 5^e5 * 841) (23^e23) :=
    (cp3_23.mul_left cp5_23).mul_left cp23_29.symm
  have c_5 : Nat.Coprime (9 * 841) (5^e5) := cp3_5.mul_left cp5_29.symm
  rw [sig_mul c_p3, show 9 * 5^e5 * 23^e23 * 841 = 9 * 5^e5 * 841 * 23^e23 by ring,
      sig_mul c_23, show 9 * 5^e5 * 841 = 9 * 841 * 5^e5 by ring,
      sig_mul c_5, sig_mul cp3_29,
      show sig (9 : ℕ) = 13 by rw [show (9:ℕ)=3^2 by norm_num, sig_pow_geo (by norm_num : Nat.Prime 3)]; decide,
      show sig (841 : ℕ) = 871 by rw [show (841:ℕ)=29^2 by norm_num, sig_pow_geo (by norm_num : Nat.Prime 29)]; decide,
      sig_pow_geo (by norm_num : Nat.Prime 5), sig_pow_geo (by norm_num : Nat.Prime 23), sig_pow_geo hp3P]
  ring

private lemma sig_full_eq {p3 : ℕ} (hp3 : p3 = 47 ∨ p3 = 61)
    (e5 e23 ep3 p1 p2 p3' p4 e1 e2 e3 e4 : ℕ)
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3'.Prime) (P4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3') (h34 : p3' < p4)
    (hp1g : p3 < p1) (hcop_R : Nat.Coprime (9 * 5^e5 * 23^e23 * 841 * p3^ep3) (p1^e1 * p2^e2 * p3'^e3 * p4^e4)) :
    sig (9 * 5^e5 * 23^e23 * 841 * p3^ep3 * (p1^e1 * p2^e2 * p3'^e3 * p4^e4)) =
      13 * sig (5^e5) * sig (23^e23) * 871 * sig (p3^ep3) *
        sig (p1^e1) * sig (p2^e2) * sig (p3'^e3) * sig (p4^e4) := by
  have cp3 : Nat.Coprime (p3'^e3) (p4^e4) := ((Nat.coprime_primes P3 P4).mpr (by omega)).pow _ _
  have cp2 : Nat.Coprime (p2^e2) (p3'^e3 * p4^e4) :=
    Nat.Coprime.mul_right (((Nat.coprime_primes P2 P3).mpr (by omega)).pow _ _)
      (((Nat.coprime_primes P2 P4).mpr (by omega)).pow _ _)
  have cp1 : Nat.Coprime (p1^e1) (p2^e2 * (p3'^e3 * p4^e4)) :=
    Nat.Coprime.mul_right (((Nat.coprime_primes P1 P2).mpr (by omega)).pow _ _)
      (Nat.Coprime.mul_right (((Nat.coprime_primes P1 P3).mpr (by omega)).pow _ _)
        (((Nat.coprime_primes P1 P4).mpr (by omega)).pow _ _))
  have hp3P : p3.Prime := by rcases hp3 with rfl | rfl <;> norm_num
  rw [sig_mul hcop_R, sig_pre_eq hp3 e5 e23 ep3,
      show p1^e1 * p2^e2 * p3'^e3 * p4^e4 = p1^e1 * (p2^e2 * (p3'^e3 * p4^e4)) by ring,
      sig_mul cp1, sig_mul cp2, sig_mul cp3,
      ← sig_pow_geo (by norm_num : Nat.Prime 5),
      ← sig_pow_geo (by norm_num : Nat.Prime 23),
      ← sig_pow_geo hp3P]
  ring

private lemma excl_even_B47 {e5 e23 e47 R E : ℕ} (he5 : 2 ≤ e5) (he23 : 1 ≤ e23) (he47 : 1 ≤ e47)
    (hR : Rest 3 53 R) (hRge_p : 53 * 59 * 61 * 67 ≤ R) (hE : E = 2 ∨ E = 22)
    (hcop : Nat.Coprime (9 * 5^e5 * 23^e23 * 841 * 47^e47) R)
    (hlt : 9 * 5^e5 * 23^e23 * 841 * 47^e47 * R < 10^21)
    (heq : 2 * (9 * 5^e5 * 23^e23 * 841 * 47^e47 * R) + E = sig (9 * 5^e5 * 23^e23 * 841 * 47^e47 * R))
    (hdef : ∀ d ∈ (9 * 5^e5 * 23^e23 * 841 * 47^e47 * R).properDivisors, sig d < 2*d) : False := by
  have hsig_pre := sig_pre_eq (Or.inl rfl) e5 e23 e47
  have d3_c : 3 ∣ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
    dvd_trans (by norm_num : 3 ∣ 9) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  have d5_c : 5 ∣ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
    dvd_trans (dvd_pow_self 5 (by omega)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have d23_c : 23 ∣ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
    dvd_trans (dvd_pow_self 23 (by omega)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have d29_c : 29 ∣ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
    dvd_trans (by norm_num : 29 ∣ 841) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have d47_c : 47 ∣ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
    dvd_trans (dvd_pow_self 47 (by omega)) (dvd_mul_left _ _)
  have hokm : okm 47 (13 * geo 5 e5 * geo 23 e23 * 871 * geo 47 e47) = true := by
    rw [sig_mul hcop, hsig_pre] at heq
    exact okm_true (dvd_mul_of_dvd_left d3_c R) (dvd_mul_of_dvd_left d5_c R) (dvd_mul_of_dvd_left d23_c R)
      (dvd_mul_of_dvd_left d29_c R) (dvd_mul_of_dvd_left d47_c R) (Or.inl rfl) heq.symm hE
  have hRge4 : 53^4 ≤ R := rest_ge 3 53 R hR
  have he5_ub : e5 ≤ 9 := by
    by_contra hc; have hc' : 10 ≤ e5 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^10 * 23 * 841 * 47 ≤ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 841 (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) hc'))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 23) he23)))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 47) he47)
    have : 9 * 5^10 * 23 * 841 * 47 * (53 * 59 * 61 * 67) < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  have he23_ub : e23 ≤ 5 := by
    by_contra hc; have hc' : 6 ≤ e23 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^2 * 23^6 * 841 * 47 ≤ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 841 (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) he5))
        (Nat.pow_le_pow_right (by norm_num) hc')))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 47) he47)
    have : 9 * 5^2 * 23^6 * 841 * 47 * (53 * 59 * 61 * 67) < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  have he47_ub : e47 ≤ 4 := by
    by_contra hc; have hc' : 5 ≤ e47 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^2 * 23 * 841 * 47^5 ≤ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 841 (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) he5))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 23) he23)))
        (Nat.pow_le_pow_right (by norm_num) hc')
    have : 9 * 5^2 * 23 * 841 * 47^5 * (53 * 59 * 61 * 67) < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  interval_cases e5 <;> interval_cases e23 <;> interval_cases e47
  all_goals try (exfalso; revert hokm; decide +kernel)
  all_goals try (have hbad : _ < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hRge_p) hlt; norm_num at hbad)
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inl rfl) (Or.inl rfl) 3 _ _ 53 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d47_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b47_2_2_2_E2
    · exact srchG_sound (Or.inl rfl) (Or.inr rfl) 3 _ _ 53 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d47_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b47_2_2_2_E22
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inl rfl) (Or.inl rfl) 3 _ _ 53 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d47_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b47_4_2_2_E2
    · exact srchG_sound (Or.inl rfl) (Or.inr rfl) 3 _ _ 53 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d47_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b47_4_2_2_E22

private lemma excl_even_B61 {e5 e23 e61 R E : ℕ} (he5 : 2 ≤ e5) (he23 : 1 ≤ e23) (he61 : 1 ≤ e61)
    (hR : Rest 3 67 R) (hRge_p : 67 * 71 * 73 * 79 ≤ R) (hE : E = 2 ∨ E = 22)
    (hcop : Nat.Coprime (9 * 5^e5 * 23^e23 * 841 * 61^e61) R)
    (hlt : 9 * 5^e5 * 23^e23 * 841 * 61^e61 * R < 10^21)
    (heq : 2 * (9 * 5^e5 * 23^e23 * 841 * 61^e61 * R) + E = sig (9 * 5^e5 * 23^e23 * 841 * 61^e61 * R))
    (hdef : ∀ d ∈ (9 * 5^e5 * 23^e23 * 841 * 61^e61 * R).properDivisors, sig d < 2*d) : False := by
  have hsig_pre := sig_pre_eq (Or.inr rfl) e5 e23 e61
  have d3_c : 3 ∣ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
    dvd_trans (by norm_num : 3 ∣ 9) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  have d5_c : 5 ∣ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
    dvd_trans (dvd_pow_self 5 (by omega)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have d23_c : 23 ∣ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
    dvd_trans (dvd_pow_self 23 (by omega)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have d29_c : 29 ∣ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
    dvd_trans (by norm_num : 29 ∣ 841) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have d61_c : 61 ∣ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
    dvd_trans (dvd_pow_self 61 (by omega)) (dvd_mul_left _ _)
  have hokm : okm 61 (13 * geo 5 e5 * geo 23 e23 * 871 * geo 61 e61) = true := by
    rw [sig_mul hcop, hsig_pre] at heq
    exact okm_true (dvd_mul_of_dvd_left d3_c R) (dvd_mul_of_dvd_left d5_c R) (dvd_mul_of_dvd_left d23_c R)
      (dvd_mul_of_dvd_left d29_c R) (dvd_mul_of_dvd_left d61_c R) (Or.inr rfl) heq.symm hE
  have hRge4 : 67^4 ≤ R := rest_ge 3 67 R hR
  have he5_ub : e5 ≤ 9 := by
    by_contra hc; have hc' : 10 ≤ e5 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^10 * 23 * 841 * 61 ≤ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 841 (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) hc'))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 23) he23)))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 61) he61)
    have : 9 * 5^10 * 23 * 841 * 61 * (67 * 71 * 73 * 79) < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  have he23_ub : e23 ≤ 4 := by
    by_contra hc; have hc' : 5 ≤ e23 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^2 * 23^5 * 841 * 61 ≤ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 841 (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) he5))
        (Nat.pow_le_pow_right (by norm_num) hc')))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 61) he61)
    have : 9 * 5^2 * 23^5 * 841 * 61 * (67 * 71 * 73 * 79) < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  have he61_ub : e61 ≤ 3 := by
    by_contra hc; have hc' : 4 ≤ e61 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^2 * 23 * 841 * 61^4 ≤ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 841 (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) he5))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 23) he23)))
        (Nat.pow_le_pow_right (by norm_num) hc')
    have : 9 * 5^2 * 23 * 841 * 61^4 * (67 * 71 * 73 * 79) < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  interval_cases e5 <;> interval_cases e23 <;> interval_cases e61
  all_goals try (exfalso; revert hokm; decide +kernel)
  all_goals try (have hbad : _ < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hRge_p) hlt; norm_num at hbad)
  · exact b61_221_sound hE hR (by norm_num at hlt ⊢; exact hlt)
      (by rw [sig_mul hcop, hsig_pre] at heq; norm_num [geo] at heq ⊢; exact heq) hdef
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inr rfl) (Or.inl rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_2_2_3_E2
    · exact srchG_sound (Or.inr rfl) (Or.inr rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_2_2_3_E22
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inr rfl) (Or.inl rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_2_4_1_E2
    · exact srchG_sound (Or.inr rfl) (Or.inr rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_2_4_1_E22
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inr rfl) (Or.inl rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_4_2_1_E2
    · exact srchG_sound (Or.inr rfl) (Or.inr rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_4_2_1_E22
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inr rfl) (Or.inl rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_6_2_1_E2
    · exact srchG_sound (Or.inr rfl) (Or.inr rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_6_2_1_E22

private lemma close_B47 :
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
    closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(47,1,false)] 49 4 (10^21) := by
  intro closes xs ys ⟨hslots, hys, hlen⟩ ⟨_, _⟩
  dsimp only
  intro hlt hweird hdef
  match xs, hslots with
  | [x3, x5, x23, x29, x47], .cons h3 (.cons h5 (.cons h23 (.cons h29 (.cons h47 .nil)))) =>
    match ys, hlen, hys with
    | [y1, y2, y3, y4], _, hy =>
      simp only [List.foldr_cons, List.foldr_nil] at hy
      obtain ⟨h1lo, _, P1, _, e1pos, h2lo, _, P2, _, e2pos, h3lo, _, P3, _, e3pos,
              h4lo, _, P4, _, e4pos, _⟩ := hy
      rcases h3 with ⟨_, h3p, _, h3f⟩
      rcases h5 with ⟨_, h5p, h5e, _⟩
      rcases h23 with ⟨_, h23p, h23e, _⟩
      rcases h29 with ⟨_, h29p, _, h29f⟩
      rcases h47 with ⟨_, h47p, h47e, _⟩
      have h3e' : x3.2 = 2 := (h3f rfl).symm
      have h29e' : x29.2 = 2 := (h29f rfl).symm
      have hp1g : 53 ≤ y1.1 := by
        by_contra hc; interval_cases y1.1 <;> try omega
        all_goals norm_num at P1
      have hp2g : 59 ≤ y2.1 := by
        by_contra hc; interval_cases y2.1 <;> try omega
        all_goals norm_num at P2
      have hp3g : 61 ≤ y3.1 := by
        by_contra hc; interval_cases y3.1 <;> try omega
        all_goals norm_num at P3
      have hp4g : 67 ≤ y4.1 := by
        by_contra hc; interval_cases y4.1 <;> try omega
        all_goals norm_num at P4
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, h3p.symm, h3e', h5p.symm, h23p.symm,
        h29p.symm, h29e', h47p.symm] at hlt hweird hdef
      set e5 := x5.2; set e23 := x23.2; set e47 := x47.2
      change 2 ≤ e5 at h5e; change 1 ≤ e23 at h23e; change 1 ≤ e47 at h47e
      set p1 := y1.1; set p2 := y2.1; set p3 := y3.1; set p4 := y4.1
      set e1 := y1.2; set e2 := y2.2; set e3 := y3.2; set e4 := y4.2
      change p1 + 2 ≤ p2 at h2lo; change p2 + 2 ≤ p3 at h3lo; change p3 + 2 ≤ p4 at h4lo
      change 0 < e1 at e1pos; change 0 < e2 at e2pos; change 0 < e3 at e3pos; change 0 < e4 at e4pos
      set M := 5^(e5-2) * 23^(e23-1) * 47^(e47-1) * p1^e1 * p2^e2 * p3^e3 with hMdef
      have heq_n : 204552225 * M * p4^e4 =
          3^2 * (5^e5 * (23^e23 * (29^2 * (47^e47 * (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))))))) := by
        have h1 : 5^2 * 5^(e5-2) = 5^e5 := by rw [← pow_add]; congr 1; omega
        have h2 : 23^1 * 23^(e23-1) = 23^e23 := by rw [← pow_add]; congr 1; omega
        have h3 : 47^1 * 47^(e47-1) = 47^e47 := by rw [← pow_add]; congr 1; omega
        rw [hMdef]
        calc 204552225 * (5^(e5-2) * 23^(e23-1) * 47^(e47-1) * p1^e1 * p2^e2 * p3^e3) * p4^e4
            = 3^2 * (5^2 * 5^(e5-2)) * (23^1 * 23^(e23-1)) * 29^2 * (47^1 * 47^(e47-1)) * (p1^e1 * p2^e2 * p3^e3 * p4^e4) := by ring
          _ = _ := by rw [h1, h2, h3]; ring
      have hdef' : ∀ d ∈ (204552225 * M * p4^e4).properDivisors, d.Deficient := by
        intro d hd; apply hdef d; rw [heq_n] at hd; exact hd
      have hMpos : 0 < M := by rw [hMdef]; positivity
      have hMge : 53 * 59 * 61 ≤ M := by
        rw [hMdef]
        have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 47^(e47-1) :=
          Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
        calc 53 * 59 * 61 = 1 * 53 * 59 * 61 := by ring
          _ ≤ (5^(e5-2) * 23^(e23-1) * 47^(e47-1)) * p1^e1 * p2^e2 * p3^e3 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
              (le_trans hp1g (Nat.le_self_pow (by omega) p1)))
              (le_trans hp2g (Nat.le_self_pow (by omega) p2)))
              (le_trans hp3g (Nat.le_self_pow (by omega) p3))
      have hlt' : 204552225 * M * p4^e4 < 10^21 := by rwa [heq_n]
      have hbig : (p4 + 2) * 23 ≤ 199814751 * M := by
        have h1 : 204552225 * (53 * 59 * 61) * p4 < 10^21 :=
          lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) p4)) hlt'
        have hp4_ub : p4 < 26000000 := by
          by_contra hc; push Not at hc
          have : 204552225 * (53 * 59 * 61) * 26000000 < 10^21 :=
            lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) h1
          norm_num at this
        have hS_lo : 38114064308997 ≤ 199814751 * M :=
          le_trans (by norm_num) (Nat.mul_le_mul_left 199814751 hMge)
        calc (p4 + 2) * 23 ≤ 26000002 * 23 := Nat.mul_le_mul_right 23 (by omega)
          _ ≤ 38114064308997 := by norm_num
          _ ≤ 199814751 * M := hS_lo
      have hW_bd : bounded 7992588 M := by
        have hpr_ub : p3 < 7992588 := by
          by_contra hc; push Not at hc
          have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 47^(e47-1) :=
            Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
          have hm : 53 * 59 * 7992588 ≤ M := by
            rw [hMdef]
            calc 53 * 59 * 7992588 = 1 * 53 * 59 * 7992588 := by ring
              _ ≤ (5^(e5-2) * 23^(e23-1) * 47^(e47-1)) * p1^e1 * p2^e2 * p3^e3 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
                  (le_trans hp1g (Nat.le_self_pow (by omega) p1)))
                  (le_trans hp2g (Nat.le_self_pow (by omega) p2)))
                  (le_trans hc (Nat.le_self_pow (by omega) p3))
          have hbad : 204552225 * (53 * 59 * 7992588) * 7992590 < 10^21 :=
            lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
              (le_trans (by omega) (Nat.le_self_pow (by omega) p4))) hlt'
          norm_num at hbad
        rw [hMdef]
        exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
          (bound_pwr (by norm_num) (by omega) _) (bound_pwr (by norm_num) (by omega) _))
          (bound_pwr (by norm_num) (by omega) _)) (bound_pwr P1 (by omega) _))
          (bound_pwr P2 (by omega) _)) (bound_pwr P3 (by omega) _)
      have hcop4 : Nat.Coprime (204552225 * M) p4 := by
        have cp : ∀ q, q.Prime → q < p4 → Nat.Coprime q p4 := fun q hq hqlt =>
          (Nat.coprime_primes hq P4).mpr (by omega)
        rw [hMdef, show (204552225 : ℕ) = 3^2 * 5^2 * 23 * 29^2 * 47 by norm_num]
        exact Nat.Coprime.mul_left
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            ((cp 3 (by norm_num) (by omega)).pow_left 2) ((cp 5 (by norm_num) (by omega)).pow_left 2))
            (cp 23 (by norm_num) (by omega))) ((cp 29 (by norm_num) (by omega)).pow_left 2))
            (cp 47 (by norm_num) (by omega)))
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            ((cp 5 (by norm_num) (by omega)).pow_left _) ((cp 23 (by norm_num) (by omega)).pow_left _))
            ((cp 47 (by norm_num) (by omega)).pow_left _)) ((cp p1 P1 (by omega)).pow_left _))
            ((cp p2 P2 (by omega)).pow_left _)) ((cp p3 P3 (by omega)).pow_left _))
      have hoddM : Odd (204552225 * M) := by
        rw [hMdef]
        exact odd_pow_mul (by decide : Odd 204552225)
          (odd_pow_mul (odd_pow_mul (odd_pow_mul (odd_pow_mul (odd_pow_mul
            ((by decide : Odd 5).pow) ((by decide : Odd 23).pow))
            ((by decide : Odd 47).pow))
            ((Nat.Prime.odd_of_ne_two P1 (by omega)).pow))
            ((Nat.Prime.odd_of_ne_two P2 (by omega)).pow))
            ((Nat.Prime.odd_of_ne_two P3 (by omega)).pow))
      have hsmall : ∀ E : ℕ, 0 < E → E < 23 → 2 * (204552225 * M * p4^e4) + E = sig (204552225 * M * p4^e4) →
          sig (204552225 * M) < 2 * (204552225 * M) → hits start0 E := by
        intro E hE0 hE1 heq _
        by_contra hnh
        have hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 := by
          by_contra hc; exact hnh (small_hits0 E hE0 hE1 hc)
        have heq_fac : 9 * 5^e5 * 23^e23 * 841 * 47^e47 * (p1^e1 * p2^e2 * p3^e3 * p4^e4) = 204552225 * M * p4^e4 := by
          rw [heq_n]; ring
        have hcop_R : Nat.Coprime (9 * 5^e5 * 23^e23 * 841 * 47^e47) (p1^e1 * p2^e2 * p3^e3 * p4^e4) := by
          have cp : ∀ q, q.Prime → q < 53 → Nat.Coprime q (p1^e1 * p2^e2 * p3^e3 * p4^e4) := fun q hq hqlt =>
            Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
              (((Nat.coprime_primes hq P1).mpr (by omega)).pow_right _)
              (((Nat.coprime_primes hq P2).mpr (by omega)).pow_right _))
              (((Nat.coprime_primes hq P3).mpr (by omega)).pow_right _))
              (((Nat.coprime_primes hq P4).mpr (by omega)).pow_right _)
          exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            (by simpa using (cp 3 (by norm_num) (by omega)).pow_left 2)
            ((cp 5 (by norm_num) (by omega)).pow_left e5))
            ((cp 23 (by norm_num) (by omega)).pow_left e23))
            (by simpa using (cp 29 (by norm_num) (by omega)).pow_left 2))
            ((cp 47 (by norm_num) (by omega)).pow_left e47)
        have hR3 : Rest 3 53 (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))) :=
          rest_succ P1 hp1g e1pos (rest_succ P2 (by omega) e2pos (rest_succ P3 (by omega) e3pos (rest_zero P4 (by omega) e4pos)))
        have hcop_R' : Nat.Coprime (9 * 5^e5 * 23^e23 * 841 * 47^e47) (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))) := by
          rwa [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring]
        have hlt_f : 9 * 5^e5 * 23^e23 * 841 * 47^e47 * (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))) < 10^21 := by
          rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac]; exact hlt'
        have hdef_f : ∀ d ∈ (9 * 5^e5 * 23^e23 * 841 * 47^e47 * (p1^e1 * (p2^e2 * (p3^e3 * p4^e4)))).properDivisors, sig d < 2*d := by
          intro d hd; apply deficient_sig; apply hdef' d
          rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac] at hd; exact hd
        have hRge_p47 : 53 * 59 * 61 * 67 ≤ p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) := by
          rw [mul_assoc, mul_assoc]
          exact Nat.mul_le_mul (le_trans hp1g (Nat.le_self_pow (Nat.ne_of_gt e1pos) p1))
            (Nat.mul_le_mul (le_trans hp2g (Nat.le_self_pow (Nat.ne_of_gt e2pos) p2))
              (Nat.mul_le_mul (le_trans hp3g (Nat.le_self_pow (Nat.ne_of_gt e3pos) p3))
                (le_trans hp4g (Nat.le_self_pow (Nat.ne_of_gt e4pos) p4))))
        rcases hE with rfl | rfl | rfl | rfl
        · exact excl_even_B47 h5e h23e h47e hR3 hRge_p47 (Or.inl rfl) hcop_R' hlt_f
            (by rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac]; exact heq) hdef_f
        · exact odd_exp_contra P1 P2 P3 P4 (by omega) hp1g hp2g hp3g hp4g h5e h23e h47e e1pos e2pos e3pos e4pos
            (by rwa [heq_fac]) ⟨204552225 * M * p4^e4 + 3, by rw [heq_fac, ← heq]; omega⟩
            (sig_full_eq (Or.inl rfl) e5 e23 e47 p1 p2 p3 p4 e1 e2 e3 e4 P1 P2 P3 P4 (by omega) (by omega) (by omega) (by omega) hcop_R)
            (by norm_num)
        · exact odd_exp_contra P1 P2 P3 P4 (by omega) hp1g hp2g hp3g hp4g h5e h23e h47e e1pos e2pos e3pos e4pos
            (by rwa [heq_fac]) ⟨204552225 * M * p4^e4 + 5, by rw [heq_fac, ← heq]; omega⟩
            (sig_full_eq (Or.inl rfl) e5 e23 e47 p1 p2 p3 p4 e1 e2 e3 e4 P1 P2 P3 P4 (by omega) (by omega) (by omega) (by omega) hcop_R)
            (by norm_num)
        · exact excl_even_B47 h5e h23e h47e hR3 hRge_p47 (Or.inr rfl) hcop_R' hlt_f
            (by rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac]; exact heq) hdef_f
      exact concludeTopGen (B:=204552225) (K:=25) (L:=23) (S:=199814751) (M:=M) (s:=p4) (h:=e4)
        P4 hcop4 e4pos (by omega) hMpos hoddM (by omega)
        (by rw [sig_B47]) (by norm_num) (by norm_num) hbig
        (fun z hinit hcl => extendChain hcl hinit (by norm_num) [1,3,5,9,15,23,25,29,45,47,69,75,87,115,141,145,207,225,235,261,345,423,435,575,667,705,725,841,1035,1081,1175,1305,1363,1725,2001,2115,2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047,96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075] chain_B47_ok hW_bd hMpos)
        start0
        (by intro d hd; simp only [start0, Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, by norm_num⟩)
        init0 (by decide) hsmall (by rwa [heq_n]) hdef'

private lemma close_B61 :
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
    closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(61,1,false)] 63 4 (10^21) := by
  intro closes xs ys ⟨hslots, hys, hlen⟩ ⟨_, _⟩
  dsimp only
  intro hlt hweird hdef
  match xs, hslots with
  | [x3, x5, x23, x29, x61], .cons h3 (.cons h5 (.cons h23 (.cons h29 (.cons h61 .nil)))) =>
    match ys, hlen, hys with
    | [y1, y2, y3, y4], _, hy =>
      simp only [List.foldr_cons, List.foldr_nil] at hy
      obtain ⟨h1lo, _, P1, _, e1pos, h2lo, _, P2, _, e2pos, h3lo, _, P3, _, e3pos,
              h4lo, _, P4, _, e4pos, _⟩ := hy
      rcases h3 with ⟨_, h3p, _, h3f⟩
      rcases h5 with ⟨_, h5p, h5e, _⟩
      rcases h23 with ⟨_, h23p, h23e, _⟩
      rcases h29 with ⟨_, h29p, _, h29f⟩
      rcases h61 with ⟨_, h61p, h61e, _⟩
      have h3e' : x3.2 = 2 := (h3f rfl).symm
      have h29e' : x29.2 = 2 := (h29f rfl).symm
      have hp1g : 67 ≤ y1.1 := by
        by_contra hc; interval_cases y1.1 <;> try omega
        all_goals norm_num at P1
      have hp2g : 71 ≤ y2.1 := by
        by_contra hc; interval_cases y2.1 <;> try omega
        all_goals norm_num at P2
      have hp3g : 73 ≤ y3.1 := by
        by_contra hc; interval_cases y3.1 <;> try omega
        all_goals norm_num at P3
      have hp4g : 79 ≤ y4.1 := by
        by_contra hc; interval_cases y4.1 <;> try omega
        all_goals norm_num at P4
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, h3p.symm, h3e', h5p.symm, h23p.symm,
        h29p.symm, h29e', h61p.symm] at hlt hweird hdef
      set e5 := x5.2; set e23 := x23.2; set e61 := x61.2
      change 2 ≤ e5 at h5e; change 1 ≤ e23 at h23e; change 1 ≤ e61 at h61e
      set p1 := y1.1; set p2 := y2.1; set p3 := y3.1; set p4 := y4.1
      set e1 := y1.2; set e2 := y2.2; set e3 := y3.2; set e4 := y4.2
      change p1 + 2 ≤ p2 at h2lo; change p2 + 2 ≤ p3 at h3lo; change p3 + 2 ≤ p4 at h4lo
      change 0 < e1 at e1pos; change 0 < e2 at e2pos; change 0 < e3 at e3pos; change 0 < e4 at e4pos
      set M := 5^(e5-2) * 23^(e23-1) * 61^(e61-1) * p1^e1 * p2^e2 * p3^e3 with hMdef
      have heq_n : 265482675 * M * p4^e4 =
          3^2 * (5^e5 * (23^e23 * (29^2 * (61^e61 * (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))))))) := by
        have h1 : 5^2 * 5^(e5-2) = 5^e5 := by rw [← pow_add]; congr 1; omega
        have h2 : 23^1 * 23^(e23-1) = 23^e23 := by rw [← pow_add]; congr 1; omega
        have h3 : 61^1 * 61^(e61-1) = 61^e61 := by rw [← pow_add]; congr 1; omega
        rw [hMdef]
        calc 265482675 * (5^(e5-2) * 23^(e23-1) * 61^(e61-1) * p1^e1 * p2^e2 * p3^e3) * p4^e4
            = 3^2 * (5^2 * 5^(e5-2)) * (23^1 * 23^(e23-1)) * 29^2 * (61^1 * 61^(e61-1)) * (p1^e1 * p2^e2 * p3^e3 * p4^e4) := by ring
          _ = _ := by rw [h1, h2, h3]; ring
      have hdef' : ∀ d ∈ (265482675 * M * p4^e4).properDivisors, d.Deficient := by
        intro d hd; apply hdef d; rw [heq_n] at hd; exact hd
      have hMpos : 0 < M := by rw [hMdef]; positivity
      have hMge : 67 * 71 * 73 ≤ M := by
        rw [hMdef]
        have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 61^(e61-1) :=
          Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
        calc 67 * 71 * 73 = 1 * 67 * 71 * 73 := by ring
          _ ≤ (5^(e5-2) * 23^(e23-1) * 61^(e61-1)) * p1^e1 * p2^e2 * p3^e3 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
              (le_trans hp1g (Nat.le_self_pow (by omega) p1)))
              (le_trans hp2g (Nat.le_self_pow (by omega) p2)))
              (le_trans hp3g (Nat.le_self_pow (by omega) p3))
      have hlt' : 265482675 * M * p4^e4 < 10^21 := by rwa [heq_n]
      have hbig : (p4 + 2) * 23 ≤ 256824669 * M := by
        have h1 : 265482675 * (67 * 71 * 73) * p4 < 10^21 :=
          lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) p4)) hlt'
        have hp4_ub : p4 < 11000000 := by
          by_contra hc; push Not at hc
          have : 265482675 * (67 * 71 * 73) * 11000000 < 10^21 :=
            lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) h1
          norm_num at this
        have hS_lo : 89185191381609 ≤ 256824669 * M :=
          le_trans (by norm_num) (Nat.mul_le_mul_left 256824669 hMge)
        calc (p4 + 2) * 23 ≤ 11000002 * 23 := Nat.mul_le_mul_right 23 (by omega)
          _ ≤ 89185191381609 := by norm_num
          _ ≤ 256824669 * M := hS_lo
      have hW_bd : bounded 10272984 M := by
        have hpr_ub : p3 < 10272984 := by
          by_contra hc; push Not at hc
          have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 61^(e61-1) :=
            Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
          have hm : 67 * 71 * 10272984 ≤ M := by
            rw [hMdef]
            calc 67 * 71 * 10272984 = 1 * 67 * 71 * 10272984 := by ring
              _ ≤ (5^(e5-2) * 23^(e23-1) * 61^(e61-1)) * p1^e1 * p2^e2 * p3^e3 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
                  (le_trans hp1g (Nat.le_self_pow (by omega) p1)))
                  (le_trans hp2g (Nat.le_self_pow (by omega) p2)))
                  (le_trans hc (Nat.le_self_pow (by omega) p3))
          have hbad : 265482675 * (67 * 71 * 10272984) * 10272986 < 10^21 :=
            lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
              (le_trans (by omega) (Nat.le_self_pow (by omega) p4))) hlt'
          norm_num at hbad
        rw [hMdef]
        exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
          (bound_pwr (by norm_num) (by omega) _) (bound_pwr (by norm_num) (by omega) _))
          (bound_pwr (by norm_num) (by omega) _)) (bound_pwr P1 (by omega) _))
          (bound_pwr P2 (by omega) _)) (bound_pwr P3 (by omega) _)
      have hcop4 : Nat.Coprime (265482675 * M) p4 := by
        have cp : ∀ q, q.Prime → q < p4 → Nat.Coprime q p4 := fun q hq hqlt =>
          (Nat.coprime_primes hq P4).mpr (by omega)
        rw [hMdef, show (265482675 : ℕ) = 3^2 * 5^2 * 23 * 29^2 * 61 by norm_num]
        exact Nat.Coprime.mul_left
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            ((cp 3 (by norm_num) (by omega)).pow_left 2) ((cp 5 (by norm_num) (by omega)).pow_left 2))
            (cp 23 (by norm_num) (by omega))) ((cp 29 (by norm_num) (by omega)).pow_left 2))
            (cp 61 (by norm_num) (by omega)))
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            ((cp 5 (by norm_num) (by omega)).pow_left _) ((cp 23 (by norm_num) (by omega)).pow_left _))
            ((cp 61 (by norm_num) (by omega)).pow_left _)) ((cp p1 P1 (by omega)).pow_left _))
            ((cp p2 P2 (by omega)).pow_left _)) ((cp p3 P3 (by omega)).pow_left _))
      have hoddM : Odd (265482675 * M) := by
        rw [hMdef]
        exact odd_pow_mul (by decide : Odd 265482675)
          (odd_pow_mul (odd_pow_mul (odd_pow_mul (odd_pow_mul (odd_pow_mul
            ((by decide : Odd 5).pow) ((by decide : Odd 23).pow))
            ((by decide : Odd 61).pow))
            ((Nat.Prime.odd_of_ne_two P1 (by omega)).pow))
            ((Nat.Prime.odd_of_ne_two P2 (by omega)).pow))
            ((Nat.Prime.odd_of_ne_two P3 (by omega)).pow))
      have hsmall : ∀ E : ℕ, 0 < E → E < 23 → 2 * (265482675 * M * p4^e4) + E = sig (265482675 * M * p4^e4) →
          sig (265482675 * M) < 2 * (265482675 * M) → hits start0 E := by
        intro E hE0 hE1 heq _
        by_contra hnh
        have hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 := by
          by_contra hc; exact hnh (small_hits0 E hE0 hE1 hc)
        have heq_fac : 9 * 5^e5 * 23^e23 * 841 * 61^e61 * (p1^e1 * p2^e2 * p3^e3 * p4^e4) = 265482675 * M * p4^e4 := by
          rw [heq_n]; ring
        have hcop_R : Nat.Coprime (9 * 5^e5 * 23^e23 * 841 * 61^e61) (p1^e1 * p2^e2 * p3^e3 * p4^e4) := by
          have cp : ∀ q, q.Prime → q < 67 → Nat.Coprime q (p1^e1 * p2^e2 * p3^e3 * p4^e4) := fun q hq hqlt =>
            Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
              (((Nat.coprime_primes hq P1).mpr (by omega)).pow_right _)
              (((Nat.coprime_primes hq P2).mpr (by omega)).pow_right _))
              (((Nat.coprime_primes hq P3).mpr (by omega)).pow_right _))
              (((Nat.coprime_primes hq P4).mpr (by omega)).pow_right _)
          exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            (by simpa using (cp 3 (by norm_num) (by omega)).pow_left 2)
            ((cp 5 (by norm_num) (by omega)).pow_left e5))
            ((cp 23 (by norm_num) (by omega)).pow_left e23))
            (by simpa using (cp 29 (by norm_num) (by omega)).pow_left 2))
            ((cp 61 (by norm_num) (by omega)).pow_left e61)
        have hR3 : Rest 3 67 (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))) :=
          rest_succ P1 hp1g e1pos (rest_succ P2 (by omega) e2pos (rest_succ P3 (by omega) e3pos (rest_zero P4 (by omega) e4pos)))
        have hcop_R' : Nat.Coprime (9 * 5^e5 * 23^e23 * 841 * 61^e61) (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))) := by
          rwa [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring]
        have hlt_f : 9 * 5^e5 * 23^e23 * 841 * 61^e61 * (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))) < 10^21 := by
          rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac]; exact hlt'
        have hdef_f : ∀ d ∈ (9 * 5^e5 * 23^e23 * 841 * 61^e61 * (p1^e1 * (p2^e2 * (p3^e3 * p4^e4)))).properDivisors, sig d < 2*d := by
          intro d hd; apply deficient_sig; apply hdef' d
          rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac] at hd; exact hd
        have hRge_p61 : 67 * 71 * 73 * 79 ≤ p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) := by
          rw [mul_assoc, mul_assoc]
          exact Nat.mul_le_mul (le_trans hp1g (Nat.le_self_pow (Nat.ne_of_gt e1pos) p1))
            (Nat.mul_le_mul (le_trans hp2g (Nat.le_self_pow (Nat.ne_of_gt e2pos) p2))
              (Nat.mul_le_mul (le_trans hp3g (Nat.le_self_pow (Nat.ne_of_gt e3pos) p3))
                (le_trans hp4g (Nat.le_self_pow (Nat.ne_of_gt e4pos) p4))))
        rcases hE with rfl | rfl | rfl | rfl
        · exact excl_even_B61 h5e h23e h61e hR3 hRge_p61 (Or.inl rfl) hcop_R' hlt_f
            (by rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac]; exact heq) hdef_f
        · exact odd_exp_contra P1 P2 P3 P4 (by omega) (by omega) (by omega) (by omega) (by omega) h5e h23e h61e e1pos e2pos e3pos e4pos
            (by rwa [heq_fac]) ⟨265482675 * M * p4^e4 + 3, by rw [heq_fac, ← heq]; omega⟩
            (sig_full_eq (Or.inr rfl) e5 e23 e61 p1 p2 p3 p4 e1 e2 e3 e4 P1 P2 P3 P4 (by omega) (by omega) (by omega) (by omega) hcop_R)
            (by norm_num)
        · exact odd_exp_contra P1 P2 P3 P4 (by omega) (by omega) (by omega) (by omega) (by omega) h5e h23e h61e e1pos e2pos e3pos e4pos
            (by rwa [heq_fac]) ⟨265482675 * M * p4^e4 + 5, by rw [heq_fac, ← heq]; omega⟩
            (sig_full_eq (Or.inr rfl) e5 e23 e61 p1 p2 p3 p4 e1 e2 e3 e4 P1 P2 P3 P4 (by omega) (by omega) (by omega) (by omega) hcop_R)
            (by norm_num)
        · exact excl_even_B61 h5e h23e h61e hR3 hRge_p61 (Or.inr rfl) hcop_R' hlt_f
            (by rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac]; exact heq) hdef_f
      exact concludeTopGen (B:=265482675) (K:=25) (L:=23) (S:=256824669) (M:=M) (s:=p4) (h:=e4)
        P4 hcop4 e4pos (by omega) hMpos hoddM (by omega)
        (by rw [sig_B61]) (by norm_num) (by norm_num) hbig
        (fun z hinit hcl => extendChain hcl hinit (by norm_num) [1,3,5,9,15,23,25,29,45,61,69,75,87,115,145,183,207,225,261,305,345,435,549,575,667,725,841,915,1035,1305,1403,1525,1725,1769,2001,2175,2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225,122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225] chain_B61_ok hW_bd hMpos)
        start0
        (by intro d hd; simp only [start0, Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, by norm_num⟩)
        init0 (by decide) hsmall (by rwa [heq_n]) hdef'

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1.H3 := ⟨close_B47, close_B61⟩
