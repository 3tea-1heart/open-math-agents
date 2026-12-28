import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H1_R1_H2_R1_H1_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTop/chkE/pL/srch framework for 3^2 * 5^e * 17^2 * 6 primes (depth-16 H2).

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

/-- sum of divisors of a prime power, peeled once. -/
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

/-- sigma (B*M) ≥ sigma B * M. -/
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

private lemma concludeTop {B K L S M s h : ℕ}
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 53 ≤ s)
    (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 54*L ≤ 52*S)
    (big : (s+2)*L ≤ S*M)
    (hfull : ∀ z : Finset ℕ, (∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z) → K+2*L ≤ wt z → S*M ≤ wt z)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B ∧ d < B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*(B*M*s^h)+E = sig (B*M*s^h) → hits b E)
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
  -- maximal band among proper divisors of m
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
  have full := hfull z closed (wi.trans (maxz b hmc))
  -- every proper divisor of m is in z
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
  -- P ≥ S*M
  have PSM : S*M ≤ P := by
    have := sig_ge B M mp Bpos
    have h2 := Nat.mul_le_mul_right M hS
    rw [add_mul] at h2
    change sig (B*M) = P + B*M at hsm
    omega
  -- excess
  set n := B*M*s^h with hn
  set Q := ∑ i ∈ n.properDivisors, i with hQ
  have abund : n < Q := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_lt abund
  -- hE : Q = n + E + 1
  set E1 := E+1 with hE1
  have sign : sig n = 2*n + E1 := by rw [sig_eq]; omega
  -- deficiency of n' = m * s^(h-1)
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
  -- representation of E1 by proper divisors of n
  have mdvd : B*M ∣ n := ⟨s^(h'+1), by rw [hn]⟩
  have pd_m_sub : m.properDivisors ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans xd mdvd, lt_trans xl mn⟩
  have rep : ∃ w ⊆ n.properDivisors, wt w = E1 := by
    by_cases c1 : E1 < L
    · obtain ⟨w,hw',e⟩ := small E1 (by omega) c1 sign.symm
      exact ⟨w, hw'.trans (bsub.trans pd_m_sub), e⟩
    by_cases c2 : E1 + L ≤ P
    · obtain ⟨w,hw',e⟩ := bandP E1 (by omega) (by rw [wP]; exact c2)
      exact ⟨w, hw'.trans pd_m_sub, e⟩
    -- large case: E1 = x + s*y
    push_neg at c1 c2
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
        -- s*y0 ≤ P + m + L ≤ s*(P - L)
        have m_le : B*M + 54*L ≤ 52*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (54*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 54*L)*M = B*M + 54*L*M := by ring
          have : 52*S*M = 52*(S*M) := by ring
          omega
        by_contra hc
        push_neg at hc
        -- P < y0 + L, so s*(P - L) < s*y0
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 53*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    set x := E1 - s*y with hx
    have xL : L ≤ x := by omega
    have xP : x + L ≤ P := by omega
    obtain ⟨X,hX,eX⟩ := bandP x xL (by rw [wP]; omega)
    obtain ⟨Y,hY,eY⟩ := bandP y yL (by rw [wP]; omega)
    let Ys := Y.image (fun d => s*d)
    have disj : Disjoint X Ys := by
      rw [Finset.disjoint_left]
      intro a ha hb'
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hb'
      obtain ⟨ad,_⟩ := Nat.mem_properDivisors.mp (hX ha)
      have : s ∣ B*M := dvd_trans (dvd_mul_right s d) ad
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm cop) this
      exact sP.one_lt.ne' this
    have wYs : wt Ys = s * wt Y := by
      unfold wt
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left spos h), Finset.mul_sum]
    refine ⟨X ∪ Ys, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with h1|h1
      · exact pd_m_sub (hX h1)
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hY hd)
        refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
        · rw [hn, pow_succ]
          exact dvd_trans (Nat.mul_dvd_mul (dvd_refl s) dd) ⟨s^h', by ring⟩
        · rw [nn]
          have : s*d < s*(B*M) := Nat.mul_lt_mul_of_pos_left dl spos
          have : s*(B*M) ≤ n'*s := by
            rw [hn', mul_comm]
            exact Nat.mul_le_mul_right s (Nat.le_mul_of_pos_right _ (by positivity))
          omega
    · show wt (X ∪ Ys) = E1
      rw [show wt (X ∪ Ys) = wt X + wt Ys from Finset.sum_union disj, wYs, eX, eY]
      omega
  obtain ⟨w,hw',e⟩ := rep
  apply hw.2
  refine ⟨np, n.properDivisors \ w, sdiff_subset, ?_⟩
  have eq := sum_sdiff (f := fun i => i) hw'
  unfold wt at e
  omega

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)




private lemma cop_small {x i : ℕ} (X : x.Prime) (lo : 0 < i) (hi : i < x) : i.Coprime x :=
  (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd lo h; omega)).symm

private def geo (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geo q e * q + 1

private lemma sig_pow_geo {q : ℕ} (hq : q.Prime) : ∀ e, sig (q^e) = geo q e
  | 0 => by simp [sig, geo]
  | e+1 => by rw [sig_pow_succ hq, sig_pow_geo hq e, geo]; ring

private lemma geo_mul (q : ℕ) (hq : 1 ≤ q) : ∀ e, (q - 1) * geo q e + 1 = q^(e+1)
  | 0 => by simp [geo]; omega
  | e+1 => by
    have ih := geo_mul q hq e
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q-1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    simp only [geo]
    rw [pow_succ, ← ih]; ring

private lemma pow_le_geo (q : ℕ) : ∀ e, q^e ≤ geo q e
  | 0 => by simp [geo]
  | e+1 => by
    have := pow_le_geo q e
    rw [geo, pow_succ]; nlinarith

private lemma mem_pd {x n : ℕ} (hd : x ∣ n) (hlt : x < n) : x ∈ n.properDivisors :=
  Nat.mem_properDivisors.mpr ⟨hd, hlt⟩

/-- near-perfect inequality: abundance of `m*s^h` forces `2m(s-1) < s*sig m`. -/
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
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [mul_comm A]
    have : T*s = s*T := mul_comm _ _
    omega
  have k3 : (2*m*(s-1))*T < (s*sm)*T := by
    calc (2*m*(s-1))*T = 2*(m*T)*(s-1) := by ring
      _ < sm*A*(s-1) := k1
      _ ≤ sm*(s*T) := k2
      _ = (s*sm)*T := by ring
  exact Nat.lt_of_mul_lt_mul_right k3


private def chkE (Bd m sm p E : ℕ) : Bool :=
  if 2*m ≤ sm then true else
  if 2*m ≤ p*(2*m - sm) then true else
  (decide (sm ≤ E) || ((sm - E) % (2*m - sm) != 0) || decide ((sm - E)/(2*m - sm) < p) ||
      decide (Bd ≤ m * ((sm-E)/(2*m - sm)))) &&
  (decide (sm/(2*m - sm) + 1 < p) || decide (Bd ≤ m*(sm/(2*m - sm) + 1)*(sm/(2*m - sm) + 1)) ||
      decide (sm ≤ E) || ((sm - E) % (sm/(2*m - sm) + 1) != 0) ||
      (((sm-E)/(sm/(2*m - sm) + 1) + E) % (sm/(2*m - sm) + 1) != 0))

private lemma chkE_sound {Bd m s h p E : ℕ} (sP : s.Prime) (cop : Nat.Coprime m s) (hh : 0 < h)
    (hps : p ≤ s) (top : m * s^h < Bd)
    (eqn : sig (m*s^h) = 2*(m*s^h) + E) (Epos : 0 < E)
    (defm : sig m < 2*m) (defn : sig (m*s^(h-1)) < 2*(m*s^(h-1)))
    (chk : chkE Bd m (sig m) p E = true) : False := by
  have np := nearPerfect sP cop (by omega : 2*(m*s^h) < sig (m*s^h))
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h-1, by omega⟩
  simp only [Nat.add_sub_cancel] at defn
  rw [sig_mul (Nat.Coprime.pow_right _ cop), sig_pow_succ sP] at eqn
  rw [sig_mul (Nat.Coprime.pow_right _ cop)] at defn
  set sm := sig m with hsm
  set A := sig (s^h') with hA
  set T := s^h' with hT
  have hsT : s^(h'+1) = s*T := by rw [pow_succ, mul_comm]
  rw [hsT] at eqn top
  obtain ⟨D, hD⟩ : ∃ D, 2*m = sm + D := ⟨2*m - sm, by omega⟩
  have Dpos : 0 < D := by omega
  obtain ⟨Dn, hDn⟩ : ∃ Dn, 2*(m*T) = sm*A + Dn := ⟨2*(m*T) - sm*A, by omega⟩
  have Dnpos : 0 < Dn := by omega
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s-1, by have := sP.one_lt; omega⟩
  have r1 : 1 ≤ r := by have := sP.one_lt; omega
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
  · -- h = 1
    subst h0
    have T1 : T = 1 := by rw [hT]; simp
    have A1 : A = 1 := by rw [hA, T1]; simp [sig]
    rw [T1, A1] at hDn
    have DnD : Dn = D := by omega
    rw [DnD] at s30
    rcases c1 with ((c | c) | c) | c
    · omega
    · apply c; rw [s30]; simp
    · rw [s30, Nat.mul_div_cancel _ Dpos] at c; omega
    · rw [s30, Nat.mul_div_cancel _ Dpos] at c
      rw [T1] at top; simp only [mul_one] at top; omega
  · -- h ≥ 2
    obtain ⟨h'', rfl⟩ : ∃ h'', h' = h'' + 1 := ⟨h'-1, by omega⟩
    have hA2 : A = 1 + (r+1) * sig ((r+1)^h'') := by rw [hA, sig_pow_succ sP]
    set A' := sig ((r+1)^h'') with hA'def
    set T' := (r+1)^h'' with hT'
    have hTT : T = (r+1)*T' := by rw [hT, hT', pow_succ]; ring
    have gm := geo_mul (r+1) (by omega) h''
    rw [← sig_pow_geo sP, ← hA'def, pow_succ] at gm
    simp only [Nat.add_sub_cancel] at gm
    rw [← hT'] at gm
    have A'ge : T' ≤ A' := by
      rw [hA'def, hT', sig_pow_geo sP]; exact pow_le_geo _ _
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
    · omega
    · have : m*(r+1)*(r+1) ≤ m*((r+1)*T) := by
        rw [hTT]
        have : (r+1) ≤ (r+1)*T' := Nat.le_mul_of_pos_right _ T'pos
        calc m*(r+1)*(r+1) = m*(r+1)*(r+1) := rfl
          _ ≤ m*(r+1)*((r+1)*T') := Nat.mul_le_mul_left _ this
          _ = m*((r+1)*((r+1)*T')) := by ring
      omega
    · omega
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

/-- generic exponent loop: `W*q^e < T` bound, continuation gets `F*q^e`, `S*geo q e`. -/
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

/-! ## congruence filter: 3, 5, 37, 41 ∤ sigma of a unitary part -/



private def start0 : Finset ℕ := {25,17,15,9,5,3,1}
private lemma init0 : band start0 12 := by
  intro i lo hi
  change i+12 ≤ 75 at hi
  have u : i ≤ 63 := by omega
  interval_cases i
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
  · exact ⟨{5,17},by decide,by decide⟩
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,17},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{5,9,17},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{3,5,9,17},by decide,by decide⟩
  · exact ⟨{1,3,5,9,17},by decide,by decide⟩
  · exact ⟨{1,3,15,17},by decide,by decide⟩
  · exact ⟨{5,15,17},by decide,by decide⟩
  · exact ⟨{1,5,15,17},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{3,5,15,17},by decide,by decide⟩
  · exact ⟨{1,3,5,15,17},by decide,by decide⟩
  · exact ⟨{1,9,15,17},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{3,9,15,17},by decide,by decide⟩
  · exact ⟨{1,3,9,15,17},by decide,by decide⟩
  · exact ⟨{5,9,15,17},by decide,by decide⟩
  · exact ⟨{1,5,9,15,17},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,17},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,17},by decide,by decide⟩
  · exact ⟨{1,3,5,17,25},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,17,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,17,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,17,25},by decide,by decide⟩
  · exact ⟨{1,3,15,17,25},by decide,by decide⟩
  · exact ⟨{5,15,17,25},by decide,by decide⟩
  · exact ⟨{1,5,15,17,25},by decide,by decide⟩

private lemma small_hits0 (E : ℕ) (h0 : 0 < E) (h1 : E < 12)
    (hE : ¬ (E = 2 ∨ E = 7 ∨ E = 11)) : hits start0 E := by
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


private def okm (x : ℕ) : Bool := x % 3 != 0 && x % 5 != 0 && x % 17 != 0

private lemma okm_true {x N E sR : ℕ} (dN : 255 ∣ N) (eq : x * sR = 2*N + E)
    (hE : E = 2) : okm x = true := by
  subst hE
  have d3 : 3 ∣ N := dvd_trans ⟨85, by norm_num⟩ dN
  have d5 : 5 ∣ N := dvd_trans ⟨51, by norm_num⟩ dN
  have d17 : 17 ∣ N := dvd_trans ⟨15, by norm_num⟩ dN
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    have h1 : 3 ∣ x * sR := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) sR
    have h2 : 3 ∣ 2*N := dvd_mul_of_dvd_right d3 2
    have h3 : 3 ∣ 2 := (Nat.dvd_add_right h2).mp (eq ▸ h1)
    omega
  · intro h
    have h1 : 5 ∣ x * sR := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) sR
    have h2 : 5 ∣ 2*N := dvd_mul_of_dvd_right d5 2
    have h3 : 5 ∣ 2 := (Nat.dvd_add_right h2).mp (eq ▸ h1)
    omega
  · intro h
    have h1 : 17 ∣ x * sR := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) sR
    have h2 : 17 ∣ 2*N := dvd_mul_of_dvd_right d17 2
    have h3 : 17 ∣ 2 := (Nat.dvd_add_right h2).mp (eq ▸ h1)
    omega

private def PL : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47]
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

private lemma sig9 : sig 9 = 13 := by
  rw [show (9:ℕ) = 3^2 by norm_num, sig_pow_geo (by norm_num : Nat.Prime 3)]
  decide
private lemma sig289 : sig 289 = 307 := by
  rw [show (289:ℕ) = 17^2 by norm_num, sig_pow_geo (by norm_num : Nat.Prime 17)]
  decide
private lemma sig65025 : sig 65025 = 123721 := by
  have c1 : Nat.Coprime 9 25 := by norm_num
  have c2 : Nat.Coprime (9*25) 289 := by norm_num
  rw [show (65025:ℕ) = 9*25*289 by norm_num, sig_mul c2, sig_mul c1, sig9,
      show (25:ℕ) = 5^2 by norm_num, sig_pow_geo (by norm_num : Nat.Prime 5), sig289]
  decide

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h; have := sig_eq d; omega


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

/-! ## prime loop over one residue class mod 6, with cap -/

private def pL (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => if decide (cap ≤ p) || decide (sc*p^(j+2) ≤ 2*c*(p-1)^(j+2)) || decide (Bd ≤ c*p^(j+2))
      then true
      else (Nat.gcd p 102481630431415235 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !okm sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL Bd c sc j k cap f (p+6)

private def Concl (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 49 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 102481630431415235 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!okm (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl Bd c sc j k p

private lemma pL_sound {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL Bd c sc j k cap f y = true → 49 ≤ y → Cover Bd c sc j k cap y := by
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
      rcases Nat.eq_or_lt_of_le hp with rfl | hlt
      · right
        rcases h.1 with g | g
        · left; exact g
        · right
          intro i hi
          exact eLoop_sound (k := fun c' sc' => !okm sc' || k c' sc' (y+2)) (by omega) 80 1 g i hi
      · have := ih (y+6) h.2 (by omega) p (by omega) hpc (by omega)
        unfold Concl at this
        rcases this with ⟨x, h1, h2, h3⟩ | h4
        · left; exact ⟨x, h1, h2, h3⟩
        · right; exact h4

private lemma glue {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} {y z : ℕ}
    (hz : z % 6 = y % 6) (h1 : Cover Bd c sc j k z y) (h2 : Cover Bd c sc j k cap z) :
    Cover Bd c sc j k cap y := by
  intro p hp hpc hmod
  by_cases hpz : p < z
  · exact h1 p hp hpz hmod
  · exact h2 p (by omega) hpc (by omega)

/-! ## the search -/

private def st (r p0 c sc : ℕ) : ℕ :=
  max p0 (sc/(2*c-sc)+1) + (r + 6 - max p0 (sc/(2*c-sc)+1) % 6) % 6

private def leafB (Bd c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || chkE Bd c sc p0 2

private def step (Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pL Bd c sc j g Bd 3000 (st 1 p0 c sc) && pL Bd c sc j g Bd 3000 (st 5 p0 c sc))

private def srch (Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => leafB Bd
  | j+1 => step Bd (srch Bd j) j

private def Good (Bd E j : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → 49 ≤ p0 → 0 < c → 255 ∣ c → Nat.Coprime c R →
    Rest j p0 R → c*R < Bd → sig (c*R) = 2*(c*R) + E →
    (∀ d ∈ (c*R).properDivisors, sig d < 2*d) → False

private lemma leaf_good {Bd E : ℕ} (hE : E = 2) : Good Bd E 0 (leafB Bd) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [Rest] at hR
  obtain ⟨s, h, sP, hps, hh, rfl⟩ := hR
  have s2 := sP.two_le
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have defm : sig c < 2*c := defi c (mem_pd (dvd_mul_right c _) (by nlinarith))
  have cs : Nat.Coprime c s := Nat.Coprime.coprime_dvd_right (dvd_pow_self s (by omega)) cop
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h-1, by omega⟩
  have defn : sig (c*s^(h'+1-1)) < 2*(c*s^(h'+1-1)) := by
    simp only [Nat.add_sub_cancel]
    apply defi
    apply mem_pd
    · exact mul_dvd_mul_left c (pow_dvd_pow s (by omega))
    · have : c*s^h' * 1 < c*s^h' * s := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      rw [pow_succ, ← mul_assoc]; simpa using this
  simp only [leafB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | h2
  · omega
  · subst hE
    exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h2

private lemma step_core {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 2)
    (hg : Good Bd E j g) {c p0 R : ℕ}
    (cov1 : Cover Bd c (sig c) j g Bd (st 1 p0 c (sig c)))
    (cov5 : Cover Bd c (sig c) j g Bd (st 5 p0 c (sig c)))
    (hp0 : 49 ≤ p0) (cpos : 0 < c) (dc : 255 ∣ c) (cop : Nat.Coprime c R)
    (hR : Rest (j+1) p0 R) (top : c*R < Bd) (eqn : sig (c*R) = 2*(c*R) + E)
    (defi : ∀ d ∈ (c*R).properDivisors, sig d < 2*d) : False := by
  simp only [Rest] at hR
  obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := hR
  have R'ge := rest_ge j (p+2) R' hR'
  have p2 := pP.two_le
  have pR'1 : p+2 ≤ (p+2)^(j+1) := Nat.le_self_pow (by omega) _
  have pe1 : p ≤ p^e := Nat.le_self_pow (by omega) p
  set sc := sig c with hsc
  have bigR : 2*p ≤ p^e*R' := by nlinarith
  have defm : sc < 2*c := defi c (mem_pd (dvd_mul_right c _) (by nlinarith))
  have copp : Nat.Coprime c p :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) R') cop
  have hjump : sc/(2*c - sc) + 1 ≤ p := by
    by_contra hlt
    push Not at hlt
    obtain ⟨D, hD⟩ : ∃ D, 2*c = sc + D := ⟨2*c - sc, by omega⟩
    rw [show 2*c - sc = D by omega] at hlt
    have hpD : p*D ≤ sc := by
      have h1 := Nat.div_mul_le_self sc D
      have h2 : p*D ≤ (sc/D)*D := Nat.mul_le_mul_right _ (by omega)
      omega
    have dcp : sig (c*p) < 2*(c*p) := by
      apply defi
      apply mem_pd (mul_dvd_mul_left c (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) R'))
      have : p < p^e*R' := by omega
      exact Nat.mul_lt_mul_of_pos_left this cpos
    rw [sig_mul copp, sig_prime pP] at dcp
    change sc * (1+p) < 2*(c*p) at dcp
    have e1 : 2*(c*p) = sc*p + p*D := by rw [show 2*(c*p) = (2*c)*p by ring, hD]; ring
    have e2 : sc*(1+p) = sc + sc*p := by ring
    omega
  have p6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : ¬ 2 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pP).mp hd; omega
    have h3 : ¬ 3 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pP).mp hd; omega
    omega
  have pBd : p < Bd := by
    have : p ≤ c*(p^e*R') := by nlinarith
    omega
  have hmx : max p0 (sc/(2*c - sc) + 1) ≤ p := max_le hp hjump
  have conc : Concl Bd c sc j g p := by
    rcases p6 with h | h
    · exact cov1 p (by unfold st; omega) pBd (by unfold st; omega)
    · exact cov5 p (by unfold st; omega) pBd (by unfold st; omega)
  unfold Concl at conc
  rcases conc with ⟨x, hx1, hx2, hx3 | hx3⟩ | hg' | hloop
  · -- abundancy cutoff
    have rs : sig (p^e*R') * (x-1)^(j+2) ≤ x^(j+2) * (p^e*R') :=
      rest_sig (j+1) p (p^e*R') (rest_succ pP le_rfl he hR') x (by omega) hx2
    have Ypos : 0 < (x-1)^(j+2) := pow_pos (by omega) _
    have e1 : sig (c*(p^e*R')) = sc * sig (p^e*R') := sig_mul cop
    have k1 : sc * sig (p^e*R') * (x-1)^(j+2) ≤ sc * (x^(j+2) * (p^e*R')) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left sc rs
    have k2 : sc * (x^(j+2) * (p^e*R')) ≤ 2*c*(x-1)^(j+2)*(p^e*R') := by
      have := Nat.mul_le_mul_right (p^e*R') hx3
      calc sc * (x^(j+2) * (p^e*R')) = sc*x^(j+2)*(p^e*R') := by ring
        _ ≤ 2*c*(x-1)^(j+2)*(p^e*R') := this
    have k3 : (2*(c*(p^e*R')) + E) * (x-1)^(j+2) ≤ 2*c*(x-1)^(j+2)*(p^e*R') := by
      rw [← eqn, e1]; exact k1.trans k2
    have k4 : (2*(c*(p^e*R')) + E) * (x-1)^(j+2)
        = 2*c*(x-1)^(j+2)*(p^e*R') + E*(x-1)^(j+2) := by ring
    have k5 : 0 < E*(x-1)^(j+2) := Nat.mul_pos (by omega) Ypos
    omega
  · -- size cutoff
    have a1 : x^(j+1) ≤ R' := (Nat.pow_le_pow_left (by omega : x ≤ p+2) _).trans R'ge
    have a2 : x ≤ p^e := hx2.trans pe1
    have a3 : x^(j+2) ≤ p^e*R' := by
      rw [show x^(j+2) = x * x^(j+1) by ring]; exact Nat.mul_le_mul a2 a1
    have := Nat.mul_le_mul_left c a3
    omega
  · exact hg' (cop_PRM pP (by omega))
  · obtain ⟨i, rfl⟩ : ∃ i, e = 1 + i := ⟨e - 1, by omega⟩
    have hb : c*(p+2)^(j+1)*p^(1+i) < Bd := by
      have h1 : (p+2)^(j+1)*p^(1+i) ≤ p^(1+i)*R' := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ R'ge
      have h2 := Nat.mul_le_mul_left c h1
      calc c*(p+2)^(j+1)*p^(1+i) = c*((p+2)^(j+1)*p^(1+i)) := by ring
        _ ≤ c*(p^(1+i)*R') := h2
        _ < Bd := top
    have hl := hloop i hb
    have copp' : Nat.Coprime c (p^(1+i)) := Nat.Coprime.pow_right _ copp
    have copR' : Nat.Coprime (p^(1+i)) R' := Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
    have cop2 : Nat.Coprime (c*p^(1+i)) R' :=
      Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_right (dvd_mul_left R' _) cop) copR'
    have hsig : sig (c*p^(1+i)) = sc * geo p (1+i) := by rw [sig_mul copp', sig_pow_geo pP]
    have hN : c*(p^(1+i)*R') = c*p^(1+i)*R' := by ring
    rw [hN] at top eqn defi
    have hok : okm (sc * geo p (1+i)) = true := by
      apply okm_true (N := c*p^(1+i)*R') (sR := sig R')
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dc _) _) _ hE
      rw [← hsig, ← sig_mul cop2]; exact eqn
    rw [hok] at hl
    simp only [Bool.not_true, Bool.false_or] at hl
    rw [← hsig] at hl
    exact hg (c*p^(1+i)) (p+2) R' hl (by omega) (Nat.mul_pos cpos (pow_pos pP.pos _))
      (dvd_mul_of_dvd_left dc _) cop2 hR' top eqn defi

private lemma step_good {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 2)
    (hg : Good Bd E j g) : Good Bd E (j+1) (step Bd g j) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hR2 := rest_ge (j+1) p0 R hR
  have hp0p : p0 ≤ p0^(j+1+1) := Nat.le_self_pow (by omega) _
  rcases hs with hs | ⟨h1, h5⟩
  · have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith))
    omega
  · have st1 : 49 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : 49 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    exact step_core hE hg (pL_sound 3000 _ h1 st1) (pL_sound 3000 _ h5 st5)
      hp0 cpos dc cop hR top eqn defi

private lemma srch_good {Bd E : ℕ} (hE : E = 2) : ∀ j, Good Bd E j (srch Bd j)
  | 0 => leaf_good hE
  | j+1 => step_good hE (srch_good hE j)


private lemma even_exp_of_odd_sig {a E R : ℕ} (hR : Rest 5 53 R)
    (heq : sig (9*5^(2+a)*289*R) = 2*(9*5^(2+a)*289*R) + E)
    (hEo : Odd E) :
    53^2 * 59^2 * 61^2 * 67^2 * 71^2 * 73^2 ≤ R := by
  have cpR : ∀ q, q.Prime → q < 53 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 5 53 R hR q hq hlt)
  have hodd_sig : Odd (sig (9*5^(2+a)*289*R)) := by
    rw [heq]; obtain ⟨k, rfl⟩ := hEo
    exact ⟨9*5^(2+a)*289*R + k, by ring⟩
  have hsig_eq : sig (9*5^(2+a)*289*R) = sig 9 * sig (5^(2+a)) * sig 289 * sig R := by
    have c1 : Nat.Coprime 9 (5^(2+a)) := Nat.Coprime.pow_right _ (by norm_num)
    have c2 : Nat.Coprime (9*5^(2+a)) 289 :=
      Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))
    have c3 : Nat.Coprime (9*5^(2+a)*289) R :=
      Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cpR 3 (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
        (by rw [show (289:ℕ)=17^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cpR 17 (by norm_num) (by norm_num)))
    rw [sig_mul c3, sig_mul c2, sig_mul c1]
  rw [hsig_eq] at hodd_sig
  have oR : Odd (sig R) := (Nat.odd_mul.mp hodd_sig).2
  simp only [Rest] at hR
  obtain ⟨p1, e1, R1, P1, hp1, he1, hR1, rfl⟩ := hR
  obtain ⟨p2, e2, R2, P2, hp2, he2, hR2, rfl⟩ := hR1
  obtain ⟨p3, e3, R3, P3, hp3, he3, hR3, rfl⟩ := hR2
  obtain ⟨p4, e4, R4, P4, hp4, he4, hR4, rfl⟩ := hR3
  obtain ⟨p5, e5, R5, P5, hp5, he5, hR5, rfl⟩ := hR4
  obtain ⟨p6, e6, P6, hp6, he6, rfl⟩ := hR5
  have odd_p : ∀ {p}, p.Prime → 53 ≤ p → Odd p := fun hp h => hp.odd_of_ne_two (by omega)
  have o1 : Nat.Coprime (p1^e1) (p2^e2 * (p3^e3 * (p4^e4 * (p5^e5 * p6^e6)))) := by
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes P1 P2).mpr (by omega)))
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes P1 P3).mpr (by omega)))
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes P1 P4).mpr (by omega)))
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes P1 P5).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P1 P6).mpr (by omega))))))
  have o2 : Nat.Coprime (p2^e2) (p3^e3 * (p4^e4 * (p5^e5 * p6^e6))) := by
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes P2 P3).mpr (by omega)))
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes P2 P4).mpr (by omega)))
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes P2 P5).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P2 P6).mpr (by omega)))))
  have o3 : Nat.Coprime (p3^e3) (p4^e4 * (p5^e5 * p6^e6)) := by
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes P3 P4).mpr (by omega)))
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes P3 P5).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P3 P6).mpr (by omega))))
  have o4 : Nat.Coprime (p4^e4) (p5^e5 * p6^e6) := by
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes P4 P5).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P4 P6).mpr (by omega)))
  have o5 : Nat.Coprime (p5^e5) (p6^e6) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ ((Nat.coprime_primes P5 P6).mpr (by omega)))
  rw [sig_mul o1, sig_mul o2, sig_mul o3, sig_mul o4, sig_mul o5] at oR
  have hs1 := (Nat.odd_mul.mp oR).1
  have hr1 := (Nat.odd_mul.mp oR).2
  have hs2 := (Nat.odd_mul.mp hr1).1
  have hr2 := (Nat.odd_mul.mp hr1).2
  have hs3 := (Nat.odd_mul.mp hr2).1
  have hr3 := (Nat.odd_mul.mp hr2).2
  have hs4 := (Nat.odd_mul.mp hr3).1
  have hr4 := (Nat.odd_mul.mp hr3).2
  have hs5 := (Nat.odd_mul.mp hr4).1
  have hs6 := (Nat.odd_mul.mp hr4).2
  have ge_two : ∀ {p e}, p.Prime → 53 ≤ p → 0 < e → Odd (sig (p^e)) → 2 ≤ e := by
    intro p e hp h53 he hso
    by_contra hlt
    have he1 : e = 1 := by omega
    subst he1; rw [pow_one, sig_prime hp] at hso
    obtain ⟨k, rfl⟩ := odd_p hp h53
    obtain ⟨m, hm⟩ := hso; omega
  have ge1 : 2 ≤ e1 := ge_two P1 hp1 he1 hs1
  have ge2 : 2 ≤ e2 := ge_two P2 (by omega) he2 hs2
  have ge3 : 2 ≤ e3 := ge_two P3 (by omega) he3 hs3
  have ge4 : 2 ≤ e4 := ge_two P4 (by omega) he4 hs4
  have ge5 : 2 ≤ e5 := ge_two P5 (by omega) he5 hs5
  have ge6 : 2 ≤ e6 := ge_two P6 (by omega) he6 hs6
  have h1 : 53 ≤ p1 := hp1
  have h2 : 59 ≤ p2 := by
    by_contra hlt; interval_cases p2 <;> try omega
    all_goals norm_num at P2
  have h3 : 61 ≤ p3 := by
    by_contra hlt; interval_cases p3 <;> try omega
    all_goals norm_num at P3
  have h4 : 67 ≤ p4 := by
    by_contra hlt; interval_cases p4 <;> try omega
    all_goals norm_num at P4
  have h5 : 71 ≤ p5 := by
    by_contra hlt; interval_cases p5 <;> try omega
    all_goals norm_num at P5
  have h6 : 73 ≤ p6 := by
    by_contra hlt; interval_cases p6 <;> try omega
    all_goals norm_num at P6
  have q1 : 53^2 ≤ p1^e1 := le_trans (Nat.pow_le_pow_left h1 2) (Nat.pow_le_pow_right P1.pos ge1)
  have q2 : 59^2 ≤ p2^e2 := le_trans (Nat.pow_le_pow_left h2 2) (Nat.pow_le_pow_right P2.pos ge2)
  have q3 : 61^2 ≤ p3^e3 := le_trans (Nat.pow_le_pow_left h3 2) (Nat.pow_le_pow_right P3.pos ge3)
  have q4 : 67^2 ≤ p4^e4 := le_trans (Nat.pow_le_pow_left h4 2) (Nat.pow_le_pow_right P4.pos ge4)
  have q5 : 71^2 ≤ p5^e5 := le_trans (Nat.pow_le_pow_left h5 2) (Nat.pow_le_pow_right P5.pos ge5)
  have q6 : 73^2 ≤ p6^e6 := le_trans (Nat.pow_le_pow_left h6 2) (Nat.pow_le_pow_right P6.pos ge6)
  have hmul := Nat.mul_le_mul q1 (Nat.mul_le_mul q2 (Nat.mul_le_mul q3 (Nat.mul_le_mul q4 (Nat.mul_le_mul q5 q6))))
  simpa [mul_assoc] using hmul



set_option maxHeartbeats 0 in
private lemma srch_e5_2 : srch (10^21) 5 (9*5^2*289) (13*geo 5 2*307) 53 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_e5_4 : srch (10^21) 5 (9*5^4*289) (13*geo 5 4*307) 53 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_e5_6 : srch (10^21) 5 (9*5^6*289) (13*geo 5 6*307) 53 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_e5_8 : srch (10^21) 5 (9*5^8*289) (13*geo 5 8*307) 53 = true := by decide +kernel

private lemma excl_even {a R : ℕ} (hR : Rest 5 53 R)
    (top : 9*5^(2+a)*289*R < 10^21)
    (eqn : sig (9*5^(2+a)*289*R) = 2*(9*5^(2+a)*289*R) + 2)
    (defi : ∀ d ∈ (9*5^(2+a)*289*R).properDivisors, sig d < 2*d) : False := by
  have cpR : ∀ q, q.Prime → q < 53 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 5 53 R hR q hq hlt)
  have c1 : Nat.Coprime 9 (5^(2+a)) := Nat.Coprime.pow_right _ (by norm_num)
  have c2 : Nat.Coprime (9*5^(2+a)) 289 :=
    Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))
  have hsig : sig (9*5^(2+a)*289) = 13*geo 5 (2+a)*307 := by
    rw [sig_mul c2, sig_mul c1, sig9, sig_pow_geo (by norm_num : Nat.Prime 5), sig289]
  have cop : Nat.Coprime (9*5^(2+a)*289) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cpR 3 (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (by rw [show (289:ℕ)=17^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cpR 17 (by norm_num) (by norm_num)))
  have dK : 255 ∣ 9*5^(2+a)*289 := by
    have h1 : 3 ∣ 9 := ⟨3, by norm_num⟩
    have h2 : 5 ∣ 5^(2+a) := dvd_pow_self 5 (by omega)
    have h3 : 17 ∣ 289 := ⟨17, by norm_num⟩
    exact dvd_trans (by norm_num : 255 ∣ 3*5*17) (Nat.mul_dvd_mul (Nat.mul_dvd_mul h1 h2) h3)
  have hok : okm (sig (9*5^(2+a)*289)) = true := by
    refine okm_true (N := 9*5^(2+a)*289*R) (sR := sig R) (dvd_mul_of_dvd_left dK R) ?_ rfl
    rw [← sig_mul cop]; exact eqn
  have Rge : 53*59*61*67*71*73 ≤ R := by
    have hR' := hR
    simp only [Rest] at hR'
    obtain ⟨p1, e1, R1, P1, hp1, he1, hR1, rfl⟩ := hR'
    obtain ⟨p2, e2, R2, P2, hp2, he2, hR2, rfl⟩ := hR1
    obtain ⟨p3, e3, R3, P3, hp3, he3, hR3, rfl⟩ := hR2
    obtain ⟨p4, e4, R4, P4, hp4, he4, hR4, rfl⟩ := hR3
    obtain ⟨p5, e5, R5, P5, hp5, he5, hR5, rfl⟩ := hR4
    obtain ⟨p6, e6, P6, hp6, he6, rfl⟩ := hR5
    have h2 : 59 ≤ p2 := by
      by_contra hlt; interval_cases p2 <;> try omega
      all_goals norm_num at P2
    have h3 : 61 ≤ p3 := by
      by_contra hlt; interval_cases p3 <;> try omega
      all_goals norm_num at P3
    have h4 : 67 ≤ p4 := by
      by_contra hlt; interval_cases p4 <;> try omega
      all_goals norm_num at P4
    have h5 : 71 ≤ p5 := by
      by_contra hlt; interval_cases p5 <;> try omega
      all_goals norm_num at P5
    have h6 : 73 ≤ p6 := by
      by_contra hlt; interval_cases p6 <;> try omega
      all_goals norm_num at P6
    have f1 : 53 ≤ p1^e1 := le_trans hp1 (Nat.le_self_pow (by omega) p1)
    have f2 : 59 ≤ p2^e2 := le_trans h2 (Nat.le_self_pow (by omega) p2)
    have f3 : 61 ≤ p3^e3 := le_trans h3 (Nat.le_self_pow (by omega) p3)
    have f4 : 67 ≤ p4^e4 := le_trans h4 (Nat.le_self_pow (by omega) p4)
    have f5 : 71 ≤ p5^e5 := le_trans h5 (Nat.le_self_pow (by omega) p5)
    have f6 : 73 ≤ p6^e6 := le_trans h6 (Nat.le_self_pow (by omega) p6)
    have hm := Nat.mul_le_mul f1 (Nat.mul_le_mul f2 (Nat.mul_le_mul f3 (Nat.mul_le_mul f4 (Nat.mul_le_mul f5 f6))))
    simpa [mul_assoc] using hm
  have ha_le : a ≤ 7 := by
    by_contra hgt
    have h5 : 5^10 ≤ 5^(2+a) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle := Nat.mul_le_mul (Nat.mul_le_mul_right 289 (Nat.mul_le_mul_left 9 h5)) Rge
    norm_num at hle top; linarith
  interval_cases a
  · exact srch_good rfl 5 _ 53 R (by rw [hsig]; exact srch_e5_2) (by norm_num) (by positivity) dK cop hR top eqn defi
  · rw [hsig] at hok; simp [okm, geo] at hok
  · exact srch_good rfl 5 _ 53 R (by rw [hsig]; exact srch_e5_4) (by norm_num) (by positivity) dK cop hR top eqn defi
  · rw [hsig] at hok; simp [okm, geo] at hok
  · exact srch_good rfl 5 _ 53 R (by rw [hsig]; exact srch_e5_6) (by norm_num) (by positivity) dK cop hR top eqn defi
  · rw [hsig] at hok; simp [okm, geo] at hok
  · exact srch_good rfl 5 _ 53 R (by rw [hsig]; exact srch_e5_8) (by norm_num) (by positivity) dK cop hR top eqn defi
  · rw [hsig] at hok; simp [okm, geo] at hok

private lemma excl_all {E a R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11) (hR : Rest 5 53 R)
    (top : 9*5^(2+a)*289*R < 10^21)
    (eqn : sig (9*5^(2+a)*289*R) = 2*(9*5^(2+a)*289*R) + E)
    (defi : ∀ d ∈ (9*5^(2+a)*289*R).properDivisors, sig d < 2*d) : False := by
  rcases hE with rfl | rfl | rfl
  · exact excl_even hR top eqn defi
  · have hge := even_exp_of_odd_sig hR eqn (by decide : Odd 7)
    have h5 : 5^2 ≤ 5^(2+a) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle := Nat.mul_le_mul (Nat.mul_le_mul_right 289 (Nat.mul_le_mul_left 9 h5)) hge
    norm_num at hle top; linarith
  · have hge := even_exp_of_odd_sig hR eqn (by decide : Odd 11)
    have h5 : 5^2 ≤ 5^(2+a) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle := Nat.mul_le_mul (Nat.mul_le_mul_right 289 (Nat.mul_le_mul_left 9 h5)) hge
    norm_num at hle top; linarith



private lemma sig_pow_ratio_le {p e a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hap : a ≤ p) :
    sig (p^e) * (a - 1) ≤ a * p^e := by
  have hgeo : sig (p^e) * (p - 1) + 1 = p^(e+1) := by
    unfold sig; rw [Nat.sum_divisors_prime_pow hp]
    induction e with
    | zero => simp; omega
    | succ e ih =>
      rw [Finset.sum_range_succ, add_mul]
      have h1 : (∑ x ∈ range (e + 1), p ^ x) * (p - 1) + p ^ (e + 1) * (p - 1) + 1 =
          ((∑ x ∈ range (e + 1), p ^ x) * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
      rw [h1, ih, add_comm, ← mul_add_one, show p - 1 + 1 = p by have := hp.pos; omega, pow_succ]
      ring
  have hle : sig (p^e) * (p - 1) ≤ p * p^e := by rw [pow_succ, mul_comm (p^e) p] at hgeo; omega
  have cross : a * (p - 1) ≥ p * (a - 1) := by
    have h1 : p * (a - 1) + p = a * p := by
      have : p * (a - 1) = (a - 1) * p := mul_comm _ _
      rw [this, ← add_one_mul, show a - 1 + 1 = a by omega]
    have h2 : a * (p - 1) + a = a * p := by
      rw [← mul_add_one, show p - 1 + 1 = p by have := hp.pos; omega]
    omega
  have hmul : sig (p^e) * (a - 1) * (p - 1) ≤ a * p^e * (p - 1) := by
    calc sig (p^e) * (a - 1) * (p - 1)
        = (sig (p^e) * (p - 1)) * (a - 1) := by ring
      _ ≤ (p * p^e) * (a - 1) := Nat.mul_le_mul_right _ hle
      _ = (p * (a - 1)) * p^e := by ring
      _ ≤ (a * (p - 1)) * p^e := Nat.mul_le_mul_right _ cross
      _ = a * p^e * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by have := hp.two_le; omega)

private lemma sig_ratio_p1_ge_137 {b5 e1 e2 e3 e4 e5 e6 p1 p2 p3 p4 p5 p6 : ℕ}
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime) (P5 : p5.Prime) (P6 : p6.Prime)
    (hp1 : 137 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) :
    sig (9 * 5^b5 * 289 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6) ≤
      2 * (9 * 5^b5 * 289 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6) := by
  have cop_p : ∀ {x y : ℕ}, x.Prime → y.Prime → x < y → Nat.Coprime x y := fun hx hy hxy =>
    (Nat.coprime_primes hx hy).mpr (by omega)
  have h2 : 139 ≤ p2 := by
    by_contra hlt; interval_cases p2 <;> try omega
    all_goals norm_num at P2
  have h3 : 149 ≤ p3 := by
    by_contra hlt; interval_cases p3 <;> try omega
    all_goals norm_num at P3
  have h4 : 151 ≤ p4 := by
    by_contra hlt; interval_cases p4 <;> try omega
    all_goals norm_num at P4
  have h5 : 157 ≤ p5 := by
    by_contra hlt; interval_cases p5 <;> try omega
    all_goals norm_num at P5
  have h6 : 163 ≤ p6 := by
    by_contra hlt; interval_cases p6 <;> try omega
    all_goals norm_num at P6
  set n := 9 * 5^b5 * 289 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6 with hn
  have c5 : Nat.Coprime 9 (5^b5) := Nat.Coprime.pow_right _ (by norm_num)
  have c289 : Nat.Coprime (9 * 5^b5) 289 :=
    Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))
  have cp_pre : ∀ {q : ℕ}, q.Prime → 137 ≤ q → Nat.Coprime (9 * 5^b5 * 289) q := fun {q} hq hq' =>
    Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cop_p (by norm_num) hq (by omega)))
      (Nat.Coprime.pow_left _ (cop_p (by norm_num) hq (by omega))))
      (by rw [show (289:ℕ)=17^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cop_p (by norm_num) hq (by omega)))
  have c1 : Nat.Coprime (9 * 5^b5 * 289) (p1^e1) := Nat.Coprime.pow_right _ (cp_pre P1 hp1)
  have c2 : Nat.Coprime (9 * 5^b5 * 289 * p1^e1) (p2^e2) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (cp_pre P2 (by omega)) (Nat.Coprime.pow_left _ (cop_p P1 P2 h12)))
  have c3 : Nat.Coprime (9 * 5^b5 * 289 * p1^e1 * p2^e2) (p3^e3) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cp_pre P3 (by omega))
      (Nat.Coprime.pow_left _ (cop_p P1 P3 (by omega)))) (Nat.Coprime.pow_left _ (cop_p P2 P3 h23)))
  have c4 : Nat.Coprime (9 * 5^b5 * 289 * p1^e1 * p2^e2 * p3^e3) (p4^e4) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cp_pre P4 (by omega))
      (Nat.Coprime.pow_left _ (cop_p P1 P4 (by omega)))) (Nat.Coprime.pow_left _ (cop_p P2 P4 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P3 P4 h34)))
  have c5' : Nat.Coprime (9 * 5^b5 * 289 * p1^e1 * p2^e2 * p3^e3 * p4^e4) (p5^e5) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cp_pre P5 (by omega))
      (Nat.Coprime.pow_left _ (cop_p P1 P5 (by omega)))) (Nat.Coprime.pow_left _ (cop_p P2 P5 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P3 P5 (by omega)))) (Nat.Coprime.pow_left _ (cop_p P4 P5 h45)))
  have c6 : Nat.Coprime (9 * 5^b5 * 289 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5) (p6^e6) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cp_pre P6 (by omega))
      (Nat.Coprime.pow_left _ (cop_p P1 P6 (by omega)))) (Nat.Coprime.pow_left _ (cop_p P2 P6 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P3 P6 (by omega)))) (Nat.Coprime.pow_left _ (cop_p P4 P6 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P5 P6 h56)))
  have hsn : sig n = 13 * sig (5^b5) * 307 * sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5) * sig (p6^e6) := by
    rw [hn, sig_mul c6, sig_mul c5', sig_mul c4, sig_mul c3, sig_mul c2, sig_mul c1, sig_mul c289, sig_mul c5, sig9, sig289]
  have r5 := sig_pow_ratio_le (by norm_num : Nat.Prime 5) (by norm_num : 2 ≤ 5) (le_rfl : 5 ≤ 5) (e := b5)
  have r1 := sig_pow_ratio_le P1 (by norm_num : 2 ≤ 137) hp1 (e := e1)
  have r2 := sig_pow_ratio_le P2 (by norm_num : 2 ≤ 139) h2 (e := e2)
  have r3 := sig_pow_ratio_le P3 (by norm_num : 2 ≤ 149) h3 (e := e3)
  have r4 := sig_pow_ratio_le P4 (by norm_num : 2 ≤ 151) h4 (e := e4)
  have r5' := sig_pow_ratio_le P5 (by norm_num : 2 ≤ 157) h5 (e := e5)
  have r6 := sig_pow_ratio_le P6 (by norm_num : 2 ≤ 163) h6 (e := e6)
  set D := 4 * 136 * 138 * 148 * 150 * 156 * 162 with hD
  have hmul : sig (5^b5) * 4 * (sig (p1^e1) * 136) * (sig (p2^e2) * 138) * (sig (p3^e3) * 148) *
      (sig (p4^e4) * 150) * (sig (p5^e5) * 156) * (sig (p6^e6) * 162) ≤
      (5 * 5^b5) * (137 * p1^e1) * (139 * p2^e2) * (149 * p3^e3) * (151 * p4^e4) * (157 * p5^e5) * (163 * p6^e6) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r5 r1) r2) r3) r4) r5') r6
  have hbound : 13 * 307 * 5 * 137 * 139 * 149 * 151 * 157 * 163 ≤ 2 * 9 * 289 * D := by rw [hD]; norm_num
  have hprod : sig n * D ≤ (2 * n) * D := by
    calc sig n * D
        = 13 * 307 * (sig (5^b5) * 4 * (sig (p1^e1) * 136) * (sig (p2^e2) * 138) * (sig (p3^e3) * 148) *
            (sig (p4^e4) * 150) * (sig (p5^e5) * 156) * (sig (p6^e6) * 162)) := by rw [hsn, hD]; ring
      _ ≤ 13 * 307 * ((5 * 5^b5) * (137 * p1^e1) * (139 * p2^e2) * (149 * p3^e3) *
            (151 * p4^e4) * (157 * p5^e5) * (163 * p6^e6)) := Nat.mul_le_mul_left _ hmul
      _ = (13 * 307 * 5 * 137 * 139 * 149 * 151 * 157 * 163) * (5^b5 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6) := by ring
      _ ≤ (2 * 9 * 289 * D) * (5^b5 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6) := Nat.mul_le_mul_right _ hbound
      _ = (2 * n) * D := by rw [hn]; ring
  exact Nat.le_of_mul_le_mul_right hprod (by rw [hD]; norm_num)



private def ds65025 : List ℕ := [1,3,5,9,15,17,25,45,51,75,85,153,225,255,289,425,765,867,1275,1445,2601,3825,4335,7225,13005,21675]
private lemma cert65025 : testChain 65025 17 12 58696 0 0 ds65025 = true := by decide +kernel

set_option maxHeartbeats 800000 in
private lemma box_65025 {a e1 e2 e3 e4 e5 e6 p1 p2 p3 p4 p5 p6 : ℕ}
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime) (P5 : p5.Prime) (P6 : p6.Prime)
    (hp1 : 53 ≤ p1) (hp2 : p1+2 ≤ p2) (hp3 : p2+2 ≤ p3) (hp4 : p3+2 ≤ p4) (hp5 : p4+2 ≤ p5) (hp6 : p5+2 ≤ p6)
    (ha : 2 ≤ a) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6)
    (top : 9*5^a*289*p1^e1*p2^e2*p3^e3*p4^e4*p5^e5*p6^e6 < 10^21)
    (hw : (9*5^a*289*p1^e1*p2^e2*p3^e3*p4^e4*p5^e5*p6^e6).Weird)
    (hdef : ∀ x ∈ (9*5^a*289*p1^e1*p2^e2*p3^e3*p4^e4*p5^e5*p6^e6).properDivisors, x.Deficient) : False := by
  by_cases h137 : 137 ≤ p1
  · have hsig := sig_ratio_p1_ge_137 (b5:=a) (e1:=e1) (e2:=e2) (e3:=e3) (e4:=e4) (e5:=e5) (e6:=e6) P1 P2 P3 P4 P5 P6 h137 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hab : 9*5^a*289*p1^e1*p2^e2*p3^e3*p4^e4*p5^e5*p6^e6 <
        ∑ i ∈ (9*5^a*289*p1^e1*p2^e2*p3^e3*p4^e4*p5^e5*p6^e6).properDivisors, i := hw.1
    rw [sig_eq] at hsig; omega
  have hp1_le : p1 ≤ 136 := by omega
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 + a' := ⟨a - 2, by omega⟩
  set B := 65025 with hB
  set M := 5^a'*p1^e1*p2^e2*p3^e3*p4^e4*p5^e5 with hM
  have en : 9*5^(2+a')*289*p1^e1*p2^e2*p3^e3*p4^e4*p5^e5*p6^e6 = B*M*p6^e6 := by simp only [hB, hM]; ring
  have Mpos : 0 < M := by simp only [hM]; have := P1.pos; have := P2.pos; have := P3.pos; have := P4.pos; have := P5.pos; positivity
  have hp5_le : p5 ≤ 34689 := by
    have h2 : 59 ≤ p2 := by
      by_contra hlt; interval_cases p2 <;> try omega
      all_goals norm_num at P2
    have h3 : 61 ≤ p3 := by
      by_contra hlt; interval_cases p3 <;> try omega
      all_goals norm_num at P3
    have h4 : 67 ≤ p4 := by
      by_contra hlt; interval_cases p4 <;> try omega
      all_goals norm_num at P4
    have f1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
    have f2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
    have f3 : p3 ≤ p3^e3 := Nat.le_self_pow (by omega) p3
    have f4 : p4 ≤ p4^e4 := Nat.le_self_pow (by omega) p4
    have f5 : p5 ≤ p5^e5 := Nat.le_self_pow (by omega) p5
    have f6 : p6 ≤ p6^e6 := Nat.le_self_pow (by omega) p6
    have hprod : 65025 * 53 * 59 * 61 * 67 * p5 * p5 ≤ 9*5^(2+a')*289*p1^e1*p2^e2*p3^e3*p4^e4*p5^e5*p6^e6 := by
      have h5' : 25 ≤ 5^(2+a') := by
        calc 25 = 5^2 := by norm_num
          _ ≤ 5^(2+a') := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hm1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num : 9 ≤ 9) h5') (by norm_num : 289 ≤ 289))
          (le_trans hp1 f1)) (le_trans h2 f2)) (le_trans h3 f3)) (le_trans h4 f4)) f5
      have hm2 := Nat.mul_le_mul hm1 (le_trans (by omega : p5 ≤ p6) f6)
      calc 65025 * 53 * 59 * 61 * 67 * p5 * p5
          = 9 * 25 * 289 * 53 * 59 * 61 * 67 * p5 * p5 := by norm_num
        _ ≤ 9 * 5^(2+a') * 289 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6 := by simpa [mul_assoc] using hm2
    by_contra hgt
    have : 34690 * 34690 ≤ p5 * p5 := Nat.mul_le_mul (by omega) (by omega)
    have hbig : 65025 * 53 * 59 * 61 * 67 * (34690 * 34690) ≤ 65025 * 53 * 59 * 61 * 67 * p5 * p5 := by
      calc 65025 * 53 * 59 * 61 * 67 * (34690 * 34690)
          ≤ 65025 * 53 * 59 * 61 * 67 * (p5 * p5) := Nat.mul_le_mul_left _ this
        _ = 65025 * 53 * 59 * 61 * 67 * p5 * p5 := by ring
    norm_num at hbig
    linarith
  have mx : bounded 34689 M := by
    simp only [hM]
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by omega) _)
      (bound_pwr P1 (by omega) _))
      (bound_pwr P2 (by omega) _))
      (bound_pwr P3 (by omega) _))
      (bound_pwr P4 (by omega) _))
      (bound_pwr P5 hp5_le _)
  have hfull : ∀ z : Finset ℕ, (∀ x, x ∣ B*M → x < B*M → x+2*12 ≤ wt z → x ∈ z) →
      17+2*12 ≤ wt z → 58696*M ≤ wt z := by
    intro z closed init
    obtain ⟨e1', rfl⟩ : ∃ e1', e1 = e1' + 1 := ⟨e1 - 1, by omega⟩
    set M' := 5^a'*p1^e1'*p2^e2*p3^e3*p4^e4*p5^e5 with hM'
    have hMM' : M = p1 * M' := by simp only [hM, hM', pow_succ]; ring
    have M'pos : 0 < M' := by simp only [hM']; have := P1.pos; have := P2.pos; have := P3.pos; have := P4.pos; have := P5.pos; positivity
    have mx' : bounded 34689 M' := by
      rw [hMM'] at mx
      intro q hq hd; exact mx q hq (dvd_mul_of_dvd_right hd p1)
    have base1 : 58696 ≤ wt z := by
      have := chain closed (one_dvd M) (by norm_num) Mpos (by simpa using init) ds65025 cert65025
      simpa using this
    have step1 : 58696 * p1 ≤ wt z :=
      chain closed (hMM' ▸ dvd_mul_right p1 M') P1.pos Mpos (by omega) ds65025 cert65025
    suffices ∀ u, u ∣ M' → 58696 * (p1 * u) ≤ wt z by
      rw [hMM']; exact this M' (dvd_refl _)
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro hu
      have up := Nat.pos_of_dvd_of_pos hu M'pos
      have dv : p1 * u ∣ M := by rw [hMM']; exact Nat.mul_dvd_mul_left p1 hu
      refine chain closed dv (by have := P1.pos; positivity) Mpos ?_ ds65025 cert65025
      by_cases one : u = 1
      · subst one; rw [mul_one]; omega
      obtain ⟨p, pr, pd⟩ := Nat.exists_prime_and_dvd one
      have lim := mx' p pr (dvd_trans pd hu)
      obtain ⟨w, rfl⟩ := pd
      have wp := Nat.pos_of_mul_pos_left up
      have wl : w < p * w := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt wp
      have sm := ih w wl (dvd_trans (dvd_mul_left _ _) hu)
      have dv_pw : p * w ∣ M := by
        rw [hMM']; exact dvd_mul_of_dvd_right hu p1
      have step_pw : 58696 * (p * w) ≤ wt z := by
        refine chain closed dv_pw (by have := pr.pos; positivity) Mpos ?_ ds65025 cert65025
        have h17p : 17 * p + 2 * 12 ≤ 58696 * p1 := by omega
        have hw1 : 1 ≤ w := wp
        calc 17 * (p * w) + 2 * 12
            = (17 * p) * w + 2 * 12 := by ring
          _ ≤ (17 * p) * w + (2 * 12) * w := Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (2 * 12) hw1) _
          _ = (17 * p + 2 * 12) * w := by ring
          _ ≤ (58696 * p1) * w := Nat.mul_le_mul_right w h17p
          _ = 58696 * (p1 * w) := by ring
          _ ≤ wt z := sm
      have h17p1 : 17 * p1 + 2 * 12 ≤ 58696 := by omega
      have hpw1 : 1 ≤ p * w := Nat.one_le_iff_ne_zero.mpr (by have := pr.pos; positivity)
      calc 17 * (p1 * (p * w)) + 2 * 12
          = (17 * p1) * (p * w) + 2 * 12 := by ring
        _ ≤ (17 * p1) * (p * w) + (2 * 12) * (p * w) := Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (2 * 12) hpw1) _
        _ = (17 * p1 + 2 * 12) * (p * w) := by ring
        _ ≤ 58696 * (p * w) := Nat.mul_le_mul_right (p * w) h17p1
        _ ≤ wt z := step_pw
  have oP : ∀ {q}, q.Prime → 53 ≤ q → Odd q := fun hq h => hq.odd_of_ne_two (by omega)
  have cp : ∀ {q}, q.Prime → q < p6 → Nat.Coprime q p6 := fun hq hlt => (Nat.coprime_primes hq P6).mpr (by omega)
  have cop : Nat.Coprime (B*M) p6 := by
    rw [show B*M = 3^2*5^2*17^2*(5^a'*p1^e1*p2^e2*p3^e3*p4^e4*p5^e5) by simp only [hB, hM]; ring]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left 2 (cp (by norm_num) (by omega)))
        (Nat.Coprime.pow_left 2 (cp (by norm_num) (by omega))))
        (Nat.Coprime.pow_left 2 (cp (by norm_num) (by omega))))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left _ (cp (by norm_num) (by omega)))
        (Nat.Coprime.pow_left _ (cp P1 (by omega))))
        (Nat.Coprime.pow_left _ (cp P2 (by omega))))
        (Nat.Coprime.pow_left _ (cp P3 (by omega))))
        (Nat.Coprime.pow_left _ (cp P4 (by omega))))
        (Nat.Coprime.pow_left _ (cp P5 (by omega))))
  have oddm : Odd (B*M) := by
    rw [hB, hM]
    exact Odd.mul (by norm_num : Odd 65025)
      (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul
        (Odd.pow (by decide)) (Odd.pow (oP P1 hp1))) (Odd.pow (oP P2 (by omega))))
        (Odd.pow (oP P3 (by omega)))) (Odd.pow (oP P4 (by omega)))) (Odd.pow (oP P5 (by omega))))
  have big : (p6+2)*12 ≤ 58696*M := by
    have f1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
    have f2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
    have f3 : p3 ≤ p3^e3 := Nat.le_self_pow (by omega) p3
    have f4 : p4 ≤ p4^e4 := Nat.le_self_pow (by omega) p4
    have f5 : p5 ≤ p5^e5 := Nat.le_self_pow (by omega) p5
    have f6 : p6 ≤ p6^e6 := Nat.le_self_pow (by omega) p6
    have h2 : 59 ≤ p2 := by
      by_contra hlt; interval_cases p2 <;> try omega
      all_goals norm_num at P2
    have h3 : 61 ≤ p3 := by
      by_contra hlt; interval_cases p3 <;> try omega
      all_goals norm_num at P3
    have h4 : 67 ≤ p4 := by
      by_contra hlt; interval_cases p4 <;> try omega
      all_goals norm_num at P4
    have h5 : 71 ≤ p5 := by
      by_contra hlt; interval_cases p5 <;> try omega
      all_goals norm_num at P5
    have Mge : 53*59*61*67*71 ≤ M := by
      have hm1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (le_trans hp1 f1) (le_trans h2 f2)) (le_trans h3 f3)) (le_trans h4 f4)) (le_trans h5 f5)
      have h1 : 1 ≤ 5^a' := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc 53*59*61*67*71 ≤ p1^e1*p2^e2*p3^e3*p4^e4*p5^e5 := by simpa [mul_assoc] using hm1
        _ = 1 * (p1^e1*p2^e2*p3^e3*p4^e4*p5^e5) := by ring
        _ ≤ 5^a' * (p1^e1*p2^e2*p3^e3*p4^e4*p5^e5) := Nat.mul_le_mul_right _ h1
        _ = M := by simp only [hM]; ring
    have hs_le : B*M*p6 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left (B*M) f6) (by rwa [← en])
    have hp6_ub : p6 ≤ 16948403 := by
      by_contra hgt
      have : 65025 * (53*59*61*67*71) * 16948404 ≤ B*M*p6 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left B Mge) (by omega)
      rw [hB] at this
      norm_num at this hs_le
      have hBM_eq : 65025 * M * p6 = B * M * p6 := by rw [hB]
      linarith
    have : 58696 * (53*59*61*67*71) ≤ 58696 * M := Nat.mul_le_mul_left _ Mge
    norm_num at this; omega
  have small_ok : ∀ E : ℕ, 0 < E → E < 12 → 2*(B*M*p6^e6)+E = sig (B*M*p6^e6) → hits start0 E := by
    intro E h0 h1 heq
    by_cases hE : E = 2 ∨ E = 7 ∨ E = 11
    · exfalso
      have hR : Rest 5 53 (p1^e1*(p2^e2*(p3^e3*(p4^e4*(p5^e5*p6^e6))))) :=
        rest_succ P1 hp1 he1 (rest_succ P2 (by omega) he2 (rest_succ P3 (by omega) he3
          (rest_succ P4 (by omega) he4 (rest_succ P5 (by omega) he5 (rest_zero P6 (by omega) he6)))))
      have enR : 9*5^(2+a')*289*(p1^e1*(p2^e2*(p3^e3*(p4^e4*(p5^e5*p6^e6))))) = B*M*p6^e6 := by simp only [hB, hM]; ring
      exact excl_all hE hR (by rw [enR, ← en]; exact top) (by rw [enR]; exact heq.symm)
        (fun d hd => deficient_sig (hdef d (by rwa [en, ← enR])))
    · exact small_hits0 E h0 h1 hE
  exact concludeTop (B:=B) (K:=17) (L:=12) (S:=58696) (M:=M) (s:=p6) (h:=e6)
    P6 cop he6 (by omega) Mpos oddm (by norm_num)
    (by rw [hB, sig65025])
    (by rw [hB]; norm_num)
    (by rw [hB]; norm_num)
    big hfull start0
    (by intro d hd; simp only [start0, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by rw [hB]; norm_num, by rw [hB]; norm_num⟩)
    init0
    (by decide)
    small_ok
    (by rwa [← en])
    (by intro x hx; exact hdef x (by rwa [en]))

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro xs ys ⟨hslots, hys, hlen⟩ ⟨_, hpair⟩
  dsimp only
  intro hlt hweird hdef
  match xs, hslots with
  | [x3, x5, x17], .cons h3 (.cons h5 (.cons h17 .nil)) =>
    match ys, hlen, hys with
    | [y1, y2, y3, y4, y5, y6], _, hy =>
      simp only [List.foldr_cons, List.foldr_nil] at hy
      obtain ⟨h1lo, _, P1, _, e1pos, h2lo, _, P2, _, e2pos, h3lo, _, P3, _, e3pos,
              h4lo, _, P4, _, e4pos, h5lo, _, P5, _, e5pos, h6lo, _, P6, _, e6pos, _⟩ := hy
      rcases h3 with ⟨_, h3p, h3e, h3f⟩
      rcases h5 with ⟨_, h5p, h5e, _⟩
      rcases h17 with ⟨_, h17p, h17e, h17f⟩
      have h3e' : x3.2 = 2 := (h3f rfl).symm
      have h17e' : x17.2 = 2 := (h17f rfl).symm
      have hp1_53 : 53 ≤ y1.1 := by
        by_contra hlt'
        interval_cases y1.1 <;> try omega
        all_goals norm_num at P1
      have h3p' : x3.1 = 3 := h3p.symm
      have h5p' : x5.1 = 5 := h5p.symm
      have h17p' : x17.1 = 17 := h17p.symm
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, h3p', h3e', h5p', h17p', h17e'] at hlt hweird hdef
      norm_num at hlt hweird hdef
      have en : 9 * (5 ^ x5.2 * (289 * (y1.1 ^ y1.2 * (y2.1 ^ y2.2 * (y3.1 ^ y3.2 * (y4.1 ^ y4.2 * (y5.1 ^ y5.2 * y6.1 ^ y6.2))))))) =
          9 * 5 ^ x5.2 * 289 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2 * y5.1 ^ y5.2 * y6.1 ^ y6.2 := by ring
      rw [en] at hlt hweird hdef
      exact box_65025 P1 P2 P3 P4 P5 P6 hp1_53 h2lo h3lo h4lo h5lo h6lo h5e
        e1pos e2pos e3pos e4pos e5pos e6pos hlt hweird
        (fun d hd => hdef d (Nat.mem_properDivisors.mp hd).1 (Nat.mem_properDivisors.mp hd).2)

