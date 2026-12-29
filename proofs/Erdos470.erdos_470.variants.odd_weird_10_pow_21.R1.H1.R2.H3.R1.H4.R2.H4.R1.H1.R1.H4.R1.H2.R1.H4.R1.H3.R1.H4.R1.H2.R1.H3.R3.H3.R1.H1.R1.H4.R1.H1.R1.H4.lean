import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H4_R1_H1_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTop/srch/excl framework for [3^4, 5^(>=2), 31^(>=1), q0^(>=1)] with q0 in {73, 43}.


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

private lemma concludeTop {B K L S M W s h : ℕ}
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 55 ≤ s)
    (mx : bounded W M) (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (step : K*W+2*L ≤ S) (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 56*L ≤ 54*S)
    (big : (s+2)*L ≤ S*M)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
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
  have full := extendChain closed (wi.trans (maxz b hmc)) step ds cert mx mp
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
        have m_le : B*M + 56*L ≤ 54*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (56*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 56*L)*M = B*M + 56*L*M := by ring
          have : 54*S*M = 54*(S*M) := by ring
          omega
        by_contra hc
        push_neg at hc
        -- P < y0 + L, so s*(P - L) < s*y0
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 55*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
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



private def start : Finset ℕ := {925,675,615,555,405,369,333,225,205,185,135,123,111,81,75,45,41,37,27,25,15,9,5,3,1}
private lemma base_band : band ({27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 85 at hi
  have u : i ≤ 62 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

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

/-! ## leaf check for excess E (largest prime s ≥ p) -/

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

private def okm (q0 x : ℕ) : Bool := x % 3 != 0 && x % 5 != 0 && x % 31 != 0 && x % q0 != 0

private lemma okm_true {q0 x N E sR : ℕ} (hq0 : q0 = 73 ∨ q0 = 43) (dN : 3*5*31*q0 ∣ N)
    (eq : x * sR = 2*N + E)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) : okm q0 x = true := by
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  obtain ⟨k, rfl⟩ := dN
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro hx <;> obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx <;>
    (try rcases hq0 with rfl | rfl) <;> rw [mul_assoc] at eq <;> omega

/-! ## primes ≥ 49 are coprime to the product of the odd primes 5..47 -/

private def PL : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47]

private lemma cop_PRM {p : ℕ} (hp : p.Prime) (h : 49 ≤ p) :
    Nat.gcd p 102481630431415235 = 1 := by
  have e : PL.prod = 102481630431415235 := by decide
  rw [← e]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have hb : ∀ n ∈ PL, 0 < n ∧ n < 49 := by decide
  obtain ⟨h1, h2⟩ := hb n hn
  exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => by have := Nat.le_of_dvd h1 hd; omega)

/-! ## the remaining part: j+1 prime powers with increasing primes ≥ p0 -/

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

private def pL (q0 Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => if decide (cap ≤ p) || decide (sc*p^(j+2) ≤ 2*c*(p-1)^(j+2)) || decide (Bd ≤ c*p^(j+2))
      then true
      else (Nat.gcd p 102481630431415235 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !okm q0 sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL q0 Bd c sc j k cap f (p+6)

private def Concl (q0 Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 49 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 102481630431415235 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!okm q0 (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (q0 Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl q0 Bd c sc j k p

private lemma pL_sound {q0 Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL q0 Bd c sc j k cap f y = true → 49 ≤ y → Cover q0 Bd c sc j k cap y := by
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
          exact eLoop_sound (k := fun c' sc' => !okm q0 sc' || k c' sc' (y+2)) (by omega) 80 1 g i hi
      · have := ih (y+6) h.2 (by omega) p (by omega) hpc (by omega)
        unfold Concl at this
        rcases this with ⟨x, h1, h2, h3⟩ | h4
        · left; exact ⟨x, h1, h2, h3⟩
        · right; exact h4

private lemma glue {q0 Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} {y z : ℕ}
    (hz : z % 6 = y % 6) (h1 : Cover q0 Bd c sc j k z y) (h2 : Cover q0 Bd c sc j k cap z) :
    Cover q0 Bd c sc j k cap y := by
  intro p hp hpc hmod
  by_cases hpz : p < z
  · exact h1 p hp hpz hmod
  · exact h2 p (by omega) hpc (by omega)

/-! ## the search -/

private def st (r p0 c sc : ℕ) : ℕ :=
  max p0 (sc/(2*c-sc)+1) + (r + 6 - max p0 (sc/(2*c-sc)+1) % 6) % 6

private def leafB (Bd c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || (chkE Bd c sc p0 2 && chkE Bd c sc p0 7 && chkE Bd c sc p0 11 && chkE Bd c sc p0 22)

private def step (q0 Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pL q0 Bd c sc j g Bd 3200 (st 1 p0 c sc) && pL q0 Bd c sc j g Bd 3200 (st 5 p0 c sc))

private def srch (q0 Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => leafB Bd
  | j+1 => step q0 Bd (srch q0 Bd j) j

private def Good (q0 Bd E j : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → 49 ≤ p0 → 0 < c → 3*5*31*q0 ∣ c → Nat.Coprime c R →
    Rest j p0 R → c*R < Bd → sig (c*R) = 2*(c*R) + E →
    (∀ d ∈ (c*R).properDivisors, sig d < 2*d) → False

private lemma leaf_good {q0 Bd E : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) : Good q0 Bd E 0 (leafB Bd) := by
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
  rcases hs with hs | ⟨⟨⟨h2, h7⟩, h11⟩, h22⟩
  · omega
  · rcases hE with rfl | rfl | rfl | rfl
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h2
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h7
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h11
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h22

private lemma step_core {q0 Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hq0 : q0 = 73 ∨ q0 = 43)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
    (hg : Good q0 Bd E j g) {c p0 R : ℕ}
    (cov1 : Cover q0 Bd c (sig c) j g Bd (st 1 p0 c (sig c)))
    (cov5 : Cover q0 Bd c (sig c) j g Bd (st 5 p0 c (sig c)))
    (hp0 : 49 ≤ p0) (cpos : 0 < c) (dc : 3*5*31*q0 ∣ c) (cop : Nat.Coprime c R)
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
  have conc : Concl q0 Bd c sc j g p := by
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
    have k5 : 0 < E*(x-1)^(j+2) := Nat.mul_pos (by rcases hE with h|h|h|h <;> omega) Ypos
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
    have hok : okm q0 (sc * geo p (1+i)) = true := by
      apply okm_true hq0 (N := c*p^(1+i)*R') (sR := sig R')
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dc _) _) _ hE
      rw [← hsig, ← sig_mul cop2]; exact eqn
    rw [hok] at hl
    simp only [Bool.not_true, Bool.false_or] at hl
    rw [← hsig] at hl
    exact hg (c*p^(1+i)) (p+2) R' hl (by omega) (Nat.mul_pos cpos (pow_pos pP.pos _))
      (dvd_mul_of_dvd_left dc _) cop2 hR' top eqn defi

private lemma step_good {q0 Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hq0 : q0 = 73 ∨ q0 = 43)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
    (hg : Good q0 Bd E j g) : Good q0 Bd E (j+1) (step q0 Bd g j) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hR2 := rest_ge (j+1) p0 R hR
  have hp0p : p0 ≤ p0^(j+1+1) := Nat.le_self_pow (by omega) _
  rcases hs with hs | ⟨h1, h5⟩
  · have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith))
    omega
  · have st1 : 49 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : 49 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    exact step_core hq0 hE hg (pL_sound 3200 _ h1 st1) (pL_sound 3200 _ h5 st5)
      hp0 cpos dc cop hR top eqn defi

private lemma srch_good {q0 Bd E : ℕ} (hq0 : q0 = 73 ∨ q0 = 43)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) : ∀ j, Good q0 Bd E j (srch q0 Bd j)
  | 0 => leaf_good hE
  | j+1 => step_good hq0 hE (srch_good hq0 hE j)




/-! ## boxes [3^4, 5^(≥2), 37^(≥1), 41^(≥1), X^(≥1)] + 4 free primes ≥ P0 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega
/-! ## Shared start band for 3^4 * 5^2 * 31 -/

private def start31 : Finset ℕ := {27,25,15,9,5,3,1}

private lemma initial31 : band start31 23 := by
  unfold start31
  exact base_band

private lemma big1_a (m : ℕ) (hm : 1 ≤ m) : (m + 2) * 23 ≤ 4299793 * m := by omega
private lemma big1_b (s m : ℕ) (h1 : 4582575*(85*87*89*91)*s < 10^21)
    (h2 : 4299793*(85*87*89*91) ≤ 4299793*m) : (s+2)*23 ≤ 4299793*m := by
  have hs : s ≤ 3643517 := by
    have : 10^21 = 1000000000000000000000 := by norm_num
    nlinarith
  have hm : 59892105 ≤ m := by nlinarith
  nlinarith
private lemma big2_a (m : ℕ) (hm : 1 ≤ m) : (m + 2) * 23 ≤ 2582083 * m := by omega
private lemma big2_b (s m : ℕ) (h1 : 2699325*(99*101*103*105)*s < 10^21)
    (h2 : 2582083*(99*101*103*105) ≤ 2582083*m) : (s+2)*23 ≤ 2582083*m := by
  have hs : s ≤ 3425797 := by
    have : 10^21 = 1000000000000000000000 := by norm_num
    nlinarith
  have hm : 108139185 ≤ m := by nlinarith
  nlinarith

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide
private lemma sig31 : sig 31 = 32 := sig_prime (by norm_num : Nat.Prime 31)
private lemma sig73 : sig 73 = 74 := sig_prime (by norm_num : Nat.Prime 73)
private lemma sig43 : sig 43 = 44 := sig_prime (by norm_num : Nat.Prime 43)

private lemma sig_pow_ge_one (p e : ℕ) : 1 ≤ e → p ≤ p^e := fun he => Nat.le_self_pow (by omega) p

/-! ## Case 1: [3^4, 5^(>=2), 31^(>=1), 73^(>=1)] + 5 free primes >= 85 -/

private def chainB1 : List ℕ := [1,3,5,9,15,25,27,31,45,73,75,81,93,135,155,219,225,279,365,405,465,657,675,775,837,1095,1395,1825,1971,2025,2263,2325,2511,3285,4185,5475,5913,6789,6975,9855,11315,12555,16425,20367,20925,29565,33945,49275,56575,61101,62775,101835,147825,169725,183303,305505,509175,916515,1527525]

private lemma certB1 : testChain 4582575 39 23 4299793 0 0 chainB1 = true := by decide +kernel

private lemma sigB1 : sig 4582575 = 8882368 := by
  change sig (81*25*31*73) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*31) 73)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 31)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig31, sig73]

private def tupc1 : Bool :=
  eLoop (10^21) (81*31*73*85^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*73*85^5) 31 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*85^5) 73 F2 S2 (fun F3 S3 =>
        !okm 73 S3 || srch 73 (10^21) 4 F3 S3 85) 40 (73^1) (geo 73 1))
      40 (31^1) (geo 31 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc1_ok : tupc1 = true := by decide +kernel

private lemma excl1 {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 85 R)
    (top : 81*5^(2+x)*31^(1+y)*73^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*31^(1+y)*73^(1+z) * R)
      = 2*(81*5^(2+x)*31^(1+y)*73^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*31^(1+y)*73^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 85 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 85 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c31 : Nat.Coprime (81*5^(2+x)) (31^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c73 : Nat.Coprime (81*5^(2+x)*31^(1+y)) (73^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*31^(1+y)*73^(1+z))
      = 121*geo 5 (2+x)*geo 31 (1+y)*geo 73 (1+z) := by
    rw [sig_mul c73, sig_mul c31, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*31^(1+y)*73^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 31 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 73 (by norm_num) (by norm_num)))
  have Rge : 85^(4+1) ≤ R := rest_ge 4 85 R hR
  have p31 : 31 ≤ 31^(1+y) := Nat.le_self_pow (by omega) 31
  have p73 : 73 ≤ 73^(1+z) := Nat.le_self_pow (by omega) 73
  have t0 := tupc1_ok
  unfold tupc1 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p31) p73) Rge
    calc 81*31*73*85^5*5^(2+x) = 81*5^(2+x)*31*73*85^(4+1) := by ring
      _ ≤ 81*5^(2+x)*31^(1+y)*73^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*31^(1+y)) p73) Rge
    calc 81*5^(2+x)*73*85^5*31^(1+y) = 81*5^(2+x)*31^(1+y)*73*85^(4+1) := by ring
      _ ≤ 81*5^(2+x)*31^(1+y)*73^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*31^(1+y)*73^(1+z)) Rge
    calc 81*5^(2+x)*31^(1+y)*85^5*73^(1+z) = 81*5^(2+x)*31^(1+y)*73^(1+z)*85^(4+1) := by ring
      _ ≤ 81*5^(2+x)*31^(1+y)*73^(1+z)*R := this
      _ < 10^21 := top)
  have ok : okm 73 (sig (81*5^(2+x)*31^(1+y)*73^(1+z))) = true := by
    refine okm_true (Or.inl rfl) (N := 81*5^(2+x)*31^(1+y)*73^(1+z)*R) (sR := sig R) (by
      have d5 : 25 ∣ 5^(2+x) := Nat.pow_dvd_pow 5 (show 2 ≤ 2+x by omega)
      have d31 : 31 ∣ 31^(1+y) := dvd_pow_self 31 (by omega)
      have d73 : 73 ∣ 73^(1+z) := dvd_pow_self 73 (by omega)
      have dB : 81*25*31*73 ∣ 81*5^(2+x)*31^(1+y)*73^(1+z) :=
        mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl 81) d5) d31) d73
      have d3 : 3*5*31*73 ∣ 81*25*31*73 := by norm_num
      exact dvd_mul_of_dvd_left (d3.trans dB) R) ?_ hE
    rw [← sig_mul cop]; exact eqn
  have hsrch : srch 73 (10^21) 4 (81*5^(2+x)*31^(1+y)*73^(1+z))
      (sig (81*5^(2+x)*31^(1+y)*73^(1+z))) 85 = true := by
    rw [hsig]; rw [hsig] at ok
    rw [ok] at t3
    simpa using t3
  exact srch_good (Or.inl rfl) hE 4 _ 85 R hsrch (by norm_num) (by positivity)
    (by
      have d5 : 25 ∣ 5^(2+x) := Nat.pow_dvd_pow 5 (show 2 ≤ 2+x by omega)
      have d31 : 31 ∣ 31^(1+y) := dvd_pow_self 31 (by omega)
      have d73 : 73 ∣ 73^(1+z) := dvd_pow_self 73 (by omega)
      have dB : 81*25*31*73 ∣ 81*5^(2+x)*31^(1+y)*73^(1+z) :=
        mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl 81) d5) d31) d73
      exact (by norm_num : 3*5*31*73 ∣ 81*25*31*73).trans dB)
    cop hR top eqn defi

private lemma case1 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,4,true),(5,2,false),(31,1,false),(73,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 85) ∧ ys.length = 5 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hs, hy, hlen⟩ _ n hlt hw hdef
  obtain ⟨⟨a0,e0⟩,xs,ha0,s1,rfl⟩ := List.forall₂_cons_left_iff.mp hs
  obtain ⟨⟨a1,e1⟩,xs,ha1,s2,rfl⟩ := List.forall₂_cons_left_iff.mp s1
  obtain ⟨⟨a2,e2⟩,xs,ha2,s3,rfl⟩ := List.forall₂_cons_left_iff.mp s2
  obtain ⟨⟨a3,e3⟩,xs,ha3,s4,rfl⟩ := List.forall₂_cons_left_iff.mp s3
  obtain rfl := List.forall₂_nil_left_iff.mp s4
  obtain ⟨⟨t,dt⟩,⟨p,et⟩,⟨q,ft⟩,⟨r,gt⟩,⟨s,ht⟩,rfl⟩ :
      ∃ p1 p2 p3 p4 p5, ys = [p1, p2, p3, p4, p5] := by
    rcases ys with _ | ⟨p1, ys⟩; · simp at hlen
    rcases ys with _ | ⟨p2, ys⟩; · simp at hlen
    rcases ys with _ | ⟨p3, ys⟩; · simp at hlen
    rcases ys with _ | ⟨p4, ys⟩; · simp at hlen
    rcases ys with _ | ⟨p5, ys⟩; · simp at hlen
    rcases ys with _ | ⟨_, _⟩
    · exact ⟨p1, p2, p3, p4, p5, rfl⟩
    · simp at hlen
  have ha0' : a0 = 3 := ha0.2.1.symm; subst ha0'
  have ha1' : a1 = 5 := ha1.2.1.symm; subst ha1'
  have ha2' : a2 = 31 := ha2.2.1.symm; subst ha2'
  have ha3' : a3 = 73 := ha3.2.1.symm; subst ha3'
  have he0 : e0 = 4 := (ha0.2.2.2 rfl).symm; subst he0
  obtain ⟨x, hx⟩ : ∃ x, e1 = 2 + x := ⟨e1 - 2, by have h := ha1.2.2.1; change 2 ≤ e1 at h; omega⟩; subst hx
  obtain ⟨y, hy'⟩ : ∃ y, e2 = 1 + y := ⟨e2 - 1, by have h := ha2.2.2.1; change 1 ≤ e2 at h; omega⟩; subst hy'
  obtain ⟨z, hz'⟩ : ∃ z, e3 = 1 + z := ⟨e3 - 1, by have h := ha3.2.2.1; change 1 ≤ e3 at h; omega⟩; subst hz'
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨t85, _, T, ot, hdt, tp, _, P, op, het, pq, _, Q, oq, hft, qr, _, R, or', hgt, rs, _, S, os, hht, _⟩ := hy
  have hn : n = 81*5^(2+x)*31^(1+y)*73^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht) := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]; norm_num; ring
  have hlt' : 81*5^(2+x)*31^(1+y)*73^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht) < 10^21 := hn ▸ hlt
  have hw' : (81*5^(2+x)*31^(1+y)*73^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht)).Weird := hn ▸ hw
  have hdef' : ∀ d ∈ (81*5^(2+x)*31^(1+y)*73^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht)).properDivisors,
      d.Deficient := hn ▸ hdef
  have hM : 81*5^(2+x)*31^(1+y)*73^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht)
      = 4582575*(5^x*31^y*73^z*t^dt*p^et*q^ft*r^gt)*s^ht := by
    rw [pow_add, pow_add, pow_add]; norm_num; ring
  set M := 5^x*31^y*73^z*t^dt*p^et*q^ft*r^gt with hMdef
  have Mpos : 0 < M := by positivity
  have oddm : Odd (4582575*M) := by
    refine Odd.mul (by decide) ?_
    exact Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul
      (Odd.pow (by decide)) (Odd.pow (by decide))) (Odd.pow (by decide)))
      (Odd.pow ot)) (Odd.pow op)) (Odd.pow oq)) (Odd.pow or')
  have copMs : Nat.Coprime (4582575*M) s := by
    have cp : ∀ u, u.Prime → u < s → Nat.Coprime u s := fun u hu hlt =>
      (Nat.Prime.coprime_iff_not_dvd hu).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hu S).mp hd; omega)
    have cB : Nat.Coprime 4582575 s := by
      rw [show (4582575:ℕ) = 3^4*5^2*31*73 by norm_num]
      exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left 4 (cp 3 (by norm_num) (by omega)))
        (Nat.Coprime.pow_left 2 (cp 5 (by norm_num) (by omega))))
        (cp 31 (by norm_num) (by omega))) (cp 73 (by norm_num) (by omega))
    have cM : Nat.Coprime M s :=
      Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
          (Nat.Coprime.pow_left x (cp 5 (by norm_num) (by omega)))
          (Nat.Coprime.pow_left y (cp 31 (by norm_num) (by omega))))
          (Nat.Coprime.pow_left z (cp 73 (by norm_num) (by omega))))
          (Nat.Coprime.pow_left dt (cp t T (by omega))))
          (Nat.Coprime.pow_left et (cp p P (by omega))))
          (Nat.Coprime.pow_left ft (cp q Q (by omega))))
        (Nat.Coprime.pow_left gt (cp r R (by omega)))
    exact Nat.Coprime.mul_left cB cM
  have rW : r ≤ 37389 := by
    by_contra hc; push Not at hc
    have t1 := Nat.le_self_pow (by omega : dt ≠ 0) t
    have p1 := Nat.le_self_pow (by omega : et ≠ 0) p
    have q1 := Nat.le_self_pow (by omega : ft ≠ 0) q
    have r1 := Nat.le_self_pow (by omega : gt ≠ 0) r
    have s1 := Nat.le_self_pow (by omega : ht ≠ 0) s
    have k1 : 85*87*89*37390*37392 ≤ t*p*q*r*s := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul t85 (by omega : 87 ≤ p)) (by omega : 89 ≤ q)) (by omega : 37390 ≤ r))
        (by omega : 37392 ≤ s)
      exact this
    have k2 : t*p*q*r*s ≤ M*s^ht := by
      have : t*p*q*r*s ≤ (t^dt*p^et*q^ft*r^gt)*s^ht :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t1 p1) q1) r1) s1
      have h1 : 1 ≤ 5^x*31^y*73^z := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc t*p*q*r*s ≤ (t^dt*p^et*q^ft*r^gt)*s^ht := this
        _ = 1*(t^dt*p^et*q^ft*r^gt)*s^ht := by ring
        _ ≤ (5^x*31^y*73^z)*(t^dt*p^et*q^ft*r^gt)*s^ht := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        _ = M*s^ht := by rw [hMdef]; ring
    rw [hM] at hlt'
    have k3 : 4582575*(85*87*89*37390*37392) ≤ 4582575*M*s^ht := calc
      4582575*(85*87*89*37390*37392) ≤ 4582575*(M*s^ht) := Nat.mul_le_mul_left 4582575 (k1.trans k2)
      _ = 4582575*M*s^ht := by ring
    have k4 : 10^21 ≤ 4582575*(85*87*89*37390*37392) := by norm_num
    omega
  have mx : bounded 37389 M := by
    refine bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) x)
      (bound_pwr (by norm_num) (by norm_num) y))
      (bound_pwr (by norm_num) (by norm_num) z))
      (bound_pwr T (by omega) dt))
      (bound_pwr P (by omega) et))
      (bound_pwr Q (by omega) ft))
      (bound_pwr R rW gt)
  have big : (s+2)*23 ≤ 4299793*M := by
    have s1 := Nat.le_self_pow (by omega : ht ≠ 0) s
    have t1 := Nat.le_self_pow (by omega : dt ≠ 0) t
    have p1 := Nat.le_self_pow (by omega : et ≠ 0) p
    have q1 := Nat.le_self_pow (by omega : ft ≠ 0) q
    have r1 := Nat.le_self_pow (by omega : gt ≠ 0) r
    have hMge : 85*87*89*91 ≤ M := by
      have htpqr : 85*87*89*91 ≤ t*p*q*r :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t85 (by omega)) (by omega)) (by omega)
      have h1 : 1 ≤ 5^x*31^y*73^z := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc 85*87*89*91 ≤ t*p*q*r := htpqr
        _ ≤ t^dt*p^et*q^ft*r^gt := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t1 p1) q1) r1
        _ = 1*(t^dt*p^et*q^ft*r^gt) := by ring
        _ ≤ (5^x*31^y*73^z)*(t^dt*p^et*q^ft*r^gt) := Nat.mul_le_mul_right _ h1
        _ = M := by rw [hMdef]; ring
    by_cases hsM : s ≤ M
    · exact (Nat.mul_le_mul_right 23 (Nat.add_le_add_right hsM 2)).trans (big1_a M Mpos)
    · push Not at hsM
      rw [hM] at hlt'
      have k1 : 4582575*(85*87*89*91)*s ≤ 4582575*M*s^ht :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4582575 hMge) s1
      have k2 : 4299793*(85*87*89*91) ≤ 4299793*M := Nat.mul_le_mul_left _ hMge
      have k3 : 4582575*(85*87*89*91)*s < 10^21 := lt_of_le_of_lt k1 hlt'
      exact big1_b s M k3 k2
  have small_start : ∀ E : ℕ, 0 < E → E < 23 →
      2*(4582575*M*s^ht) + E = sig (4582575*M*s^ht) → hits start31 E := by
    intro E hE0 hE23 heq
    have hE' : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ hits start31 E := by
      have chk : ∀ i : Fin 23, 0 < i.val →
          (i.val = 2 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 22 ∨
            (start31.powerset.filter (fun u => wt u = i.val)).Nonempty) := by decide +kernel
      rcases chk ⟨E, hE23⟩ hE0 with h|h|h|h|⟨u,hu⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · obtain ⟨hsub, hwt⟩ := mem_filter.mp hu
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, mem_powerset.mp hsub, hwt⟩)))
    rcases hE' with hE | hE | hE | hE | hh
    · exfalso
      have hRest : Rest 4 85 (t^dt*p^et*q^ft*r^gt*s^ht) := by
        simpa [mul_assoc] using rest_succ T t85 hdt (rest_succ P tp het (rest_succ Q pq hft
          (rest_succ R qr hgt (rest_zero S rs hht))))
      have heq' : sig (81*5^(2+x)*31^(1+y)*73^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht))
          = 2*(81*5^(2+x)*31^(1+y)*73^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht)) + E := by
        rw [hM]; exact heq.symm
      exact excl1 (Or.inl hE) hRest hlt' heq' (fun d hd => deficient_sig (hdef' d hd))
    · exfalso
      have hRest : Rest 4 85 (t^dt*p^et*q^ft*r^gt*s^ht) := by
        simpa [mul_assoc] using rest_succ T t85 hdt (rest_succ P tp het (rest_succ Q pq hft
          (rest_succ R qr hgt (rest_zero S rs hht))))
      have heq' : sig (81*5^(2+x)*31^(1+y)*73^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht))
          = 2*(81*5^(2+x)*31^(1+y)*73^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht)) + E := by
        rw [hM]; exact heq.symm
      exact excl1 (Or.inr (Or.inl hE)) hRest hlt' heq' (fun d hd => deficient_sig (hdef' d hd))
    · exfalso
      have hRest : Rest 4 85 (t^dt*p^et*q^ft*r^gt*s^ht) := by
        simpa [mul_assoc] using rest_succ T t85 hdt (rest_succ P tp het (rest_succ Q pq hft
          (rest_succ R qr hgt (rest_zero S rs hht))))
      have heq' : sig (81*5^(2+x)*31^(1+y)*73^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht))
          = 2*(81*5^(2+x)*31^(1+y)*73^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht)) + E := by
        rw [hM]; exact heq.symm
      exact excl1 (Or.inr (Or.inr (Or.inl hE))) hRest hlt' heq' (fun d hd => deficient_sig (hdef' d hd))
    · exfalso
      have hRest : Rest 4 85 (t^dt*p^et*q^ft*r^gt*s^ht) := by
        simpa [mul_assoc] using rest_succ T t85 hdt (rest_succ P tp het (rest_succ Q pq hft
          (rest_succ R qr hgt (rest_zero S rs hht))))
      have heq' : sig (81*5^(2+x)*31^(1+y)*73^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht))
          = 2*(81*5^(2+x)*31^(1+y)*73^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht)) + E := by
        rw [hM]; exact heq.symm
      exact excl1 (Or.inr (Or.inr (Or.inr hE))) hRest hlt' heq' (fun d hd => deficient_sig (hdef' d hd))
    · exact hh
  rw [hM] at hw' hdef'
  exact concludeTop (B := 4582575) (K := 39) (L := 23) (S := 4299793) (W := 37389)
    S copMs hht (by omega) mx Mpos oddm (by norm_num) (by norm_num)
    (by rw [sigB1]) (by norm_num) (by norm_num) big chainB1 certB1
    start31 (by decide) initial31 (by decide) small_start hw' hdef'

/-! ## Case 2: [3^4, 5^(>=2), 31^(>=1), 43^(>=1)] + 5 free primes >= 99 -/

private def chainB2 : List ℕ := [1,3,5,9,15,25,27,31,43,45,75,81,93,129,135,155,215,225,279,387,405,465,645,675,775,837,1075,1161,1333,1395,1935,2025,2325,2511,3225,3483,3999,4185,5805,6665,6975,9675,11997,12555,17415,19995,20925,29025,33325,35991,59985,62775,87075,99975,107973,179955,299925,539865,899775]

private lemma certB2 : testChain 2699325 39 23 2582083 0 0 chainB2 = true := by decide +kernel

private lemma sigB2 : sig 2699325 = 5281408 := by
  change sig (81*25*31*43) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*31) 43)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 31)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig31, sig43]

private def tupc2 : Bool :=
  eLoop (10^21) (81*31*43*99^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*43*99^5) 31 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*99^5) 43 F2 S2 (fun F3 S3 =>
        !okm 43 S3 || srch 43 (10^21) 4 F3 S3 99) 40 (43^1) (geo 43 1))
      40 (31^1) (geo 31 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc2_ok : tupc2 = true := by decide +kernel

private lemma excl2 {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 99 R)
    (top : 81*5^(2+x)*31^(1+y)*43^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*31^(1+y)*43^(1+z) * R)
      = 2*(81*5^(2+x)*31^(1+y)*43^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*31^(1+y)*43^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 99 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 99 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c31 : Nat.Coprime (81*5^(2+x)) (31^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c43 : Nat.Coprime (81*5^(2+x)*31^(1+y)) (43^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*31^(1+y)*43^(1+z))
      = 121*geo 5 (2+x)*geo 31 (1+y)*geo 43 (1+z) := by
    rw [sig_mul c43, sig_mul c31, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*31^(1+y)*43^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 31 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 43 (by norm_num) (by norm_num)))
  have Rge : 99^(4+1) ≤ R := rest_ge 4 99 R hR
  have p31 : 31 ≤ 31^(1+y) := Nat.le_self_pow (by omega) 31
  have p43 : 43 ≤ 43^(1+z) := Nat.le_self_pow (by omega) 43
  have t0 := tupc2_ok
  unfold tupc2 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p31) p43) Rge
    calc 81*31*43*99^5*5^(2+x) = 81*5^(2+x)*31*43*99^(4+1) := by ring
      _ ≤ 81*5^(2+x)*31^(1+y)*43^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*31^(1+y)) p43) Rge
    calc 81*5^(2+x)*43*99^5*31^(1+y) = 81*5^(2+x)*31^(1+y)*43*99^(4+1) := by ring
      _ ≤ 81*5^(2+x)*31^(1+y)*43^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*31^(1+y)*43^(1+z)) Rge
    calc 81*5^(2+x)*31^(1+y)*99^5*43^(1+z) = 81*5^(2+x)*31^(1+y)*43^(1+z)*99^(4+1) := by ring
      _ ≤ 81*5^(2+x)*31^(1+y)*43^(1+z)*R := this
      _ < 10^21 := top)
  have ok : okm 43 (sig (81*5^(2+x)*31^(1+y)*43^(1+z))) = true := by
    refine okm_true (Or.inr rfl) (N := 81*5^(2+x)*31^(1+y)*43^(1+z)*R) (sR := sig R) (by
      have d5 : 25 ∣ 5^(2+x) := Nat.pow_dvd_pow 5 (show 2 ≤ 2+x by omega)
      have d31 : 31 ∣ 31^(1+y) := dvd_pow_self 31 (by omega)
      have d43 : 43 ∣ 43^(1+z) := dvd_pow_self 43 (by omega)
      have dB : 81*25*31*43 ∣ 81*5^(2+x)*31^(1+y)*43^(1+z) :=
        mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl 81) d5) d31) d43
      have d3 : 3*5*31*43 ∣ 81*25*31*43 := by norm_num
      exact dvd_mul_of_dvd_left (d3.trans dB) R) ?_ hE
    rw [← sig_mul cop]; exact eqn
  have hsrch : srch 43 (10^21) 4 (81*5^(2+x)*31^(1+y)*43^(1+z))
      (sig (81*5^(2+x)*31^(1+y)*43^(1+z))) 99 = true := by
    rw [hsig]; rw [hsig] at ok
    rw [ok] at t3
    simpa using t3
  exact srch_good (Or.inr rfl) hE 4 _ 99 R hsrch (by norm_num) (by positivity)
    (by
      have d5 : 25 ∣ 5^(2+x) := Nat.pow_dvd_pow 5 (show 2 ≤ 2+x by omega)
      have d31 : 31 ∣ 31^(1+y) := dvd_pow_self 31 (by omega)
      have d43 : 43 ∣ 43^(1+z) := dvd_pow_self 43 (by omega)
      have dB : 81*25*31*43 ∣ 81*5^(2+x)*31^(1+y)*43^(1+z) :=
        mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl 81) d5) d31) d43
      exact (by norm_num : 3*5*31*43 ∣ 81*25*31*43).trans dB)
    cop hR top eqn defi

private lemma case2 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,4,true),(5,2,false),(31,1,false),(43,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 99) ∧ ys.length = 5 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hs, hy, hlen⟩ _ n hlt hw hdef
  obtain ⟨⟨a0,e0⟩,xs,ha0,s1,rfl⟩ := List.forall₂_cons_left_iff.mp hs
  obtain ⟨⟨a1,e1⟩,xs,ha1,s2,rfl⟩ := List.forall₂_cons_left_iff.mp s1
  obtain ⟨⟨a2,e2⟩,xs,ha2,s3,rfl⟩ := List.forall₂_cons_left_iff.mp s2
  obtain ⟨⟨a3,e3⟩,xs,ha3,s4,rfl⟩ := List.forall₂_cons_left_iff.mp s3
  obtain rfl := List.forall₂_nil_left_iff.mp s4
  obtain ⟨⟨t,dt⟩,⟨p,et⟩,⟨q,ft⟩,⟨r,gt⟩,⟨s,ht⟩,rfl⟩ :
      ∃ p1 p2 p3 p4 p5, ys = [p1, p2, p3, p4, p5] := by
    rcases ys with _ | ⟨p1, ys⟩; · simp at hlen
    rcases ys with _ | ⟨p2, ys⟩; · simp at hlen
    rcases ys with _ | ⟨p3, ys⟩; · simp at hlen
    rcases ys with _ | ⟨p4, ys⟩; · simp at hlen
    rcases ys with _ | ⟨p5, ys⟩; · simp at hlen
    rcases ys with _ | ⟨_, _⟩
    · exact ⟨p1, p2, p3, p4, p5, rfl⟩
    · simp at hlen
  have ha0' : a0 = 3 := ha0.2.1.symm; subst ha0'
  have ha1' : a1 = 5 := ha1.2.1.symm; subst ha1'
  have ha2' : a2 = 31 := ha2.2.1.symm; subst ha2'
  have ha3' : a3 = 43 := ha3.2.1.symm; subst ha3'
  have he0 : e0 = 4 := (ha0.2.2.2 rfl).symm; subst he0
  obtain ⟨x, hx⟩ : ∃ x, e1 = 2 + x := ⟨e1 - 2, by have h := ha1.2.2.1; change 2 ≤ e1 at h; omega⟩; subst hx
  obtain ⟨y, hy'⟩ : ∃ y, e2 = 1 + y := ⟨e2 - 1, by have h := ha2.2.2.1; change 1 ≤ e2 at h; omega⟩; subst hy'
  obtain ⟨z, hz'⟩ : ∃ z, e3 = 1 + z := ⟨e3 - 1, by have h := ha3.2.2.1; change 1 ≤ e3 at h; omega⟩; subst hz'
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨t99, _, T, ot, hdt, tp, _, P, op, het, pq, _, Q, oq, hft, qr, _, R, or', hgt, rs, _, S, os, hht, _⟩ := hy
  have hn : n = 81*5^(2+x)*31^(1+y)*43^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht) := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]; norm_num; ring
  have hlt' : 81*5^(2+x)*31^(1+y)*43^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht) < 10^21 := hn ▸ hlt
  have hw' : (81*5^(2+x)*31^(1+y)*43^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht)).Weird := hn ▸ hw
  have hdef' : ∀ d ∈ (81*5^(2+x)*31^(1+y)*43^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht)).properDivisors,
      d.Deficient := hn ▸ hdef
  have hM : 81*5^(2+x)*31^(1+y)*43^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht)
      = 2699325*(5^x*31^y*43^z*t^dt*p^et*q^ft*r^gt)*s^ht := by
    rw [pow_add, pow_add, pow_add]; norm_num; ring
  set M := 5^x*31^y*43^z*t^dt*p^et*q^ft*r^gt with hMdef
  have Mpos : 0 < M := by positivity
  have oddm : Odd (2699325*M) := by
    refine Odd.mul (by decide) ?_
    exact Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul
      (Odd.pow (by decide)) (Odd.pow (by decide))) (Odd.pow (by decide)))
      (Odd.pow ot)) (Odd.pow op)) (Odd.pow oq)) (Odd.pow or')
  have copMs : Nat.Coprime (2699325*M) s := by
    have cp : ∀ u, u.Prime → u < s → Nat.Coprime u s := fun u hu hlt =>
      (Nat.Prime.coprime_iff_not_dvd hu).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hu S).mp hd; omega)
    have cB : Nat.Coprime 2699325 s := by
      rw [show (2699325:ℕ) = 3^4*5^2*31*43 by norm_num]
      exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left 4 (cp 3 (by norm_num) (by omega)))
        (Nat.Coprime.pow_left 2 (cp 5 (by norm_num) (by omega))))
        (cp 31 (by norm_num) (by omega))) (cp 43 (by norm_num) (by omega))
    have cM : Nat.Coprime M s :=
      Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
          (Nat.Coprime.pow_left x (cp 5 (by norm_num) (by omega)))
          (Nat.Coprime.pow_left y (cp 31 (by norm_num) (by omega))))
          (Nat.Coprime.pow_left z (cp 43 (by norm_num) (by omega))))
          (Nat.Coprime.pow_left dt (cp t T (by omega))))
          (Nat.Coprime.pow_left et (cp p P (by omega))))
          (Nat.Coprime.pow_left ft (cp q Q (by omega))))
        (Nat.Coprime.pow_left gt (cp r R (by omega)))
    exact Nat.Coprime.mul_left cB cM
  have rW : r ≤ 22452 := by
    by_contra hc; push Not at hc
    have t1 := Nat.le_self_pow (by omega : dt ≠ 0) t
    have p1 := Nat.le_self_pow (by omega : et ≠ 0) p
    have q1 := Nat.le_self_pow (by omega : ft ≠ 0) q
    have r1 := Nat.le_self_pow (by omega : gt ≠ 0) r
    have s1 := Nat.le_self_pow (by omega : ht ≠ 0) s
    have k1 : 99*101*103*22453*22455 ≤ t*p*q*r*s := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul t99 (by omega : 101 ≤ p)) (by omega : 103 ≤ q)) (by omega : 22453 ≤ r))
        (by omega : 22455 ≤ s)
      exact this
    have k2 : t*p*q*r*s ≤ M*s^ht := by
      have : t*p*q*r*s ≤ (t^dt*p^et*q^ft*r^gt)*s^ht :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t1 p1) q1) r1) s1
      have h1 : 1 ≤ 5^x*31^y*43^z := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc t*p*q*r*s ≤ (t^dt*p^et*q^ft*r^gt)*s^ht := this
        _ = 1*(t^dt*p^et*q^ft*r^gt)*s^ht := by ring
        _ ≤ (5^x*31^y*43^z)*(t^dt*p^et*q^ft*r^gt)*s^ht := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        _ = M*s^ht := by rw [hMdef]; ring
    rw [hM] at hlt'
    have k3 : 2699325*(99*101*103*22453*22455) ≤ 2699325*M*s^ht := calc
      2699325*(99*101*103*22453*22455) ≤ 2699325*(M*s^ht) := Nat.mul_le_mul_left 2699325 (k1.trans k2)
      _ = 2699325*M*s^ht := by ring
    have k4 : 10^21 ≤ 2699325*(99*101*103*22453*22455) := by norm_num
    omega
  have mx : bounded 22452 M := by
    refine bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) x)
      (bound_pwr (by norm_num) (by norm_num) y))
      (bound_pwr (by norm_num) (by norm_num) z))
      (bound_pwr T (by omega) dt))
      (bound_pwr P (by omega) et))
      (bound_pwr Q (by omega) ft))
      (bound_pwr R rW gt)
  have big : (s+2)*23 ≤ 2582083*M := by
    have s1 := Nat.le_self_pow (by omega : ht ≠ 0) s
    have t1 := Nat.le_self_pow (by omega : dt ≠ 0) t
    have p1 := Nat.le_self_pow (by omega : et ≠ 0) p
    have q1 := Nat.le_self_pow (by omega : ft ≠ 0) q
    have r1 := Nat.le_self_pow (by omega : gt ≠ 0) r
    have hMge : 99*101*103*105 ≤ M := by
      have htpqr : 99*101*103*105 ≤ t*p*q*r :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t99 (by omega)) (by omega)) (by omega)
      have h1 : 1 ≤ 5^x*31^y*43^z := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc 99*101*103*105 ≤ t*p*q*r := htpqr
        _ ≤ t^dt*p^et*q^ft*r^gt := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t1 p1) q1) r1
        _ = 1*(t^dt*p^et*q^ft*r^gt) := by ring
        _ ≤ (5^x*31^y*43^z)*(t^dt*p^et*q^ft*r^gt) := Nat.mul_le_mul_right _ h1
        _ = M := by rw [hMdef]; ring
    by_cases hsM : s ≤ M
    · exact (Nat.mul_le_mul_right 23 (Nat.add_le_add_right hsM 2)).trans (big2_a M Mpos)
    · push Not at hsM
      rw [hM] at hlt'
      have k1 : 2699325*(99*101*103*105)*s ≤ 2699325*M*s^ht :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2699325 hMge) s1
      have k2 : 2582083*(99*101*103*105) ≤ 2582083*M := Nat.mul_le_mul_left _ hMge
      have k3 : 2699325*(99*101*103*105)*s < 10^21 := lt_of_le_of_lt k1 hlt'
      exact big2_b s M k3 k2
  have small_start : ∀ E : ℕ, 0 < E → E < 23 →
      2*(2699325*M*s^ht) + E = sig (2699325*M*s^ht) → hits start31 E := by
    intro E hE0 hE23 heq
    have hE' : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ hits start31 E := by
      have chk : ∀ i : Fin 23, 0 < i.val →
          (i.val = 2 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 22 ∨
            (start31.powerset.filter (fun u => wt u = i.val)).Nonempty) := by decide +kernel
      rcases chk ⟨E, hE23⟩ hE0 with h|h|h|h|⟨u,hu⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · obtain ⟨hsub, hwt⟩ := mem_filter.mp hu
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, mem_powerset.mp hsub, hwt⟩)))
    rcases hE' with hE | hE | hE | hE | hh
    · exfalso
      have hRest : Rest 4 99 (t^dt*p^et*q^ft*r^gt*s^ht) := by
        simpa [mul_assoc] using rest_succ T t99 hdt (rest_succ P tp het (rest_succ Q pq hft
          (rest_succ R qr hgt (rest_zero S rs hht))))
      have heq' : sig (81*5^(2+x)*31^(1+y)*43^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht))
          = 2*(81*5^(2+x)*31^(1+y)*43^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht)) + E := by
        rw [hM]; exact heq.symm
      exact excl2 (Or.inl hE) hRest hlt' heq' (fun d hd => deficient_sig (hdef' d hd))
    · exfalso
      have hRest : Rest 4 99 (t^dt*p^et*q^ft*r^gt*s^ht) := by
        simpa [mul_assoc] using rest_succ T t99 hdt (rest_succ P tp het (rest_succ Q pq hft
          (rest_succ R qr hgt (rest_zero S rs hht))))
      have heq' : sig (81*5^(2+x)*31^(1+y)*43^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht))
          = 2*(81*5^(2+x)*31^(1+y)*43^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht)) + E := by
        rw [hM]; exact heq.symm
      exact excl2 (Or.inr (Or.inl hE)) hRest hlt' heq' (fun d hd => deficient_sig (hdef' d hd))
    · exfalso
      have hRest : Rest 4 99 (t^dt*p^et*q^ft*r^gt*s^ht) := by
        simpa [mul_assoc] using rest_succ T t99 hdt (rest_succ P tp het (rest_succ Q pq hft
          (rest_succ R qr hgt (rest_zero S rs hht))))
      have heq' : sig (81*5^(2+x)*31^(1+y)*43^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht))
          = 2*(81*5^(2+x)*31^(1+y)*43^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht)) + E := by
        rw [hM]; exact heq.symm
      exact excl2 (Or.inr (Or.inr (Or.inl hE))) hRest hlt' heq' (fun d hd => deficient_sig (hdef' d hd))
    · exfalso
      have hRest : Rest 4 99 (t^dt*p^et*q^ft*r^gt*s^ht) := by
        simpa [mul_assoc] using rest_succ T t99 hdt (rest_succ P tp het (rest_succ Q pq hft
          (rest_succ R qr hgt (rest_zero S rs hht))))
      have heq' : sig (81*5^(2+x)*31^(1+y)*43^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht))
          = 2*(81*5^(2+x)*31^(1+y)*43^(1+z)*(t^dt*p^et*q^ft*r^gt*s^ht)) + E := by
        rw [hM]; exact heq.symm
      exact excl2 (Or.inr (Or.inr (Or.inr hE))) hRest hlt' heq' (fun d hd => deficient_sig (hdef' d hd))
    · exact hh
  rw [hM] at hw' hdef'
  exact concludeTop (B := 2699325) (K := 39) (L := 23) (S := 2582083) (W := 22452)
    S copMs hht (by omega) mx Mpos oddm (by norm_num) (by norm_num)
    (by rw [sigB2]) (by norm_num) (by norm_num) big chainB2 certB2
    start31 (by decide) initial31 (by decide) small_start hw' hdef'

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H4_R1_H1_R1.H4 :=
  ⟨case1, case2⟩
