import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTopGen framework for 3^2 * 5^e * 23^c * 29^2 * p4^d * 4 primes (depth-15 R3.H2.R1.H1.R1.H4.R1.H2).
-- Both branches (p4=41, next=43 and p4=43, next=45) close directly via a single concludeTopGen' call each.
-- Small excesses E in {7, 11} are impossible by parity + 10^21 bound; E in {2, 22} are impossible by mod 3 + AM-GM4 (with 2+1/10000 margin),
-- plus 30 small split decide theorems for the remaining (p4=43, e4=1, e5=2, e23=2, e_i=1, p_i ≡ 1 mod 3) triples.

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

private lemma sig_pow_ge_mul (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    (p + 1) * p ^ e ≤ p * sig (p ^ e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hne : p ^ (k + 1) ≠ 0 := by have := hp.pos; positivity
  have hmem1 : p ^ (k + 1) ∈ (p ^ (k + 1)).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hne⟩
  have hmem2 : p ^ k ∈ (p ^ (k + 1)).divisors := Nat.mem_divisors.mpr ⟨⟨p, by rw [pow_succ]⟩, hne⟩
  have hne_d : p ^ (k + 1) ≠ p ^ k := by
    have : p ^ k < p ^ k * p := by
      have hp1 : 1 < p := hp.one_lt
      have hpos : 0 < p ^ k := pow_pos hp.pos k
      nlinarith
    rw [pow_succ]; omega
  have hsub : ({p ^ (k + 1), p ^ k} : Finset ℕ) ⊆ (p ^ (k + 1)).divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hge : p ^ (k + 1) + p ^ k ≤ sig (p ^ (k + 1)) := by
    unfold sig
    calc p ^ (k + 1) + p ^ k
        = ∑ x ∈ ({p ^ (k + 1), p ^ k} : Finset ℕ), x := (Finset.sum_pair (f := fun x => x) hne_d).symm
      _ ≤ ∑ x ∈ (p ^ (k + 1)).divisors, x := Finset.sum_le_sum_of_subset hsub
  have hmul : p * (p ^ (k + 1) + p ^ k) ≤ p * sig (p ^ (k + 1)) := Nat.mul_le_mul_left p hge
  have heq : p * (p ^ (k + 1) + p ^ k) = (p + 1) * p ^ (k + 1) := by rw [pow_succ]; ring
  rw [← heq]; exact hmul

private lemma sig_pow_ge_mul_k (p k e : ℕ) (hp : p.Prime) (he : k ≤ e) :
    sig (p ^ k) * p ^ e ≤ p ^ k * sig (p ^ e) := by
  induction he with
  | refl => rw [mul_comm]
  | @step m hm ih =>
    have hstep : sig (p ^ m) * p ^ (m + 1) ≤ p ^ m * sig (p ^ (m + 1)) := by
      rw [sig_pow_succ hp m, pow_succ]
      have hge : sig (p ^ m) ≤ p * sig (p ^ m) := Nat.le_mul_of_pos_left _ hp.pos
      calc sig (p ^ m) * (p ^ m * p) = p ^ m * (p * sig (p ^ m)) := by ring
        _ ≤ p ^ m * (1 + p * sig (p ^ m)) := Nat.mul_le_mul_left _ (by omega)
    have hpos : 0 < p ^ m := pow_pos hp.pos m
    have h1 : sig (p ^ k) * p ^ m * p ^ (m + 1) ≤ p ^ k * sig (p ^ m) * p ^ (m + 1) :=
      Nat.mul_le_mul_right _ ih
    have h2 : p ^ k * (sig (p ^ m) * p ^ (m + 1)) ≤ p ^ k * (p ^ m * sig (p ^ (m + 1))) :=
      Nat.mul_le_mul_left _ hstep
    have h3 : p ^ m * (sig (p ^ k) * p ^ (m + 1)) ≤ p ^ m * (p ^ k * sig (p ^ (m + 1))) := by
      calc p ^ m * (sig (p ^ k) * p ^ (m + 1)) = sig (p ^ k) * p ^ m * p ^ (m + 1) := by ring
        _ ≤ p ^ k * sig (p ^ m) * p ^ (m + 1) := h1
        _ = p ^ k * (sig (p ^ m) * p ^ (m + 1)) := by ring
        _ ≤ p ^ k * (p ^ m * sig (p ^ (m + 1))) := h2
        _ = p ^ m * (p ^ k * sig (p ^ (m + 1))) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hpos

private lemma concludeTopGen' {B K L S M s h : ℕ}
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 53 ≤ s)
    (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 54*L ≤ 52*S)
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
  have dm_mem : B*M ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨s^(h'+1), by rw [hn]⟩, mn⟩
  have dm_def : sig (B*M) < 2*(B*M) := by
    have d := defi (B*M) dm_mem
    unfold Nat.Deficient at d
    rw [sig_eq]; omega
  have copp : Nat.Coprime (B*M) (s^(h'+1)) := Nat.Coprime.pow_right _ cop
  have copp' : Nat.Coprime (B*M) (s^h') := Nat.Coprime.pow_right _ cop
  have sig_n : sig n = sig (B*M) + s * sig n' := by
    rw [hn, sig_mul copp, sig_pow_succ sP, hn', sig_mul copp']
    ring
  have E1_lt : E1 < P + m := by
    have : sig n ≤ sig (B*M) + 2*n - s := by
      have hss : s * sig n' + s ≤ 2*n := by
        have := Nat.mul_le_mul_left s sign'
        rw [mul_add, mul_one] at this
        have h2n : s * (2 * n') = 2 * n := by rw [nn]; ring
        omega
      omega
    have hsm' : sig (B*M) = P + m := hsm
    omega
  have mdvd : m ∣ n := ⟨s^(h'+1), rfl⟩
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
        have m_le : B*M + 54*L ≤ 52*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (54*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 54*L)*M = B*M + 54*L*M := by ring
          have : 52*S*M = 52*(S*M) := by ring
          omega
        by_contra hc
        push Not at hc
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 : s * (P - L + 1) ≤ s * y0 := Nat.mul_le_mul_left s hc'
        have k2 : s * (P - L) + s = s * (P - L + 1) := by ring
        have k3 : s * (P - L) ≤ T - 1 := by omega
        have k4 : 53 * (P - L) ≤ s * (P - L) := Nat.mul_le_mul_right _ hs
        have hT_ub : T ≤ B * M + L - 1 := by omega
        have hPL : L ≤ P := by omega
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

/-! ## Helper lemmas for small E elimination -/

private lemma next_prime_ge (a b : ℕ) (h : ∀ x, a ≤ x → x < b → ¬ x.Prime)
    {p : ℕ} (hp : p.Prime) (hpa : a ≤ p) : b ≤ p := by
  by_contra hc
  exact h p hpa (by omega) hp

private lemma cop_pow_ne {p q e1 e2 : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime (p^e1) (q^e2) :=
  ((Nat.coprime_primes hp hq).mpr hne).pow e1 e2

private lemma dvd_sig_of_odd_exp {q e : ℕ} (hq : q.Prime) (hqodd : Odd q) (he : Odd e) :
    2 ∣ sig (q^e) := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hq]
  rcases he with ⟨k, rfl⟩
  have h1 : ∀ i, (q^i) % 2 = 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      rcases hqodd with ⟨m, hm⟩
      omega
  have hsum : (∑ i ∈ Finset.range (2*k+1+1), q^i) % 2 = 0 := by
    have : ∀ m, (∑ i ∈ Finset.range (2*m), q^i) % 2 = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2*(m+1) = 2*m + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
        have a := h1 (2*m)
        have b := h1 (2*m+1)
        omega
    simpa [show 2*k+1+1 = 2*(k+1) by omega] using this (k+1)
  exact Nat.dvd_of_mod_eq_zero hsum

private lemma sig_pow_mod3_q2 {q : ℕ} (hq : q.Prime) (hmod : q % 3 = 2) :
    ∀ e, sig (q^e) % 3 = if e % 2 = 0 then 1 else 0
  | 0 => by simp [sig]
  | e+1 => by
    rw [sig_pow_succ hq, Nat.add_mod, Nat.mul_mod, sig_pow_mod3_q2 hq hmod e, hmod]
    split_ifs with h1 h2 <;> omega

private lemma sig_pow_mod3_q1 {q : ℕ} (hq : q.Prime) (hmod : q % 3 = 1) :
    ∀ e, sig (q^e) % 3 = (e + 1) % 3
  | 0 => by simp [sig]
  | e+1 => by
    rw [sig_pow_succ hq, Nat.add_mod, Nat.mul_mod, sig_pow_mod3_q1 hq hmod e, hmod]
    omega

private lemma not_dvd_sig_of_mod3 {q e : ℕ} (hq : q.Prime) (h : ¬ 3 ∣ sig (q^e)) :
    (q % 3 = 2 → e % 2 = 0) ∧ (q % 3 = 1 → e % 3 ≠ 2) := by
  constructor
  · intro hq2
    have := sig_pow_mod3_q2 hq hq2 e
    split_ifs at this with he
    · exact he
    · exfalso; apply h; exact Nat.dvd_of_mod_eq_zero this
  · intro hq1 he2
    have := sig_pow_mod3_q1 hq hq1 e
    apply h; exact Nat.dvd_of_mod_eq_zero (by omega)

private lemma amgm4_nat {a b c d : ℕ} : 256 * a * b * c * d ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h2 : 4 * c * d ≤ (c + d) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((c : ℤ) - d)]
  have h4 : 4 * (a + b) * (c + d) ≤ (a + b + c + d) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) + b - (c + d))]
  have ha : (4 * a * b) * (4 * c * d) ≤ (a + b) ^ 2 * (c + d) ^ 2 :=
    Nat.mul_le_mul h1 h2
  have hb : 16 * ((4 * a * b) * (4 * c * d)) ≤ 16 * ((a + b) ^ 2 * (c + d) ^ 2) :=
    Nat.mul_le_mul_left 16 ha
  have hc : 16 * ((a + b) ^ 2 * (c + d) ^ 2) = (4 * (a + b) * (c + d)) ^ 2 := by ring
  have hd : (4 * (a + b) * (c + d)) ^ 2 ≤ ((a + b + c + d) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h4 2
  have he : ((a + b + c + d) ^ 2) ^ 2 = (a + b + c + d) ^ 4 := by ring
  have h0 : 256 * a * b * c * d = 16 * ((4 * a * b) * (4 * c * d)) := by ring
  linarith

private lemma no_def_of_amgm4 {bval sb a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hsb : sb < 2 * bval)
    (hprod : (2 * bval - sb) ^ 4 * (a * b * c * d) ≤ 256 * sb ^ 4)
    (hdef : sb * ((a + 1) * (b + 1) * (c + 1) * (d + 1)) < 2 * bval * (a * b * c * d)) : False := by
  have hexp : a * b * c * d + (b * c * d + a * c * d + a * b * d + a * b * c) ≤
      (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
    have : (a + 1) * (b + 1) * (c + 1) * (d + 1) =
        a * b * c * d + (b * c * d + a * c * d + a * b * d + a * b * c) +
        (a * b + a * c + a * d + b * c + b * d + c * d + a + b + c + d + 1) := by ring
    omega
  set P := a * b * c * d with hP
  set S := b * c * d + a * c * d + a * b * d + a * b * c with hS
  have hPpos : 0 < P := by positivity
  have hlt1 : sb * (P + S) < 2 * bval * P :=
    lt_of_le_of_lt (Nat.mul_le_mul_left sb hexp) hdef
  have hlt2 : sb * S < (2 * bval - sb) * P := by
    rw [mul_add] at hlt1
    have : (2 * bval - sb) * P + sb * P = 2 * bval * P := by
      rw [← add_mul, Nat.sub_add_cancel hsb.le]
    omega
  have hpow : (sb * S) ^ 4 < ((2 * bval - sb) * P) ^ 4 :=
    Nat.pow_lt_pow_left hlt2 (by decide)
  have hA : 256 * P ^ 3 ≤ S ^ 4 := by
    have h := amgm4_nat (a := b * c * d) (b := a * c * d) (c := a * b * d) (d := a * b * c)
    have heq : 256 * (b * c * d) * (a * c * d) * (a * b * d) * (a * b * c) = 256 * P ^ 3 := by
      rw [hP]; ring
    rw [← heq]; exact h
  have hB : 256 * sb ^ 4 * P ^ 3 ≤ (sb * S) ^ 4 := by
    calc 256 * sb ^ 4 * P ^ 3 = sb ^ 4 * (256 * P ^ 3) := by ring
      _ ≤ sb ^ 4 * S ^ 4 := Nat.mul_le_mul_left (sb ^ 4) hA
      _ = (sb * S) ^ 4 := by ring
  have hC : ((2 * bval - sb) * P) ^ 4 = ((2 * bval - sb) ^ 4 * P) * P ^ 3 := by ring
  have hD : ((2 * bval - sb) ^ 4 * P) * P ^ 3 ≤ 256 * sb ^ 4 * P ^ 3 :=
    Nat.mul_le_mul_right (P ^ 3) hprod
  omega

/-- Variant with threshold (2 + 1/10000) to contradict 10000 * sig < 20001 * n. -/
private lemma no_eps_of_amgm4 {bval sb a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hsb : 10000 * sb < 20001 * bval)
    (hprod : (20001 * bval - 10000 * sb) ^ 4 * (a * b * c * d) ≤ 256 * (10000 * sb) ^ 4)
    (hdef : 10000 * sb * ((a + 1) * (b + 1) * (c + 1) * (d + 1)) < 20001 * bval * (a * b * c * d)) : False := by
  have hexp : a * b * c * d + (b * c * d + a * c * d + a * b * d + a * b * c) ≤
      (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
    have : (a + 1) * (b + 1) * (c + 1) * (d + 1) =
        a * b * c * d + (b * c * d + a * c * d + a * b * d + a * b * c) +
        (a * b + a * c + a * d + b * c + b * d + c * d + a + b + c + d + 1) := by ring
    omega
  set P := a * b * c * d with hP
  set S := b * c * d + a * c * d + a * b * d + a * b * c with hS
  set B' := 20001 * bval with hB'
  set S' := 10000 * sb with hS'
  have hPpos : 0 < P := by positivity
  have hlt1 : S' * (P + S) < B' * P :=
    lt_of_le_of_lt (Nat.mul_le_mul_left S' hexp) hdef
  have hlt2 : S' * S < (B' - S') * P := by
    rw [mul_add] at hlt1
    have : (B' - S') * P + S' * P = B' * P := by
      rw [← add_mul, Nat.sub_add_cancel hsb.le]
    omega
  have hpow : (S' * S) ^ 4 < ((B' - S') * P) ^ 4 :=
    Nat.pow_lt_pow_left hlt2 (by decide)
  have hA : 256 * P ^ 3 ≤ S ^ 4 := by
    have h := amgm4_nat (a := b * c * d) (b := a * c * d) (c := a * b * d) (d := a * b * c)
    have heq : 256 * (b * c * d) * (a * c * d) * (a * b * d) * (a * b * c) = 256 * P ^ 3 := by
      rw [hP]; ring
    rw [← heq]; exact h
  have hB : 256 * S' ^ 4 * P ^ 3 ≤ (S' * S) ^ 4 := by
    calc 256 * S' ^ 4 * P ^ 3 = S' ^ 4 * (256 * P ^ 3) := by ring
      _ ≤ S' ^ 4 * S ^ 4 := Nat.mul_le_mul_left (S' ^ 4) hA
      _ = (S' * S) ^ 4 := by ring
  have hC : ((B' - S') * P) ^ 4 = ((B' - S') ^ 4 * P) * P ^ 3 := by ring
  have hD : ((B' - S') ^ 4 * P) * P ^ 3 ≤ 256 * S' ^ 4 * P ^ 3 :=
    Nat.mul_le_mul_right (P ^ 3) hprod
  omega

/-! ## Chain certificate and sigma values -/

private lemma sb0_B : ∀ d ∈ start0, d ∣ 4352175 ∧ d < 4352175 := by decide
private lemma ch_B : testChain 4352175 25 23 4072137 0 0 [1,3,5,9,15,23,25,29,45,69,75,87,115,145,207,225,261,345,435,575,667,725,841,1035,1305,1725,2001,2175,2523,3335,4205,5175,6003,6525,7569,10005,12615,16675,19343,21025,30015,37845,50025,58029,63075,96715,150075,174087,189225,290145,483575,870435,1450725] = true := by decide

private lemma sig_3_2 : sig (3^2) = 13 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 3)]
private lemma sig_5_2 : sig (5^2) = 31 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 5)]
private lemma sig_5_4 : sig (5^4) = 781 := by
  rw [sig_pow_succ (by decide) 3, sig_pow_succ (by decide) 2, sig_pow_succ (by decide) 1,
      pow_one, sig_prime (by decide : Nat.Prime 5)]
private lemma sig_23_2 : sig (23^2) = 553 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 23)]
private lemma sig_23_4 : sig (23^4) = 292561 := by
  rw [sig_pow_succ (by decide) 3, sig_pow_succ (by decide) 2, sig_pow_succ (by decide) 1,
      pow_one, sig_prime (by decide : Nat.Prime 23)]
private lemma sig_29_2 : sig (29^2) = 871 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 29)]
private lemma sig_41_2 : sig (41^2) = 1723 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 41)]
private lemma sig_43_1 : sig 43 = 44 := sig_prime (by decide : Nat.Prime 43)
private lemma sig_43_2 : sig (43^2) = 1893 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 43)]

private lemma sig_B : sig 4352175 = 8424312 := by
  rw [show (4352175 : ℕ) = 3^2 * (5^2 * (23 * 29^2)) by norm_num]
  rw [sig_mul (by decide), sig_mul (by decide), sig_mul (by decide)]
  rw [sig_3_2, sig_5_2, sig_prime (by decide : Nat.Prime 23), sig_29_2]

/-! ## Split finite checker for (p4=43, e4=1, e5=2, e23=2, e_i=1, p_i ≡ 1 mod 3) -/

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (n % d ≠ 0) && noDivFrom n (d + 1) k

private lemma noDivFrom_of_prime {n d k : ℕ} (h : n.Prime) (hd : 2 ≤ d) (hhi : d + k ≤ n) :
    noDivFrom n d k = true := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    unfold noDivFrom
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ih (by omega) (by omega)⟩
    intro hmod
    rcases h.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivFrom n 2 (min (n - 2) 61)

private lemma isPrimeB_of_prime {n : ℕ} (h : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have h2 : 2 ≤ n := h.two_le
  exact ⟨h2, noDivFrom_of_prime h (by omega) (by omega)⟩

private def p1All : List ℕ := [127,139,151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,409,421,433,439,457,463,487,499,523,541,547,571,577,601,607,613,619,631,643,661,673,691,709,727,733,739,751,757,769,787,811,823,829,853,859,877,883,907,919,937,967,991,997,1009,1021,1033,1039,1051,1063,1069,1087,1093,1117,1123,1129,1153,1171,1201,1213,1231,1237,1249,1279,1291,1297,1303,1321,1327,1381,1399,1423,1429,1447,1453,1459,1471,1483,1489,1531,1543,1549,1567,1579,1597,1609,1621,1627,1657,1663,1669,1693,1699,1723,1741,1747,1753,1759,1777,1783,1789,1801,1831,1861,1867,1873,1879,1933,1951,1987,1993,1999,2011,2017,2029,2053,2083,2089,2113,2131,2137,2143,2161,2179,2203,2221,2239,2251,2269,2281,2287,2293,2311,2341,2347,2371,2377,2383,2389,2437,2467,2473,2503,2521,2539,2551,2557,2593,2617,2647,2659,2671,2677,2683,2689,2707,2713,2719,2731,2749,2767,2791,2797,2803,2833,2851,2857,2887,2917,2953,2971,3001,3019,3037,3049,3061,3067,3079,3109,3121,3163,3169,3181,3187,3217,3229,3253,3259,3271,3301,3307,3313,3319,3331,3343,3361,3373,3391,3433,3457,3463,3469,3499,3511,3517,3529,3541,3547,3559,3571,3583,3607,3613]

private theorem p1_chk_0 : (List.range' 127 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([127,139,151,157,163,181,193,199,211,223] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_1 : (List.range' 227 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([229,241,271,277,283,307,313] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_2 : (List.range' 327 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([331,337,349,367,373,379,397,409,421] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_3 : (List.range' 427 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([433,439,457,463,487,499,523] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_4 : (List.range' 527 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([541,547,571,577,601,607,613,619] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_5 : (List.range' 627 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([631,643,661,673,691,709] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_6 : (List.range' 727 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([727,733,739,751,757,769,787,811,823] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_7 : (List.range' 827 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([829,853,859,877,883,907,919] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_8 : (List.range' 927 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([937,967,991,997,1009,1021] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_9 : (List.range' 1027 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1033,1039,1051,1063,1069,1087,1093,1117,1123] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_10 : (List.range' 1127 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1129,1153,1171,1201,1213] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_11 : (List.range' 1227 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1231,1237,1249,1279,1291,1297,1303,1321] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_12 : (List.range' 1327 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1327,1381,1399,1423] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_13 : (List.range' 1427 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1429,1447,1453,1459,1471,1483,1489] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_14 : (List.range' 1527 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1531,1543,1549,1567,1579,1597,1609,1621] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_15 : (List.range' 1627 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1627,1657,1663,1669,1693,1699,1723] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_16 : (List.range' 1727 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1741,1747,1753,1759,1777,1783,1789,1801] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_17 : (List.range' 1827 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1831,1861,1867,1873,1879] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_18 : (List.range' 1927 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1933,1951,1987,1993,1999,2011,2017] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_19 : (List.range' 2027 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2029,2053,2083,2089,2113] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_20 : (List.range' 2127 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2131,2137,2143,2161,2179,2203,2221] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_21 : (List.range' 2227 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2239,2251,2269,2281,2287,2293,2311] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_22 : (List.range' 2327 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2341,2347,2371,2377,2383,2389] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_23 : (List.range' 2427 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2437,2467,2473,2503,2521] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_24 : (List.range' 2527 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2539,2551,2557,2593,2617] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_25 : (List.range' 2627 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2647,2659,2671,2677,2683,2689,2707,2713,2719] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_26 : (List.range' 2727 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2731,2749,2767,2791,2797,2803] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_27 : (List.range' 2827 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2833,2851,2857,2887,2917] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_28 : (List.range' 2927 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2953,2971,3001,3019] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_29 : (List.range' 3027 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([3037,3049,3061,3067,3079,3109,3121] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_30 : (List.range' 3127 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([3163,3169,3181,3187,3217] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_31 : (List.range' 3227 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([3229,3253,3259,3271,3301,3307,3313,3319] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_32 : (List.range' 3327 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([3331,3343,3361,3373,3391] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_33 : (List.range' 3427 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([3433,3457,3463,3469,3499,3511,3517] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_34 : (List.range' 3527 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([3529,3541,3547,3559,3571,3583,3607,3613] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_35 : (List.range' 3627 2).all (fun p => !(isPrimeB p && p % 3 == 1) || ([] : List ℕ).contains p) = true := by decide +kernel

private lemma p1All_mem {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) (hlo : 127 ≤ p) (hhi : p ≤ 3628) :
    p ∈ p1All := by
  by_cases h_0 : p ≤ 226
  · have h := List.all_eq_true.mp p1_chk_0 p (List.mem_range'.mpr ⟨p - 127, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([127,139,151,157,163,181,193,199,211,223] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([127,139,151,157,163,181,193,199,211,223] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([127,139,151,157,163,181,193,199,211,223] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_1 : p ≤ 326
  · have h := List.all_eq_true.mp p1_chk_1 p (List.mem_range'.mpr ⟨p - 227, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([229,241,271,277,283,307,313] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([229,241,271,277,283,307,313] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([229,241,271,277,283,307,313] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_2 : p ≤ 426
  · have h := List.all_eq_true.mp p1_chk_2 p (List.mem_range'.mpr ⟨p - 327, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([331,337,349,367,373,379,397,409,421] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([331,337,349,367,373,379,397,409,421] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([331,337,349,367,373,379,397,409,421] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_3 : p ≤ 526
  · have h := List.all_eq_true.mp p1_chk_3 p (List.mem_range'.mpr ⟨p - 427, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([433,439,457,463,487,499,523] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([433,439,457,463,487,499,523] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([433,439,457,463,487,499,523] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_4 : p ≤ 626
  · have h := List.all_eq_true.mp p1_chk_4 p (List.mem_range'.mpr ⟨p - 527, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([541,547,571,577,601,607,613,619] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([541,547,571,577,601,607,613,619] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([541,547,571,577,601,607,613,619] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_5 : p ≤ 726
  · have h := List.all_eq_true.mp p1_chk_5 p (List.mem_range'.mpr ⟨p - 627, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([631,643,661,673,691,709] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([631,643,661,673,691,709] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([631,643,661,673,691,709] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_6 : p ≤ 826
  · have h := List.all_eq_true.mp p1_chk_6 p (List.mem_range'.mpr ⟨p - 727, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([727,733,739,751,757,769,787,811,823] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([727,733,739,751,757,769,787,811,823] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([727,733,739,751,757,769,787,811,823] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_7 : p ≤ 926
  · have h := List.all_eq_true.mp p1_chk_7 p (List.mem_range'.mpr ⟨p - 827, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([829,853,859,877,883,907,919] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([829,853,859,877,883,907,919] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([829,853,859,877,883,907,919] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_8 : p ≤ 1026
  · have h := List.all_eq_true.mp p1_chk_8 p (List.mem_range'.mpr ⟨p - 927, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([937,967,991,997,1009,1021] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([937,967,991,997,1009,1021] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([937,967,991,997,1009,1021] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_9 : p ≤ 1126
  · have h := List.all_eq_true.mp p1_chk_9 p (List.mem_range'.mpr ⟨p - 1027, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1033,1039,1051,1063,1069,1087,1093,1117,1123] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1033,1039,1051,1063,1069,1087,1093,1117,1123] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1033,1039,1051,1063,1069,1087,1093,1117,1123] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_10 : p ≤ 1226
  · have h := List.all_eq_true.mp p1_chk_10 p (List.mem_range'.mpr ⟨p - 1127, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1129,1153,1171,1201,1213] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1129,1153,1171,1201,1213] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1129,1153,1171,1201,1213] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_11 : p ≤ 1326
  · have h := List.all_eq_true.mp p1_chk_11 p (List.mem_range'.mpr ⟨p - 1227, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1231,1237,1249,1279,1291,1297,1303,1321] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1231,1237,1249,1279,1291,1297,1303,1321] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1231,1237,1249,1279,1291,1297,1303,1321] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_12 : p ≤ 1426
  · have h := List.all_eq_true.mp p1_chk_12 p (List.mem_range'.mpr ⟨p - 1327, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1327,1381,1399,1423] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1327,1381,1399,1423] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1327,1381,1399,1423] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_13 : p ≤ 1526
  · have h := List.all_eq_true.mp p1_chk_13 p (List.mem_range'.mpr ⟨p - 1427, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1429,1447,1453,1459,1471,1483,1489] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1429,1447,1453,1459,1471,1483,1489] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1429,1447,1453,1459,1471,1483,1489] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_14 : p ≤ 1626
  · have h := List.all_eq_true.mp p1_chk_14 p (List.mem_range'.mpr ⟨p - 1527, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1531,1543,1549,1567,1579,1597,1609,1621] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1531,1543,1549,1567,1579,1597,1609,1621] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1531,1543,1549,1567,1579,1597,1609,1621] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_15 : p ≤ 1726
  · have h := List.all_eq_true.mp p1_chk_15 p (List.mem_range'.mpr ⟨p - 1627, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1627,1657,1663,1669,1693,1699,1723] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1627,1657,1663,1669,1693,1699,1723] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1627,1657,1663,1669,1693,1699,1723] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_16 : p ≤ 1826
  · have h := List.all_eq_true.mp p1_chk_16 p (List.mem_range'.mpr ⟨p - 1727, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1741,1747,1753,1759,1777,1783,1789,1801] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1741,1747,1753,1759,1777,1783,1789,1801] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1741,1747,1753,1759,1777,1783,1789,1801] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_17 : p ≤ 1926
  · have h := List.all_eq_true.mp p1_chk_17 p (List.mem_range'.mpr ⟨p - 1827, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1831,1861,1867,1873,1879] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1831,1861,1867,1873,1879] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1831,1861,1867,1873,1879] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_18 : p ≤ 2026
  · have h := List.all_eq_true.mp p1_chk_18 p (List.mem_range'.mpr ⟨p - 1927, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1933,1951,1987,1993,1999,2011,2017] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1933,1951,1987,1993,1999,2011,2017] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1933,1951,1987,1993,1999,2011,2017] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_19 : p ≤ 2126
  · have h := List.all_eq_true.mp p1_chk_19 p (List.mem_range'.mpr ⟨p - 2027, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2029,2053,2083,2089,2113] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2029,2053,2083,2089,2113] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2029,2053,2083,2089,2113] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_20 : p ≤ 2226
  · have h := List.all_eq_true.mp p1_chk_20 p (List.mem_range'.mpr ⟨p - 2127, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2131,2137,2143,2161,2179,2203,2221] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2131,2137,2143,2161,2179,2203,2221] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2131,2137,2143,2161,2179,2203,2221] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_21 : p ≤ 2326
  · have h := List.all_eq_true.mp p1_chk_21 p (List.mem_range'.mpr ⟨p - 2227, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2239,2251,2269,2281,2287,2293,2311] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2239,2251,2269,2281,2287,2293,2311] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2239,2251,2269,2281,2287,2293,2311] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_22 : p ≤ 2426
  · have h := List.all_eq_true.mp p1_chk_22 p (List.mem_range'.mpr ⟨p - 2327, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2341,2347,2371,2377,2383,2389] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2341,2347,2371,2377,2383,2389] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2341,2347,2371,2377,2383,2389] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_23 : p ≤ 2526
  · have h := List.all_eq_true.mp p1_chk_23 p (List.mem_range'.mpr ⟨p - 2427, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2437,2467,2473,2503,2521] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2437,2467,2473,2503,2521] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2437,2467,2473,2503,2521] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_24 : p ≤ 2626
  · have h := List.all_eq_true.mp p1_chk_24 p (List.mem_range'.mpr ⟨p - 2527, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2539,2551,2557,2593,2617] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2539,2551,2557,2593,2617] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2539,2551,2557,2593,2617] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_25 : p ≤ 2726
  · have h := List.all_eq_true.mp p1_chk_25 p (List.mem_range'.mpr ⟨p - 2627, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2647,2659,2671,2677,2683,2689,2707,2713,2719] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2647,2659,2671,2677,2683,2689,2707,2713,2719] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2647,2659,2671,2677,2683,2689,2707,2713,2719] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_26 : p ≤ 2826
  · have h := List.all_eq_true.mp p1_chk_26 p (List.mem_range'.mpr ⟨p - 2727, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2731,2749,2767,2791,2797,2803] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2731,2749,2767,2791,2797,2803] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2731,2749,2767,2791,2797,2803] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_27 : p ≤ 2926
  · have h := List.all_eq_true.mp p1_chk_27 p (List.mem_range'.mpr ⟨p - 2827, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2833,2851,2857,2887,2917] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2833,2851,2857,2887,2917] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2833,2851,2857,2887,2917] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_28 : p ≤ 3026
  · have h := List.all_eq_true.mp p1_chk_28 p (List.mem_range'.mpr ⟨p - 2927, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2953,2971,3001,3019] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2953,2971,3001,3019] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2953,2971,3001,3019] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_29 : p ≤ 3126
  · have h := List.all_eq_true.mp p1_chk_29 p (List.mem_range'.mpr ⟨p - 3027, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([3037,3049,3061,3067,3079,3109,3121] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([3037,3049,3061,3067,3079,3109,3121] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([3037,3049,3061,3067,3079,3109,3121] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_30 : p ≤ 3226
  · have h := List.all_eq_true.mp p1_chk_30 p (List.mem_range'.mpr ⟨p - 3127, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([3163,3169,3181,3187,3217] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([3163,3169,3181,3187,3217] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([3163,3169,3181,3187,3217] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_31 : p ≤ 3326
  · have h := List.all_eq_true.mp p1_chk_31 p (List.mem_range'.mpr ⟨p - 3227, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([3229,3253,3259,3271,3301,3307,3313,3319] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([3229,3253,3259,3271,3301,3307,3313,3319] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([3229,3253,3259,3271,3301,3307,3313,3319] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_32 : p ≤ 3426
  · have h := List.all_eq_true.mp p1_chk_32 p (List.mem_range'.mpr ⟨p - 3327, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([3331,3343,3361,3373,3391] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([3331,3343,3361,3373,3391] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([3331,3343,3361,3373,3391] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_33 : p ≤ 3526
  · have h := List.all_eq_true.mp p1_chk_33 p (List.mem_range'.mpr ⟨p - 3427, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([3433,3457,3463,3469,3499,3511,3517] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([3433,3457,3463,3469,3499,3511,3517] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([3433,3457,3463,3469,3499,3511,3517] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_34 : p ≤ 3626
  · have h := List.all_eq_true.mp p1_chk_34 p (List.mem_range'.mpr ⟨p - 3527, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([3529,3541,3547,3559,3571,3583,3607,3613] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([3529,3541,3547,3559,3571,3583,3607,3613] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([3529,3541,3547,3559,3571,3583,3607,3613] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_35 : p ≤ 3628
  · have h := List.all_eq_true.mp p1_chk_35 p (List.mem_range'.mpr ⟨p - 3627, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  omega

private def checkP7s (p5 p6 : ℕ) : List ℕ → Bool
  | [] => true
  | p7 :: rest =>
    if p5 * p6 * p7 * p7 ≥ 232325755698 then true
    else
      let sm := 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1)
      let m  := 4304301075 * p5 * p6 * p7
      (if sm < 2 * m then
        let d := 2 * m - sm
        let s := (sm - 1) / d
        decide (22 < d ∧ ¬ (p7 < s ∧ p5 * p6 * p7 * s < 232325755698 ∧ sm - d * s ≤ 22))
       else true) && checkP7s p5 p6 rest

private lemma checkP7s_head_sound (p5 p6 p7 s : ℕ)
    (hs_gt : p7 < s) (hlim : p5 * p6 * p7 * s < 232325755698)
    (hdef : 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) < 2 * 4304301075 * p5 * p6 * p7)
    (hup : 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1) ≤ 2 * 4304301075 * p5 * p6 * p7 * s + 22)
    (hlo : 2 * 4304301075 * p5 * p6 * p7 * s < 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1))
    (hhead : decide (22 < (2 * (4304301075 * p5 * p6 * p7) - 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1)) ∧
      ¬ (p7 < ((8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) - 1) /
        (2 * (4304301075 * p5 * p6 * p7) - 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1))) ∧
      p5 * p6 * p7 * ((8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) - 1) /
        (2 * (4304301075 * p5 * p6 * p7) - 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1))) < 232325755698 ∧
      8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) -
        (2 * (4304301075 * p5 * p6 * p7) - 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1)) *
        ((8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) - 1) /
          (2 * (4304301075 * p5 * p6 * p7) - 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1))) ≤ 22)) = true) :
    False := by
  simp only [decide_eq_true_eq] at hhead
  obtain ⟨hd_gt22, hhead⟩ := hhead
  set sm := 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1)
  set m  := 4304301075 * p5 * p6 * p7
  set d  := 2 * m - sm
  have hdef' : sm < 2 * m := by
    have heq : 2 * m = 2 * 4304301075 * p5 * p6 * p7 := by dsimp [m]; ring
    linarith
  have hup' : sm * (s + 1) ≤ 2 * m * s + 22 := by
    have heq : 2 * m * s = 2 * 4304301075 * p5 * p6 * p7 * s := by dsimp [m]; ring
    linarith
  have hlo' : 2 * m * s < sm * (s + 1) := by
    have heq : 2 * m * s = 2 * 4304301075 * p5 * p6 * p7 * s := by dsimp [m]; ring
    linarith
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hdef'
  have hrel_add : d * s + sm * s = 2 * m * s := by rw [← add_mul, Nat.sub_add_cancel hdef'.le]
  have hds_lt : d * s < sm := by linarith
  have hds_ge : sm ≤ d * s + 22 := by linarith
  have hs_eq : s = (sm - 1) / d := by
    have hsm_pos : 0 < sm := lt_of_le_of_lt (Nat.zero_le _) hds_lt
    have h1 : s * d ≤ sm - 1 := by rw [mul_comm]; exact Nat.le_sub_one_of_lt hds_lt
    have h2 : sm - 1 < (s + 1) * d := calc
      sm - 1 < sm := Nat.sub_lt hsm_pos Nat.one_pos
      _ ≤ d * s + 22 := hds_ge
      _ < d * s + d := Nat.add_lt_add_left hd_gt22 _
      _ = (s + 1) * d := by ring
    exact (Nat.div_eq_of_lt_le h1 h2).symm
  exact hhead ⟨hs_eq ▸ hs_gt, hs_eq ▸ hlim, by rw [← hs_eq]; exact Nat.sub_le_of_le_add (by linarith)⟩

private lemma checkP7s_sound (p5 p6 : ℕ) :
    ∀ (ps : List ℕ), ps.Pairwise (· < ·) → checkP7s p5 p6 ps = true →
    ∀ p7 ∈ ps, ∀ s : ℕ, p7 < s → p5 * p6 * p7 * s < 232325755698 →
    8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) < 2 * 4304301075 * p5 * p6 * p7 →
    8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1) ≤ 2 * 4304301075 * p5 * p6 * p7 * s + 22 →
    2 * 4304301075 * p5 * p6 * p7 * s < 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1) → False := by
  intro ps
  induction ps with
  | nil => intro _ _ _ hmem; cases hmem
  | cons q rest ih =>
    intro hpw hchk p7 hmem s hs_gt hlim hdef hup hlo
    unfold checkP7s at hchk
    by_cases hge : p5 * p6 * q * q ≥ 232325755698
    · exfalso
      have hq_le : q ≤ p7 := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hpw).1 p7 hr).le
      have h1 : p5 * p6 * q * q ≤ p5 * p6 * p7 * p7 := by
        calc p5 * p6 * q * q = (p5 * p6) * (q * q) := by ring
          _ ≤ (p5 * p6) * (p7 * p7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_le hq_le)
          _ = p5 * p6 * p7 * p7 := by ring
      have h2 : p5 * p6 * p7 * p7 < p5 * p6 * p7 * s := by
        by_cases hpos : 0 < p5 * p6 * p7
        · exact Nat.mul_lt_mul_of_pos_left hs_gt hpos
        · have hz : p5 * p6 * p7 = 0 := Nat.eq_zero_of_not_pos hpos
          have hz2 : p5 * p6 * p7 * p7 = 0 := by rw [hz, zero_mul]
          exact absurd (hge.trans (h1.trans hz2.le)) (by norm_num)
      exact not_lt_of_ge (hge.trans h1) (by linarith)
    · rw [if_neg hge] at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hhead, htail⟩ := hchk
      rcases List.mem_cons.mp hmem with rfl | hr
      · rw [if_pos (by linarith)] at hhead
        exact checkP7s_head_sound p5 p6 p7 s hs_gt hlim hdef hup hlo hhead
      · exact ih (List.pairwise_cons.mp hpw).2 htail p7 hr s hs_gt hlim hdef hup hlo

private def checkP6s (p5 : ℕ) : List ℕ → Bool
  | [] => true
  | p6 :: rest =>
    if p5 * p6 * p6 * p6 ≥ 232325755698 then true
    else if 8540848316 * (p5 + 1) * (p6 + 1) ≥ 2 * 4304301075 * p5 * p6 then checkP6s p5 rest
    else checkP7s p5 p6 (rest) && checkP6s p5 rest

private lemma checkP6s_sound (p5 : ℕ) :
    ∀ (ps : List ℕ), ps.Pairwise (· < ·) → checkP6s p5 ps = true →
    ∀ p6 ∈ ps, ∀ p7 ∈ ps, p6 < p7 → ∀ s : ℕ, p7 < s → p5 * p6 * p7 * s < 232325755698 →
    8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) < 2 * 4304301075 * p5 * p6 * p7 →
    8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1) ≤ 2 * 4304301075 * p5 * p6 * p7 * s + 22 →
    2 * 4304301075 * p5 * p6 * p7 * s < 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1) → False := by
  intro ps
  induction ps with
  | nil => intro _ _ _ hmem; cases hmem
  | cons q rest ih =>
    intro hpw hchk p6 h6 p7 h7 h67 s hs_gt hlim hdef hup hlo
    unfold checkP6s at hchk
    have ⟨hq_all, hpw_r⟩ := List.pairwise_cons.mp hpw
    by_cases hge : p5 * q * q * q ≥ 232325755698
    · exfalso
      have hq6 : q ≤ p6 := by
        rcases List.mem_cons.mp h6 with rfl | hr
        · exact le_rfl
        · exact (hq_all p6 hr).le
      have h1 : p5 * q * q * q ≤ p5 * p6 * p6 * p6 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left p5 hq6) hq6) hq6
      have h2 : p5 * p6 * p6 * p6 ≤ p5 * p6 * p7 * s :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h67.le) (le_trans h67.le hs_gt.le)
      exact not_lt_of_ge (hge.trans (h1.trans h2)) hlim
    · rw [if_neg hge] at hchk
      by_cases hab : 8540848316 * (p5 + 1) * (q + 1) ≥ 2 * 4304301075 * p5 * q
      · rw [if_pos hab] at hchk
        rcases List.mem_cons.mp h6 with rfl | hr6
        · exfalso
          have h1 : 2 * 4304301075 * p5 * p6 * p7 ≤ 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) := by
            have := Nat.mul_le_mul_right (p7 + 1) hab
            have : 2 * 4304301075 * p5 * p6 * p7 ≤ 2 * 4304301075 * p5 * p6 * (p7 + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ p7)
            linarith
          exact not_lt_of_ge h1 hdef
        · have hr7 : p7 ∈ rest := by
            rcases List.mem_cons.mp h7 with rfl | hr7
            · exact absurd (hq_all p6 hr6) (not_lt_of_gt h67)
            · exact hr7
          exact ih hpw_r hchk p6 hr6 p7 hr7 h67 s hs_gt hlim hdef hup hlo
      · rw [if_neg hab] at hchk
        simp only [Bool.and_eq_true] at hchk
        obtain ⟨hhead, htail⟩ := hchk
        rcases List.mem_cons.mp h6 with rfl | hr6
        · have hr7 : p7 ∈ rest := by
            rcases List.mem_cons.mp h7 with rfl | hr7
            · exact absurd h67 (Nat.lt_irrefl _)
            · exact hr7
          exact checkP7s_sound p5 p6 rest hpw_r hhead p7 hr7 s hs_gt hlim hdef hup hlo
        · have hr7 : p7 ∈ rest := by
            rcases List.mem_cons.mp h7 with rfl | hr7
            · exact absurd (hq_all p6 hr6) (not_lt_of_gt h67)
            · exact hr7
          exact ih hpw_r htail p6 hr6 p7 hr7 h67 s hs_gt hlim hdef hup hlo

private def checkP5 (p5 : ℕ) : Bool := checkP6s p5 (p1All.filter (· > p5))

private def isSortedB : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSortedB (b :: rest)

private lemma pairwise_of_isSortedB : ∀ (l : List ℕ), isSortedB l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    unfold isSortedB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_isSortedB (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hr
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hr)

private lemma p1All_pw : p1All.Pairwise (· < ·) :=
  pairwise_of_isSortedB p1All (by decide)

private lemma checkP5_sound (p5 : ℕ) (hchk : checkP5 p5 = true)
    {p6 p7 s : ℕ} (h56 : p5 < p6) (h67 : p6 < p7) (h7s : p7 < s)
    (hp6 : p6 ∈ p1All) (hp7 : p7 ∈ p1All)
    (hlim : p5 * p6 * p7 * s < 232325755698)
    (hdef : 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) < 2 * 4304301075 * p5 * p6 * p7)
    (hup : 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1) ≤ 2 * 4304301075 * p5 * p6 * p7 * s + 22)
    (hlo : 2 * 4304301075 * p5 * p6 * p7 * s < 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1)) : False :=
  checkP6s_sound p5 (p1All.filter (· > p5)) (p1All_pw.filter _) hchk
    p6 (List.mem_filter.mpr ⟨hp6, decide_eq_true h56⟩)
    p7 (List.mem_filter.mpr ⟨hp7, decide_eq_true (lt_trans h56 h67)⟩)
    h67 s h7s hlim hdef hup hlo

private theorem chk43_151 : checkP5 151 = true := by decide
private theorem chk43_157 : checkP5 157 = true := by decide
private theorem chk43_163 : checkP5 163 = true := by decide
private theorem chk43_181 : checkP5 181 = true := by decide
private theorem chk43_193 : checkP5 193 = true := by decide
private theorem chk43_199 : checkP5 199 = true := by decide
private theorem chk43_211 : checkP5 211 = true := by decide
private theorem chk43_223 : checkP5 223 = true := by decide
private theorem chk43_229 : checkP5 229 = true := by decide
private theorem chk43_241 : checkP5 241 = true := by decide
private theorem chk43_271 : checkP5 271 = true := by decide
private theorem chk43_277 : checkP5 277 = true := by decide
private theorem chk43_283 : checkP5 283 = true := by decide
private theorem chk43_307 : checkP5 307 = true := by decide
private theorem chk43_313 : checkP5 313 = true := by decide
private theorem chk43_331 : checkP5 331 = true := by decide
private theorem chk43_337 : checkP5 337 = true := by decide
private theorem chk43_349 : checkP5 349 = true := by decide
private theorem chk43_367 : checkP5 367 = true := by decide
private theorem chk43_373 : checkP5 373 = true := by decide
private theorem chk43_379 : checkP5 379 = true := by decide
private theorem chk43_397 : checkP5 397 = true := by decide
private theorem chk43_409 : checkP5 409 = true := by decide
private theorem chk43_421 : checkP5 421 = true := by decide
private theorem chk43_433 : checkP5 433 = true := by decide
private theorem chk43_439 : checkP5 439 = true := by decide
private theorem chk43_457 : checkP5 457 = true := by decide
private theorem chk43_463 : checkP5 463 = true := by decide
private theorem chk43_487 : checkP5 487 = true := by decide
private theorem chk43_499 : checkP5 499 = true := by decide

private lemma no_43_e1_small {p1 p2 p3 s : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hm1 : p1 % 3 = 1) (hm2 : p2 % 3 = 1) (hm3 : p3 % 3 = 1)
    (h12 : p1 < p2) (h23 : p2 < p3) (h3s : p3 < s)
    (hp1_lo : 127 ≤ p1) (hp1_hi : p1 ≤ 505)
    (hlim : p1 * p2 * p3 * s < 232325755698)
    (hdef : 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * 4304301075 * p1 * p2 * p3)
    (hup : 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) ≤ 2 * 4304301075 * p1 * p2 * p3 * s + 22)
    (hlo : 2 * 4304301075 * p1 * p2 * p3 * s < 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) : False := by
  have hp1_not127 : p1 ≠ 127 := by
    intro h; subst h
    have hp2_ub : p2 < 1230 := by
      by_contra hc; push Not at hc
      have h1 : 127 * 1230 * 1231 * 1232 ≤ 127 * p2 * p3 * s :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 127 hc) (Nat.succ_le_of_lt (lt_of_le_of_lt hc h23)))
          (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_le_of_lt hc h23)) h3s))
      have h2 : 232325755698 ≤ 127 * 1230 * 1231 * 1232 := by norm_num
      exact not_lt_of_ge (h2.trans h1) hlim
    have hc127 : 2 * 4304301075 * 127 * 1230 < 8540848316 * 128 * 1231 := by norm_num
    have hmul : 1231 * p2 ≤ (p2 + 1) * 1230 := by linarith
    have h1 : 2 * 4304301075 * 127 * p2 * p3 * 1230 < 8540848316 * 128 * (p2 + 1) * (p3 + 1) * 1230 := by
      calc 2 * 4304301075 * 127 * p2 * p3 * 1230
          = (2 * 4304301075 * 127 * 1230) * (p2 * p3) := by ring
        _ < (8540848316 * 128 * 1231) * (p2 * p3) := Nat.mul_lt_mul_of_pos_right hc127 (Nat.mul_pos (by linarith) (by linarith))
        _ = 8540848316 * 128 * (1231 * p2) * p3 := by ring
        _ ≤ 8540848316 * 128 * ((p2 + 1) * 1230) * (p3 + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hmul) (Nat.le_succ p3)
        _ = 8540848316 * 128 * (p2 + 1) * (p3 + 1) * 1230 := by ring
    have h2 : 2 * 4304301075 * 127 * p2 * p3 < 8540848316 * 128 * (p2 + 1) * (p3 + 1) :=
      Nat.lt_of_mul_lt_mul_right h1
    exact not_lt_of_ge hdef.le h2
  have hp1_not139 : p1 ≠ 139 := by
    intro h; subst h
    have hp2_ub : p2 < 1200 := by
      by_contra hc; push Not at hc
      have h1 : 139 * 1200 * 1201 * 1202 ≤ 139 * p2 * p3 * s :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 139 hc) (Nat.succ_le_of_lt (lt_of_le_of_lt hc h23)))
          (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_le_of_lt hc h23)) h3s))
      have h2 : 232325755698 ≤ 139 * 1200 * 1201 * 1202 := by norm_num
      exact not_lt_of_ge (h2.trans h1) hlim
    have hc139 : 2 * 4304301075 * 139 * 1200 < 8540848316 * 140 * 1201 := by norm_num
    have hmul : 1201 * p2 ≤ (p2 + 1) * 1200 := by linarith
    have h1 : 2 * 4304301075 * 139 * p2 * p3 * 1200 < 8540848316 * 140 * (p2 + 1) * (p3 + 1) * 1200 := by
      calc 2 * 4304301075 * 139 * p2 * p3 * 1200
          = (2 * 4304301075 * 139 * 1200) * (p2 * p3) := by ring
        _ < (8540848316 * 140 * 1201) * (p2 * p3) := Nat.mul_lt_mul_of_pos_right hc139 (Nat.mul_pos (by linarith) (by linarith))
        _ = 8540848316 * 140 * (1201 * p2) * p3 := by ring
        _ ≤ 8540848316 * 140 * ((p2 + 1) * 1200) * (p3 + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hmul) (Nat.le_succ p3)
        _ = 8540848316 * 140 * (p2 + 1) * (p3 + 1) * 1200 := by ring
    have h2 : 2 * 4304301075 * 139 * p2 * p3 < 8540848316 * 140 * (p2 + 1) * (p3 + 1) :=
      Nat.lt_of_mul_lt_mul_right h1
    exact not_lt_of_ge hdef.le h2
  have hp2_hi : p2 ≤ 3628 := by
    by_contra hc; push Not at hc
    have h1 : 127 * 3629 * 3630 * 3631 ≤ p1 * p2 * p3 * s :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_lo hc) (Nat.succ_le_of_lt (lt_of_le_of_lt hc h23)))
        (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_le_of_lt hc h23)) h3s))
    have h2 : 232325755698 ≤ 127 * 3629 * 3630 * 3631 := by norm_num
    exact not_lt_of_ge (h2.trans h1) hlim
  have hp3_hi : p3 ≤ 3628 := by
    by_contra hc; push Not at hc
    have hp1_ge : 140 ≤ p1 := by
      by_contra hlt140; push Not at hlt140
      have hm : p1 ∈ p1All.filter (· < 151) :=
        List.mem_filter.mpr ⟨p1All_mem hp1 hm1 hp1_lo (by omega), decide_eq_true (by omega)⟩
      have hsmall : p1All.filter (· < 151) = [127, 139] := by decide +kernel
      rw [hsmall] at hm
      simp at hm
      rcases hm with h1 | h1
      · exact hp1_not127 h1
      · exact hp1_not139 h1
    have hp2_lo : 141 ≤ p2 := Nat.succ_le_of_lt (lt_of_le_of_lt hp1_ge h12)
    have h1 : 140 * 141 * 3629 * 3630 ≤ p1 * p2 * p3 * s :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_ge hp2_lo) hc)
        (Nat.succ_le_of_lt (lt_of_le_of_lt hc h3s))
    have h2 : 232325755698 ≤ 140 * 141 * 3629 * 3630 := by norm_num
    exact not_lt_of_ge (h2.trans h1) hlim
  have hp1_mem : p1 ∈ p1All := p1All_mem hp1 hm1 hp1_lo (by omega)
  have hp2_mem : p2 ∈ p1All := p1All_mem hp2 hm2 (by omega) hp2_hi
  have hp3_mem : p3 ∈ p1All := p1All_mem hp3 hm3 (by omega) hp3_hi
  have hp1_sub : p1 ∈ ([151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,409,421,433,439,457,463,487,499] : List ℕ) := by
    have hchk_lo : p1All.all (fun p => decide (p < 151 ∨ 505 < p ∨ p ∈ [151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,409,421,433,439,457,463,487,499])) = true := by decide +kernel
    have h := List.all_eq_true.mp hchk_lo p1 hp1_mem
    simp only [decide_eq_true_eq] at h
    rcases h with h | h | h
    · exfalso
      have : p1 ∈ p1All.filter (· < 151) := List.mem_filter.mpr ⟨hp1_mem, decide_eq_true h⟩
      have hsmall : p1All.filter (· < 151) = [127, 139] := by decide +kernel
      rw [hsmall] at this
      simp at this
      rcases this with h1 | h1
      · exact hp1_not127 h1
      · exact hp1_not139 h1
    · omega
    · exact h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1_sub
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 151 chk43_151 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 157 chk43_157 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 163 chk43_163 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 181 chk43_181 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 193 chk43_193 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 199 chk43_199 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 211 chk43_211 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 223 chk43_223 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 229 chk43_229 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 241 chk43_241 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 271 chk43_271 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 277 chk43_277 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 283 chk43_283 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 307 chk43_307 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 313 chk43_313 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 331 chk43_331 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 337 chk43_337 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 349 chk43_349 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 367 chk43_367 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 373 chk43_373 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 379 chk43_379 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 397 chk43_397 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 409 chk43_409 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 421 chk43_421 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 433 chk43_433 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 439 chk43_439 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 457 chk43_457 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 463 chk43_463 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 487 chk43_487 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  subst hp1_sub
  exact checkP5_sound 499 chk43_499 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo

private lemma hp1_hi_bound {p1 p2 p3 s : ℕ}
    (hp1_pos : 0 < p1) (hp2_pos : 0 < p2) (hp3_pos : 0 < p3) (hs_pos : 0 < s)
    (h12 : p1 < p2) (h23 : p2 < p3) (h3s : p3 < s)
    (hge : 2 * 4304301075 * p1 * p2 * p3 * s < 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) :
    p1 ≤ 505 := by
  by_contra hc; push Not at hc
  have h1 : 506 ≤ p1 := hc
  have h2 : 506 ≤ p2 := le_trans hc h12.le
  have h3 : 506 ≤ p3 := le_trans h2 h23.le
  have h4 : 506 ≤ s := le_trans h3 h3s.le
  have hd1 : (p1 + 1) * 506 ≤ 507 * p1 := by linarith
  have hd2 : (p2 + 1) * 506 ≤ 507 * p2 := by linarith
  have hd3 : (p3 + 1) * 506 ≤ 507 * p3 := by linarith
  have hds : (s + 1) * 506 ≤ 507 * s := by linarith
  have hmul : (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) * 506^4 ≤ 507^4 * (p1 * p2 * p3 * s) := by
    calc (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) * 506^4
        = ((p1 + 1) * 506) * ((p2 + 1) * 506) * ((p3 + 1) * 506) * ((s + 1) * 506) := by ring
      _ ≤ (507 * p1) * (507 * p2) * (507 * p3) * (507 * s) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd1 hd2) hd3) hds
      _ = 507^4 * (p1 * p2 * p3 * s) := by ring
  have hc506 : (8540848316 : ℕ) * 507^4 < 2 * 4304301075 * 506^4 := by norm_num
  have hpos : 0 < p1 * p2 * p3 * s :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1_pos hp2_pos) hp3_pos) hs_pos
  have hcomb : 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) * 506^4 <
      2 * 4304301075 * p1 * p2 * p3 * s * 506^4 := by
    calc 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) * 506^4
        = 8540848316 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) * 506^4) := by ring
      _ ≤ 8540848316 * (507^4 * (p1 * p2 * p3 * s)) := Nat.mul_le_mul_left _ hmul
      _ = (8540848316 * 507^4) * (p1 * p2 * p3 * s) := by ring
      _ < (2 * 4304301075 * 506^4) * (p1 * p2 * p3 * s) := Nat.mul_lt_mul_of_pos_right hc506 hpos
      _ = 2 * 4304301075 * p1 * p2 * p3 * s * 506^4 := by ring
  exact not_lt_of_ge (Nat.lt_of_mul_lt_mul_right hcomb).le hge

/-! ## Branch 1: (3,2,true),(5,2,false),(23,1,false),(29,2,true),(41,1,false), next=43, rem=4 -/

private lemma close_41 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(41,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 43) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, hpw⟩ n hlt hw hdef
  have hxs_len : xs.length = 5 := by
    have := hxs.length_eq
    simpa using this.symm
  rcases xs with _ | ⟨⟨q0, e3⟩, _ | ⟨⟨q1, e5⟩, _ | ⟨⟨q2, e23⟩, _ | ⟨⟨q3, e29⟩, _ | ⟨⟨q4, e41⟩, _ | _⟩⟩⟩⟩⟩
  all_goals simp at hxs_len
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨_, hq0, he3_le, he3_eq⟩, ⟨_, hq1, he5, _⟩, ⟨_, hq2, he23, _⟩,
          ⟨_, hq3, he29_le, he29_eq⟩, ⟨_, hq4, he41, _⟩, _⟩ := hxs
  subst hq0; subst hq1; subst hq2; subst hq3; subst hq4
  have he3 : e3 = 2 := (he3_eq trivial).symm
  have he29 : e29 = 2 := (he29_eq trivial).symm
  subst he3; subst he29
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3'⟩, _ | ⟨⟨s, hs⟩, _ | _⟩⟩⟩⟩
  all_goals simp at hlen
  dsimp only [List.foldr] at hys
  obtain ⟨hp1_lo, _, P1, oP1, he1, hp2_lo, _, P2, oP2, he2, hp3_lo, _, P3, oP3, he3',
          hs_lo, _, Sp, oS, hhs, _⟩ := hys
  have en : n = 4352175 * (5^(e5-2) * 23^(e23-1) * 41^e41 * p1^e1 * p2^e2 * p3^e3') * s^hs := by
    change ((List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
      [(3,2),(5,e5),(23,e23),(29,2),(41,e41),(p1,e1),(p2,e2),(p3,e3'),(s,hs)]).prod) = _
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    have h5e : 5^e5 = 25 * 5^(e5-2) := by
      have : 5^2 * 5^(e5-2) = 5^(2+(e5-2)) := (pow_add 5 2 (e5-2)).symm
      rw [show 2+(e5-2) = e5 by omega] at this; omega
    have h23e : 23^e23 = 23 * 23^(e23-1) := by
      have : 23^1 * 23^(e23-1) = 23^(1+(e23-1)) := (pow_add 23 1 (e23-1)).symm
      rw [show 1+(e23-1) = e23 by omega] at this; omega
    rw [h5e, h23e]; ring
  rw [en] at hlt hw hdef
  have hp1g : 43 ≤ p1 := hp1_lo
  have hp2g : 47 ≤ p2 := next_prime_ge 45 47 (by decide) P2 (by omega)
  have hp3g : 53 ≤ p3 := next_prime_ge 49 53 (by decide) P3 (by omega)
  have hsg : 59 ≤ s := next_prime_ge 55 59 (by decide) Sp (by omega)
  set M := 5^(e5-2) * 23^(e23-1) * 41^e41 * p1^e1 * p2^e2 * p3^e3' with hMdef
  have hMpos : 0 < M := by
    rw [hMdef]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by positivity) (by positivity)) (by positivity))
      (Nat.pow_pos P1.pos)) (Nat.pow_pos P2.pos)) (Nat.pow_pos P3.pos)
  have hp3_ub : p3 ≤ 162883 := by
    by_contra hc; push Not at hc
    have hMge : 41 * p1 * p2 * p3 ≤ M := by
      rw [hMdef]
      have a1 : 1 ≤ 5^(e5-2) * 23^(e23-1) := Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      have a2 : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
      have a3 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
      have a4 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
      have a5 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
      calc 41 * p1 * p2 * p3 = 1 * 41 * p1 * p2 * p3 := by ring
        _ ≤ (5^(e5-2) * 23^(e23-1)) * 41^e41 * p1^e1 * p2^e2 * p3^e3' := by gcongr
    have h1 : 4352175 * (41 * p1 * p2 * p3) * s ≤ 4352175 * M * s^hs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) s)
    have h2 : 4352175 * (41 * 43 * 47 * 162884) * 162886 ≤ 4352175 * (41 * p1 * p2 * p3) * s := by
      have hp3_ge : 162884 ≤ p3 := by omega
      have hs_ge : 162886 ≤ s := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 41 hp1g) hp2g) hp3_ge)) hs_ge
    have h3 : (10:ℕ)^21 ≤ 4352175 * (41 * 43 * 47 * 162884) * 162886 := by norm_num
    omega
  have hMbd : bounded 162883 M := by
    rw [hMdef]
    refine bound_prod (bound_prod (bound_prod (bound_prod (bound_prod ?_ ?_) ?_) ?_) ?_) ?_
    · exact bound_pwr (by decide) (by norm_num) _
    · exact bound_pwr (by decide) (by norm_num) _
    · exact bound_pwr (by decide) (by norm_num) _
    · exact bound_pwr P1 (by omega) _
    · exact bound_pwr P2 (by omega) _
    · exact bound_pwr P3 hp3_ub _
  have hcopBM : Nat.Coprime (4352175 * M) s := by
    rw [hMdef]
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (Sp.coprime_iff_not_dvd.mpr (by
        intro h
        have h1 : s ∣ 3^2 * 5^2 * 23 * 29^2 := by simpa using h
        rcases Sp.dvd_mul.mp h1 with h1 | h1
        · rcases Sp.dvd_mul.mp h1 with h1 | h1
          · rcases Sp.dvd_mul.mp h1 with h1 | h1
            · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 3)).mp (Sp.dvd_of_dvd_pow h1); omega
            · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 5)).mp (Sp.dvd_of_dvd_pow h1); omega
          · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 23)).mp h1; omega
        · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 29)).mp (Sp.dvd_of_dvd_pow h1); omega)).symm
    · have c5 : Nat.Coprime (5^(e5-2)) s := ((Nat.coprime_primes (by decide : Nat.Prime 5) Sp).mpr (by omega)).pow_left _
      have c23 : Nat.Coprime (23^(e23-1)) s := ((Nat.coprime_primes (by decide : Nat.Prime 23) Sp).mpr (by omega)).pow_left _
      have c41 : Nat.Coprime (41^e41) s := ((Nat.coprime_primes (by decide : Nat.Prime 41) Sp).mpr (by omega)).pow_left _
      have cp1 : Nat.Coprime (p1^e1) s := ((Nat.coprime_primes P1 Sp).mpr (by omega)).pow_left _
      have cp2 : Nat.Coprime (p2^e2) s := ((Nat.coprime_primes P2 Sp).mpr (by omega)).pow_left _
      have cp3 : Nat.Coprime (p3^e3') s := ((Nat.coprime_primes P3 Sp).mpr (by omega)).pow_left _
      exact ((((c5.mul_left c23).mul_left c41).mul_left cp1).mul_left cp2).mul_left cp3
  have hoddBM : Odd (4352175 * M) := by
    rw [hMdef]
    exact (by decide : Odd 4352175).mul
      ((((((by decide : Odd 5).pow.mul (by decide : Odd 23).pow).mul (by decide : Odd 41).pow).mul
        oP1.pow).mul oP2.pow).mul oP3.pow)
  have hbig : (s + 2) * 23 ≤ 4072137 * M := by
    by_contra hc; push Not at hc
    have hMge : 41 * 43 * 47 * 53 ≤ M := by
      rw [hMdef]
      have a1 : 1 ≤ 5^(e5-2) * 23^(e23-1) := Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      have a2 : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
      have a3 : 43 ≤ p1^e1 := le_trans hp1g (Nat.le_self_pow (by omega) p1)
      have a4 : 47 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
      have a5 : 53 ≤ p3^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3)
      calc 41 * 43 * 47 * 53 = 1 * 41 * 43 * 47 * 53 := by ring
        _ ≤ (5^(e5-2) * 23^(e23-1)) * 41^e41 * p1^e1 * p2^e2 * p3^e3' := by gcongr
    have hs1 : 4072137 * (41 * 43 * 47 * 53) < 23 * s + 46 := by
      have := Nat.mul_le_mul_left 4072137 hMge; omega
    have hmin : 4352175 * (41 * 43 * 47 * 53) * s ≤ 4352175 * M * s^hs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) s)
    have hfinal : 4352175 * (41 * 43 * 47 * 53) * 700000000000 ≤
        4352175 * (41 * 43 * 47 * 53) * s := Nat.mul_le_mul_left _ (by omega)
    have h10 : (10:ℕ)^21 ≤ 4352175 * (41 * 43 * 47 * 53) * 700000000000 := by norm_num
    omega
  refine concludeTopGen' (B:=4352175) (K:=25) (L:=23) (S:=4072137) (M:=M) (s:=s) (h:=hs)
    Sp hcopBM hhs (by omega) hMpos hoddBM (by norm_num)
    (by rw [sig_B]) (by norm_num) (by norm_num) hbig
    (fun z hz ic => extendChain ic hz (by norm_num) _ ch_B hMbd hMpos)
    start0 sb0_B init0 (by norm_num [start0, wt]) ?_ hw hdef
  intro E hE0 hE1 heq _
  by_cases hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22
  · exfalso
    have hprod_eq : 4352175 * M * s^hs =
        3^2 * (5^e5 * (23^e23 * (29^2 * (41^e41 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by
      rw [hMdef]
      have h5e : 5^e5 = 25 * 5^(e5-2) := by
        have : 5^2 * 5^(e5-2) = 5^(2+(e5-2)) := (pow_add 5 2 (e5-2)).symm
        rw [show 2+(e5-2) = e5 by omega] at this; omega
      have h23e : 23^e23 = 23 * 23^(e23-1) := by
        have : 23^1 * 23^(e23-1) = 23^(1+(e23-1)) := (pow_add 23 1 (e23-1)).symm
        rw [show 1+(e23-1) = e23 by omega] at this; omega
      rw [h5e, h23e]; ring
    have hsig_fac : sig (4352175 * M * s^hs) =
        sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (41^e41) *
        sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (s^hs) := by
      rw [hprod_eq]
      have c3 : Nat.Coprime (3^2) (5^e5 * (23^e23 * (29^2 * (41^e41 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=5) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=23) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=29) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=41) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (by decide) P3 (by omega))
          (cop_pow_ne (p:=3) (by decide) Sp (by omega))))))))
      have c5 : Nat.Coprime (5^e5) (23^e23 * (29^2 * (41^e41 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs)))))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=5) (q:=23) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (q:=29) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (q:=41) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (by decide) P3 (by omega))
          (cop_pow_ne (p:=5) (by decide) Sp (by omega)))))))
      have c23 : Nat.Coprime (23^e23) (29^2 * (41^e41 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=23) (q:=29) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (q:=41) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (by decide) P3 (by omega))
          (cop_pow_ne (p:=23) (by decide) Sp (by omega))))))
      have c29 : Nat.Coprime (29^2) (41^e41 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs)))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=29) (q:=41) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=29) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=29) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=29) (by decide) P3 (by omega))
          (cop_pow_ne (p:=29) (by decide) Sp (by omega)))))
      have c41 : Nat.Coprime (41^e41) (p1^e1 * (p2^e2 * (p3^e3' * s^hs))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=41) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=41) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=41) (by decide) P3 (by omega))
          (cop_pow_ne (p:=41) (by decide) Sp (by omega))))
      have cp1 : Nat.Coprime (p1^e1) (p2^e2 * (p3^e3' * s^hs)) :=
        Nat.Coprime.mul_right (cop_pow_ne P1 P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne P1 P3 (by omega))
          (cop_pow_ne P1 Sp (by omega)))
      have cp2 : Nat.Coprime (p2^e2) (p3^e3' * s^hs) :=
        Nat.Coprime.mul_right (cop_pow_ne P2 P3 (by omega))
          (cop_pow_ne P2 Sp (by omega))
      have cp3 : Nat.Coprime (p3^e3') (s^hs) := cop_pow_ne P3 Sp (by omega)
      rw [sig_mul c3, sig_mul c5, sig_mul c23, sig_mul c29, sig_mul c41,
          sig_mul cp1, sig_mul cp2, sig_mul cp3]
      ring
    have even_case : ¬ 2 ∣ sig (4352175 * M * s^hs) → False := by
      intro h2
      have he5_ev : 2 ≤ e5 := he5
      have he23_ev : 2 ≤ e23 := by
        by_contra hc
        have h1 : e23 = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (23^1) := dvd_sig_of_odd_exp (by decide) (by decide) (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right hdv _) _) _) _) _) _) _
      have he41_ev : 2 ≤ e41 := by
        by_contra hc
        have h1 : e41 = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (41^1) := dvd_sig_of_odd_exp (by decide) (by decide) (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _) _) _) _
      have he1_ev : 2 ≤ e1 := by
        by_contra hc
        have h1 : e1 = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (p1^1) := dvd_sig_of_odd_exp P1 oP1 (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right hdv _) _) _) _
      have he2_ev : 2 ≤ e2 := by
        by_contra hc
        have h1 : e2 = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (p2^1) := dvd_sig_of_odd_exp P2 oP2 (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _) _
      have he3_ev : 2 ≤ e3' := by
        by_contra hc
        have h1 : e3' = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (p3^1) := dvd_sig_of_odd_exp P3 oP3 (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _
      have hhs_ev : 2 ≤ hs := by
        by_contra hc
        have h1 : hs = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (s^1) := dvd_sig_of_odd_exp Sp oS (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_right hdv _
      have hlow : 3^2 * (5^2 * (23^2 * (29^2 * (41^2 * (43^2 * (47^2 * (53^2 * 59^2))))))) ≤
          4352175 * M * s^hs := by
        rw [hprod_eq]
        have a5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5_ev
        have a23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) he23_ev
        have a41 : 41^2 ≤ 41^e41 := Nat.pow_le_pow_right (by norm_num) he41_ev
        have ap1 : 43^2 ≤ p1^e1 := le_trans (Nat.pow_le_pow_left hp1g 2) (Nat.pow_le_pow_right P1.pos he1_ev)
        have ap2 : 47^2 ≤ p2^e2 := le_trans (Nat.pow_le_pow_left hp2g 2) (Nat.pow_le_pow_right P2.pos he2_ev)
        have ap3 : 53^2 ≤ p3^e3' := le_trans (Nat.pow_le_pow_left hp3g 2) (Nat.pow_le_pow_right P3.pos he3_ev)
        have as' : 59^2 ≤ s^hs := le_trans (Nat.pow_le_pow_left hsg 2) (Nat.pow_le_pow_right Sp.pos hhs_ev)
        gcongr
      have hbig10 : (10:ℕ)^21 ≤ 3^2 * (5^2 * (23^2 * (29^2 * (41^2 * (43^2 * (47^2 * (53^2 * 59^2))))))) := by norm_num
      omega
    have mod3_case : (E = 2 ∨ E = 22) → False := by
      intro hE2
      have h3_ndvd : ¬ 3 ∣ sig (4352175 * M * s^hs) := by
        intro h3
        have h3n : 3 ∣ 4352175 * M * s^hs := ⟨1450725 * M * s^hs, by ring⟩
        rcases hE2 with rfl | rfl <;> omega
      have hndvd_each : ∀ a b, a * b = sig (4352175 * M * s^hs) → ¬ 3 ∣ a := by
        intro a b hab h3a; apply h3_ndvd; rw [← hab]; exact dvd_mul_of_dvd_left h3a b
      have he23_ev : 2 ≤ e23 := by
        have hnd : ¬ 3 ∣ sig (23^e23) := hndvd_each _
          (sig (3^2) * sig (5^e5) * sig (29^2) * sig (41^e41) *
            sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (s^hs)) (by rw [hsig_fac]; ring)
        have hm := (not_dvd_sig_of_mod3 (by decide : Nat.Prime 23) hnd).1 (by norm_num)
        omega
      have he41_ev : 2 ≤ e41 := by
        have hnd : ¬ 3 ∣ sig (41^e41) := hndvd_each _
          (sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) *
            sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (s^hs)) (by rw [hsig_fac]; ring)
        have hm := (not_dvd_sig_of_mod3 (by decide : Nat.Prime 41) hnd).1 (by norm_num)
        omega
      set bval : ℕ := 168268142025
      set sb : ℕ := 334451855647
      have hb_eq : bval = 3^2 * 5^2 * 23^2 * 29^2 * 41^2 := by norm_num
      have hsb_eq : sb = sig (3^2) * sig (5^2) * sig (23^2) * sig (29^2) * sig (41^2) := by
        rw [sig_3_2, sig_5_2, sig_23_2, sig_29_2, sig_41_2]
      have hP_lt : p1 * p2 * p3 * s < 5942895595 := by
        have hge : bval * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
          rw [hprod_eq, hb_eq]
          have a5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5
          have a23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) he23_ev
          have a41 : 41^2 ≤ 41^e41 := Nat.pow_le_pow_right (by norm_num) he41_ev
          have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
          have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
          have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
          have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
          calc 3^2 * 5^2 * 23^2 * 29^2 * 41^2 * (p1 * p2 * p3 * s)
              = 3^2 * (5^2 * (23^2 * (29^2 * (41^2 * (p1 * (p2 * (p3 * s))))))) := by ring
            _ ≤ 3^2 * (5^e5 * (23^e23 * (29^2 * (41^e41 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by gcongr
        omega
      have hn_ge : 10^15 ≤ 4352175 * M * s^hs := by
        have hge : bval * (43 * 47 * 53 * 59) ≤ 4352175 * M * s^hs := by
          rw [hprod_eq, hb_eq]
          have a5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5
          have a23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) he23_ev
          have a41 : 41^2 ≤ 41^e41 := Nat.pow_le_pow_right (by norm_num) he41_ev
          have ap1 : 43 ≤ p1^e1 := le_trans hp1g (Nat.le_self_pow (by omega) p1)
          have ap2 : 47 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
          have ap3 : 53 ≤ p3^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3)
          have as' : 59 ≤ s^hs := le_trans hsg (Nat.le_self_pow (by omega) s)
          calc 3^2 * 5^2 * 23^2 * 29^2 * 41^2 * (43 * 47 * 53 * 59)
              = 3^2 * (5^2 * (23^2 * (29^2 * (41^2 * (43 * (47 * (53 * 59))))))) := by ring
            _ ≤ 3^2 * (5^e5 * (23^e23 * (29^2 * (41^e41 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by gcongr
        have : (10:ℕ)^15 ≤ bval * (43 * 47 * 53 * 59) := by norm_num
        exact this.trans hge
      have hrat : sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs) ≤
          sig (4352175 * M * s^hs) * (bval * (p1 * p2 * p3 * s)) := by
        have g5 := sig_pow_ge_mul_k 5 2 e5 (by decide) he5
        have g23 := sig_pow_ge_mul_k 23 2 e23 (by decide) he23_ev
        have g41 := sig_pow_ge_mul_k 41 2 e41 (by decide) he41_ev
        have gp1 := sig_pow_ge_mul p1 e1 P1 he1
        have gp2 := sig_pow_ge_mul p2 e2 P2 he2
        have gp3 := sig_pow_ge_mul p3 e3' P3 he3'
        have gs' := sig_pow_ge_mul s hs Sp hhs
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul g5 g23) g41) gp1) gp2) gp3) gs'
        rw [hsig_fac, hprod_eq, hsb_eq, hb_eq]
        have hLHS := Nat.mul_le_mul_left (sig (3^2) * sig (29^2) * 3^2 * 29^2) hmul
        linarith
      have heps : 10000 * sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) <
          20001 * bval * (p1 * p2 * p3 * s) := by
        have h1 : 10000 * sig (4352175 * M * s^hs) < 20001 * (4352175 * M * s^hs) := by
          rcases hE2 with rfl | rfl <;> omega
        have h2 : 10000 * sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs) <
            20001 * bval * (p1 * p2 * p3 * s) * (4352175 * M * s^hs) := by
          calc 10000 * sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs)
              = 10000 * (sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs)) := by ring
            _ ≤ 10000 * (sig (4352175 * M * s^hs) * (bval * (p1 * p2 * p3 * s))) := Nat.mul_le_mul_left _ hrat
            _ = (10000 * sig (4352175 * M * s^hs)) * (bval * (p1 * p2 * p3 * s)) := by ring
            _ < (20001 * (4352175 * M * s^hs)) * (bval * (p1 * p2 * p3 * s)) :=
                Nat.mul_lt_mul_of_pos_right h1 (by positivity)
            _ = 20001 * bval * (p1 * p2 * p3 * s) * (4352175 * M * s^hs) := by ring
        exact Nat.lt_of_mul_lt_mul_right h2
      have hprod_ok : (20001 * bval - 10000 * sb) ^ 4 * (p1 * p2 * p3 * s) ≤ 256 * (10000 * sb) ^ 4 := by
        have hstep : (20001 * bval - 10000 * sb) ^ 4 * 5942895595 ≤ 256 * (10000 * sb) ^ 4 := by norm_num
        exact (Nat.mul_le_mul_left _ hP_lt.le).trans hstep
      exact no_eps_of_amgm4 P1.pos P2.pos P3.pos Sp.pos (by norm_num) hprod_ok heps
    rcases hE with rfl | rfl | rfl | rfl
    · exact mod3_case (Or.inl rfl)
    · exact even_case (by rintro ⟨k, hk⟩; have h2 := congrArg (· % 2) (heq.trans hk); simp [Nat.add_mod, Nat.mul_mod] at h2)
    · exact even_case (by rintro ⟨k, hk⟩; have h2 := congrArg (· % 2) (heq.trans hk); simp [Nat.add_mod, Nat.mul_mod] at h2)
    · exact mod3_case (Or.inr rfl)
  · exact small_hits0 E hE0 hE1 hE

/-! ## Branch 2: (3,2,true),(5,2,false),(23,1,false),(29,2,true),(43,1,false), next=45, rem=4 -/

set_option maxHeartbeats 800000 in
private lemma close_43 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(43,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 45) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, hpw⟩ n hlt hw hdef
  have hxs_len : xs.length = 5 := by
    have := hxs.length_eq
    simpa using this.symm
  rcases xs with _ | ⟨⟨q0, e3⟩, _ | ⟨⟨q1, e5⟩, _ | ⟨⟨q2, e23⟩, _ | ⟨⟨q3, e29⟩, _ | ⟨⟨q4, e43⟩, _ | _⟩⟩⟩⟩⟩
  all_goals simp at hxs_len
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨_, hq0, he3_le, he3_eq⟩, ⟨_, hq1, he5, _⟩, ⟨_, hq2, he23, _⟩,
          ⟨_, hq3, he29_le, he29_eq⟩, ⟨_, hq4, he43, _⟩, _⟩ := hxs
  subst hq0; subst hq1; subst hq2; subst hq3; subst hq4
  have he3 : e3 = 2 := (he3_eq trivial).symm
  have he29 : e29 = 2 := (he29_eq trivial).symm
  subst he3; subst he29
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3'⟩, _ | ⟨⟨s, hs⟩, _ | _⟩⟩⟩⟩
  all_goals simp at hlen
  dsimp only [List.foldr] at hys
  obtain ⟨hp1_lo, _, P1, oP1, he1, hp2_lo, _, P2, oP2, he2, hp3_lo, _, P3, oP3, he3',
          hs_lo, _, Sp, oS, hhs, _⟩ := hys
  have en : n = 4352175 * (5^(e5-2) * 23^(e23-1) * 43^e43 * p1^e1 * p2^e2 * p3^e3') * s^hs := by
    change ((List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
      [(3,2),(5,e5),(23,e23),(29,2),(43,e43),(p1,e1),(p2,e2),(p3,e3'),(s,hs)]).prod) = _
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    have h5e : 5^e5 = 25 * 5^(e5-2) := by
      have : 5^2 * 5^(e5-2) = 5^(2+(e5-2)) := (pow_add 5 2 (e5-2)).symm
      rw [show 2+(e5-2) = e5 by omega] at this; omega
    have h23e : 23^e23 = 23 * 23^(e23-1) := by
      have : 23^1 * 23^(e23-1) = 23^(1+(e23-1)) := (pow_add 23 1 (e23-1)).symm
      rw [show 1+(e23-1) = e23 by omega] at this; omega
    rw [h5e, h23e]; ring
  rw [en] at hlt hw hdef
  have hp1g : 47 ≤ p1 := next_prime_ge 45 47 (by decide) P1 hp1_lo
  have hp2g : 53 ≤ p2 := next_prime_ge 49 53 (by decide) P2 (by omega)
  have hp3g : 59 ≤ p3 := next_prime_ge 55 59 (by decide) P3 (by omega)
  have hsg : 61 ≤ s := next_prime_ge 61 61 (by decide) Sp (by omega)
  set M := 5^(e5-2) * 23^(e23-1) * 43^e43 * p1^e1 * p2^e2 * p3^e3' with hMdef
  have hMpos : 0 < M := by
    rw [hMdef]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by positivity) (by positivity)) (by positivity))
      (Nat.pow_pos P1.pos)) (Nat.pow_pos P2.pos)) (Nat.pow_pos P3.pos)
  have hp3_ub : p3 ≤ 162883 := by
    by_contra hc; push Not at hc
    have hMge : 43 * p1 * p2 * p3 ≤ M := by
      rw [hMdef]
      have a1 : 1 ≤ 5^(e5-2) * 23^(e23-1) := Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      have a2 : 43 ≤ 43^e43 := Nat.le_self_pow (by omega) 43
      have a3 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
      have a4 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
      have a5 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
      calc 43 * p1 * p2 * p3 = 1 * 43 * p1 * p2 * p3 := by ring
        _ ≤ (5^(e5-2) * 23^(e23-1)) * 43^e43 * p1^e1 * p2^e2 * p3^e3' := by gcongr
    have h1 : 4352175 * (43 * p1 * p2 * p3) * s ≤ 4352175 * M * s^hs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) s)
    have h2 : 4352175 * (43 * 47 * 53 * 162884) * 162886 ≤ 4352175 * (43 * p1 * p2 * p3) * s := by
      have hp3_ge : 162884 ≤ p3 := by omega
      have hs_ge : 162886 ≤ s := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 43 hp1g) hp2g) hp3_ge)) hs_ge
    have h3 : (10:ℕ)^21 ≤ 4352175 * (43 * 47 * 53 * 162884) * 162886 := by norm_num
    omega
  have hMbd : bounded 162883 M := by
    rw [hMdef]
    refine bound_prod (bound_prod (bound_prod (bound_prod (bound_prod ?_ ?_) ?_) ?_) ?_) ?_
    · exact bound_pwr (by decide) (by norm_num) _
    · exact bound_pwr (by decide) (by norm_num) _
    · exact bound_pwr (by decide) (by norm_num) _
    · exact bound_pwr P1 (by omega) _
    · exact bound_pwr P2 (by omega) _
    · exact bound_pwr P3 hp3_ub _
  have hcopBM : Nat.Coprime (4352175 * M) s := by
    rw [hMdef]
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (Sp.coprime_iff_not_dvd.mpr (by
        intro h
        have h1 : s ∣ 3^2 * 5^2 * 23 * 29^2 := by simpa using h
        rcases Sp.dvd_mul.mp h1 with h1 | h1
        · rcases Sp.dvd_mul.mp h1 with h1 | h1
          · rcases Sp.dvd_mul.mp h1 with h1 | h1
            · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 3)).mp (Sp.dvd_of_dvd_pow h1); omega
            · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 5)).mp (Sp.dvd_of_dvd_pow h1); omega
          · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 23)).mp h1; omega
        · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 29)).mp (Sp.dvd_of_dvd_pow h1); omega)).symm
    · have c5 : Nat.Coprime (5^(e5-2)) s := ((Nat.coprime_primes (by decide : Nat.Prime 5) Sp).mpr (by omega)).pow_left _
      have c23 : Nat.Coprime (23^(e23-1)) s := ((Nat.coprime_primes (by decide : Nat.Prime 23) Sp).mpr (by omega)).pow_left _
      have c43 : Nat.Coprime (43^e43) s := ((Nat.coprime_primes (by decide : Nat.Prime 43) Sp).mpr (by omega)).pow_left _
      have cp1 : Nat.Coprime (p1^e1) s := ((Nat.coprime_primes P1 Sp).mpr (by omega)).pow_left _
      have cp2 : Nat.Coprime (p2^e2) s := ((Nat.coprime_primes P2 Sp).mpr (by omega)).pow_left _
      have cp3 : Nat.Coprime (p3^e3') s := ((Nat.coprime_primes P3 Sp).mpr (by omega)).pow_left _
      exact ((((c5.mul_left c23).mul_left c43).mul_left cp1).mul_left cp2).mul_left cp3
  have hoddBM : Odd (4352175 * M) := by
    rw [hMdef]
    exact (by decide : Odd 4352175).mul
      ((((((by decide : Odd 5).pow.mul (by decide : Odd 23).pow).mul (by decide : Odd 43).pow).mul
        oP1.pow).mul oP2.pow).mul oP3.pow)
  have hbig : (s + 2) * 23 ≤ 4072137 * M := by
    by_contra hc; push Not at hc
    have hMge : 43 * 47 * 53 * 59 ≤ M := by
      rw [hMdef]
      have a1 : 1 ≤ 5^(e5-2) * 23^(e23-1) := Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      have a2 : 43 ≤ 43^e43 := Nat.le_self_pow (by omega) 43
      have a3 : 47 ≤ p1^e1 := le_trans hp1g (Nat.le_self_pow (by omega) p1)
      have a4 : 53 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
      have a5 : 59 ≤ p3^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3)
      calc 43 * 47 * 53 * 59 = 1 * 43 * 47 * 53 * 59 := by ring
        _ ≤ (5^(e5-2) * 23^(e23-1)) * 43^e43 * p1^e1 * p2^e2 * p3^e3' := by gcongr
    have hs1 : 4072137 * (43 * 47 * 53 * 59) < 23 * s + 46 := by
      have := Nat.mul_le_mul_left 4072137 hMge; omega
    have hmin : 4352175 * (43 * 47 * 53 * 59) * s ≤ 4352175 * M * s^hs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) s)
    have hfinal : 4352175 * (43 * 47 * 53 * 59) * 1000000000000 ≤
        4352175 * (43 * 47 * 53 * 59) * s := Nat.mul_le_mul_left _ (by omega)
    have h10 : (10:ℕ)^21 ≤ 4352175 * (43 * 47 * 53 * 59) * 1000000000000 := by norm_num
    omega
  refine concludeTopGen' (B:=4352175) (K:=25) (L:=23) (S:=4072137) (M:=M) (s:=s) (h:=hs)
    Sp hcopBM hhs (by omega) hMpos hoddBM (by norm_num)
    (by rw [sig_B]) (by norm_num) (by norm_num) hbig
    (fun z hz ic => extendChain ic hz (by norm_num) _ ch_B hMbd hMpos)
    start0 sb0_B init0 (by norm_num [start0, wt]) ?_ hw hdef
  intro E hE0 hE1 heq hdefm
  by_cases hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22
  · exfalso
    have hprod_eq : 4352175 * M * s^hs =
        3^2 * (5^e5 * (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by
      rw [hMdef]
      have h5e : 5^e5 = 25 * 5^(e5-2) := by
        have : 5^2 * 5^(e5-2) = 5^(2+(e5-2)) := (pow_add 5 2 (e5-2)).symm
        rw [show 2+(e5-2) = e5 by omega] at this; omega
      have h23e : 23^e23 = 23 * 23^(e23-1) := by
        have : 23^1 * 23^(e23-1) = 23^(1+(e23-1)) := (pow_add 23 1 (e23-1)).symm
        rw [show 1+(e23-1) = e23 by omega] at this; omega
      rw [h5e, h23e]; ring
    have hsig_fac : sig (4352175 * M * s^hs) =
        sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (43^e43) *
        sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (s^hs) := by
      rw [hprod_eq]
      have c3 : Nat.Coprime (3^2) (5^e5 * (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=5) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=23) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=29) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=43) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (by decide) P3 (by omega))
          (cop_pow_ne (p:=3) (by decide) Sp (by omega))))))))
      have c5 : Nat.Coprime (5^e5) (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs)))))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=5) (q:=23) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (q:=29) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (q:=43) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (by decide) P3 (by omega))
          (cop_pow_ne (p:=5) (by decide) Sp (by omega)))))))
      have c23 : Nat.Coprime (23^e23) (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=23) (q:=29) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (q:=43) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (by decide) P3 (by omega))
          (cop_pow_ne (p:=23) (by decide) Sp (by omega))))))
      have c29 : Nat.Coprime (29^2) (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs)))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=29) (q:=43) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=29) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=29) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=29) (by decide) P3 (by omega))
          (cop_pow_ne (p:=29) (by decide) Sp (by omega)))))
      have c43 : Nat.Coprime (43^e43) (p1^e1 * (p2^e2 * (p3^e3' * s^hs))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=43) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=43) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=43) (by decide) P3 (by omega))
          (cop_pow_ne (p:=43) (by decide) Sp (by omega))))
      have cp1 : Nat.Coprime (p1^e1) (p2^e2 * (p3^e3' * s^hs)) :=
        Nat.Coprime.mul_right (cop_pow_ne P1 P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne P1 P3 (by omega))
          (cop_pow_ne P1 Sp (by omega)))
      have cp2 : Nat.Coprime (p2^e2) (p3^e3' * s^hs) :=
        Nat.Coprime.mul_right (cop_pow_ne P2 P3 (by omega))
          (cop_pow_ne P2 Sp (by omega))
      have cp3 : Nat.Coprime (p3^e3') (s^hs) := cop_pow_ne P3 Sp (by omega)
      rw [sig_mul c3, sig_mul c5, sig_mul c23, sig_mul c29, sig_mul c43,
          sig_mul cp1, sig_mul cp2, sig_mul cp3]
      ring
    have even_case : ¬ 2 ∣ sig (4352175 * M * s^hs) → False := by
      intro h2
      have he23_ev : 2 ≤ e23 := by
        by_contra hc
        have h1 : e23 = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (23^1) := dvd_sig_of_odd_exp (by decide) (by decide) (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right hdv _) _) _) _) _) _) _
      have he43_ev : 2 ≤ e43 := by
        by_contra hc
        have h1 : e43 = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (43^1) := dvd_sig_of_odd_exp (by decide) (by decide) (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _) _) _) _
      have he1_ev : 2 ≤ e1 := by
        by_contra hc
        have h1 : e1 = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (p1^1) := dvd_sig_of_odd_exp P1 oP1 (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right hdv _) _) _) _
      have he2_ev : 2 ≤ e2 := by
        by_contra hc
        have h1 : e2 = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (p2^1) := dvd_sig_of_odd_exp P2 oP2 (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _) _
      have he3_ev : 2 ≤ e3' := by
        by_contra hc
        have h1 : e3' = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (p3^1) := dvd_sig_of_odd_exp P3 oP3 (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _
      have hhs_ev : 2 ≤ hs := by
        by_contra hc
        have h1 : hs = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (s^1) := dvd_sig_of_odd_exp Sp oS (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_right hdv _
      have hlow : 3^2 * (5^2 * (23^2 * (29^2 * (43^2 * (47^2 * (53^2 * (59^2 * 61^2))))))) ≤
          4352175 * M * s^hs := by
        rw [hprod_eq]
        have a5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5
        have a23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) he23_ev
        have a43 : 43^2 ≤ 43^e43 := Nat.pow_le_pow_right (by norm_num) he43_ev
        have ap1 : 47^2 ≤ p1^e1 := le_trans (Nat.pow_le_pow_left hp1g 2) (Nat.pow_le_pow_right P1.pos he1_ev)
        have ap2 : 53^2 ≤ p2^e2 := le_trans (Nat.pow_le_pow_left hp2g 2) (Nat.pow_le_pow_right P2.pos he2_ev)
        have ap3 : 59^2 ≤ p3^e3' := le_trans (Nat.pow_le_pow_left hp3g 2) (Nat.pow_le_pow_right P3.pos he3_ev)
        have as' : 61^2 ≤ s^hs := le_trans (Nat.pow_le_pow_left hsg 2) (Nat.pow_le_pow_right Sp.pos hhs_ev)
        gcongr
      have hbig10 : (10:ℕ)^21 ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^2 * (47^2 * (53^2 * (59^2 * 61^2))))))) := by norm_num
      omega
    have mod3_case : (E = 2 ∨ E = 22) → False := by
      intro hE2
      have h3_ndvd : ¬ 3 ∣ sig (4352175 * M * s^hs) := by
        intro h3
        have h3n : 3 ∣ 4352175 * M * s^hs := ⟨1450725 * M * s^hs, by ring⟩
        rcases hE2 with rfl | rfl <;> omega
      have hndvd_each : ∀ a b, a * b = sig (4352175 * M * s^hs) → ¬ 3 ∣ a := by
        intro a b hab h3a; apply h3_ndvd; rw [← hab]; exact dvd_mul_of_dvd_left h3a b
      have he5_m := (not_dvd_sig_of_mod3 (by decide : Nat.Prime 5) (hndvd_each _
        (sig (3^2) * sig (23^e23) * sig (29^2) * sig (43^e43) *
          sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (s^hs)) (by rw [hsig_fac]; ring))).1 (by norm_num)
      have he23_m := (not_dvd_sig_of_mod3 (by decide : Nat.Prime 23) (hndvd_each _
        (sig (3^2) * sig (5^e5) * sig (29^2) * sig (43^e43) *
          sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (s^hs)) (by rw [hsig_fac]; ring))).1 (by norm_num)
      have he23_ev : 2 ≤ e23 := by omega
      have h10k_sig : 10000 * sig (4352175 * M * s^hs) < 20001 * (4352175 * M * s^hs) := by
        have hn_ge : 10^15 ≤ 4352175 * M * s^hs := by
          have hge : 4352175 * (43 * 47 * 53 * 59 * 61) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq]
            have a5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5
            have a23 : 23 ≤ 23^e23 := Nat.le_self_pow (by omega) 23
            have a43 : 43 ≤ 43^e43 := Nat.le_self_pow (by omega) 43
            have ap1 : 47 ≤ p1^e1 := le_trans hp1g (Nat.le_self_pow (by omega) p1)
            have ap2 : 53 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
            have ap3 : 59 ≤ p3^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3)
            have as' : 61 ≤ s^hs := le_trans hsg (Nat.le_self_pow (by omega) s)
            calc 4352175 * (43 * 47 * 53 * 59 * 61)
                = 3^2 * (5^2 * (23 * (29^2 * (43 * (47 * (53 * (59 * 61))))))) := by ring
              _ ≤ 3^2 * (5^e5 * (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by gcongr
          have : (10:ℕ)^15 ≤ 4352175 * (43 * 47 * 53 * 59 * 61) := by norm_num
          omega
        rcases hE2 with rfl | rfl <;> omega
      -- Reusable helper to close any case where bval = 3^2 * 5^k5 * 23^k23 * 29^2 * 43^k43
      have close_eps : ∀ (k5 k23 k43 bval sb lim : ℕ),
          k5 ≤ e5 → k23 ≤ e23 → k43 ≤ e43 →
          bval = 3^2 * 5^k5 * 23^k23 * 29^2 * 43^k43 →
          sb = sig (3^2) * sig (5^k5) * sig (23^k23) * sig (29^2) * sig (43^k43) →
          p1 * p2 * p3 * s < lim →
          10000 * sb < 20001 * bval →
          (20001 * bval - 10000 * sb) ^ 4 * lim ≤ 256 * (10000 * sb) ^ 4 → False := by
        intro k5 k23 k43 bval sb lim hk5 hk23 hk43 hb_eq hsb_eq hP_lt hsb_lt hstep
        have hrat : sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs) ≤
            sig (4352175 * M * s^hs) * (bval * (p1 * p2 * p3 * s)) := by
          have g5 := sig_pow_ge_mul_k 5 k5 e5 (by decide) hk5
          have g23 := sig_pow_ge_mul_k 23 k23 e23 (by decide) hk23
          have g43 := sig_pow_ge_mul_k 43 k43 e43 (by decide) hk43
          have gp1 := sig_pow_ge_mul p1 e1 P1 he1
          have gp2 := sig_pow_ge_mul p2 e2 P2 he2
          have gp3 := sig_pow_ge_mul p3 e3' P3 he3'
          have gs' := sig_pow_ge_mul s hs Sp hhs
          have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul g5 g23) g43) gp1) gp2) gp3) gs'
          rw [hsig_fac, hprod_eq, hsb_eq, hb_eq]
          have hLHS := Nat.mul_le_mul_left (sig (3^2) * sig (29^2) * 3^2 * 29^2) hmul
          linarith
        have heps : 10000 * sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) <
            20001 * bval * (p1 * p2 * p3 * s) := by
          have h2 : 10000 * sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs) <
              20001 * bval * (p1 * p2 * p3 * s) * (4352175 * M * s^hs) := by
            calc 10000 * sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs)
                = 10000 * (sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs)) := by ring
              _ ≤ 10000 * (sig (4352175 * M * s^hs) * (bval * (p1 * p2 * p3 * s))) := Nat.mul_le_mul_left _ hrat
              _ = (10000 * sig (4352175 * M * s^hs)) * (bval * (p1 * p2 * p3 * s)) := by ring
              _ < (20001 * (4352175 * M * s^hs)) * (bval * (p1 * p2 * p3 * s)) :=
                  Nat.mul_lt_mul_of_pos_right h10k_sig
                    (Nat.mul_pos (by rw [hb_eq]; positivity)
                      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P1.pos P2.pos) P3.pos) Sp.pos))
              _ = 20001 * bval * (p1 * p2 * p3 * s) * (4352175 * M * s^hs) := by ring
          exact Nat.lt_of_mul_lt_mul_right h2
        exact no_eps_of_amgm4 P1.pos P2.pos P3.pos Sp.pos hsb_lt
          ((Nat.mul_le_mul_left _ hP_lt.le).trans hstep) heps
      -- Case e43 >= 2
      by_cases h43_2 : 2 ≤ e43
      · have hP_lt : p1 * p2 * p3 * s < 5402924552 := by
          have hge : 185084946225 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq]
            have a5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5
            have a23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) he23_ev
            have a43 : 43^2 ≤ 43^e43 := Nat.pow_le_pow_right (by norm_num) h43_2
            have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
            have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
            have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
            have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
            calc 185084946225 * (p1 * p2 * p3 * s)
                = 3^2 * (5^2 * (23^2 * (29^2 * (43^2 * (p1 * (p2 * (p3 * s))))))) := by ring
              _ ≤ 3^2 * (5^e5 * (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by gcongr
          omega
        exact close_eps 2 2 2 185084946225 367450587777 5402924552 he5 he23_ev h43_2
          (by norm_num) (by rw [sig_3_2, sig_5_2, sig_23_2, sig_29_2, sig_43_2])
          hP_lt (by norm_num) (by norm_num)
      have he43_1 : e43 = 1 := by omega
      -- Case e5 >= 4
      by_cases h5_4 : 4 ≤ e5
      · have hP_lt : p1 * p2 * p3 * s < 9293030228 := by
          have hge : 107607526875 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq]
            have a5 : 5^4 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) h5_4
            have a23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) he23_ev
            have a43 : 43^1 ≤ 43^e43 := Nat.pow_le_pow_right (by norm_num) (by omega)
            have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
            have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
            have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
            have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
            calc 107607526875 * (p1 * p2 * p3 * s)
                = 3^2 * (5^4 * (23^2 * (29^2 * (43^1 * (p1 * (p2 * (p3 * s))))))) := by ring
              _ ≤ 3^2 * (5^e5 * (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by gcongr
          omega
        exact close_eps 4 2 1 107607526875 215174275316 9293030228 h5_4 he23_ev (by omega)
          (by norm_num) (by rw [sig_3_2, sig_5_4, sig_23_2, sig_29_2, pow_one, sig_43_1])
          hP_lt (by norm_num) (by norm_num)
      have he5_2 : e5 = 2 := by omega
      -- Case e23 >= 4
      by_cases h23_4 : 4 ≤ e23
      · have hP_lt : p1 * p2 * p3 * s < 439179123 := by
          have hge : 2276975268675 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq]
            have a5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5
            have a23 : 23^4 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) h23_4
            have a43 : 43^1 ≤ 43^e43 := Nat.pow_le_pow_right (by norm_num) (by omega)
            have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
            have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
            have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
            have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
            calc 2276975268675 * (p1 * p2 * p3 * s)
                = 3^2 * (5^2 * (23^4 * (29^2 * (43^1 * (p1 * (p2 * (p3 * s))))))) := by ring
              _ ≤ 3^2 * (5^e5 * (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by gcongr
          omega
        exact close_eps 2 4 1 2276975268675 4518479428892 439179123 he5 h23_4 (by omega)
          (by norm_num) (by rw [sig_3_2, sig_5_2, sig_23_4, sig_29_2, pow_one, sig_43_1])
          hP_lt (by norm_num) (by norm_num)
      have he23_2 : e23 = 2 := by omega
      -- Helper for base 4304301075 = 3^2 * 5^2 * 23^2 * 29^2 * 43
      have hP_lt_base : p1 * p2 * p3 * s < 232325755698 := by
        have hge : 4304301075 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
          rw [hprod_eq, he5_2, he23_2, he43_1]
          have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
          have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
          have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
          have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
          calc 4304301075 * (p1 * p2 * p3 * s)
              = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1 * (p2 * (p3 * s))))))) := by ring
            _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by gcongr
        have hlt_b : 4304301075 * (p1 * p2 * p3 * s) < 4304301075 * 232325755698 :=
          lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num))
        exact Nat.lt_of_mul_lt_mul_left hlt_b
      have close_smallP : p1 * p2 * p3 * s < 63024204182 → False := fun h =>
        close_eps 2 2 1 4304301075 8540848316 63024204182 (by omega) (by omega) (by omega)
          (by norm_num) (by rw [sig_3_2, sig_5_2, sig_23_2, sig_29_2, pow_one, sig_43_1])
          h (by norm_num) (by norm_num)
      -- Each of p1, p2, p3, s must be ≡ 1 (mod 3) and have exponent 1
      have hmod_ne0 : ∀ q, q.Prime → 47 ≤ q → q % 3 = 1 ∨ q % 3 = 2 := by
        intro q hq hqlo
        have : q % 3 ≠ 0 := by
          intro h0
          have h3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
          have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h3
          omega
        omega
      have hp1_nd3 : ¬ 3 ∣ sig (p1^e1) := hndvd_each _
        (sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (43^e43) *
          sig (p2^e2) * sig (p3^e3') * sig (s^hs)) (by rw [hsig_fac]; ring)
      have hp2_nd3 : ¬ 3 ∣ sig (p2^e2) := hndvd_each _
        (sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (43^e43) *
          sig (p1^e1) * sig (p3^e3') * sig (s^hs)) (by rw [hsig_fac]; ring)
      have hp3_nd3 : ¬ 3 ∣ sig (p3^e3') := hndvd_each _
        (sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (43^e43) *
          sig (p1^e1) * sig (p2^e2) * sig (s^hs)) (by rw [hsig_fac]; ring)
      have hs_nd3 : ¬ 3 ∣ sig (s^hs) := hndvd_each _
        (sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (43^e43) *
          sig (p1^e1) * sig (p2^e2) * sig (p3^e3')) (by rw [hsig_fac]; ring)
      have hm1 : p1 % 3 = 1 := by
        rcases hmod_ne0 p1 P1 hp1g with h | h
        · exact h
        · exfalso
          have he := (not_dvd_sig_of_mod3 P1 hp1_nd3).1 h
          have he2 : 2 ≤ e1 := by omega
          apply close_smallP
          have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq, he5_2, he23_2, he43_1]
            have ap1 : 47 * p1 ≤ p1^e1 := by
              have : p1 * p1 ≤ p1^e1 := by simpa [sq] using Nat.pow_le_pow_right P1.pos he2
              exact (Nat.mul_le_mul_right p1 hp1g).trans this
            have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
            have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
            have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
            calc 4304301075 * 47 * (p1 * p2 * p3 * s)
                = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * ((47 * p1) * (p2 * (p3 * s))))))) := by ring
              _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                    (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      have hm2 : p2 % 3 = 1 := by
        rcases hmod_ne0 p2 P2 (by omega) with h | h
        · exact h
        · exfalso
          have he := (not_dvd_sig_of_mod3 P2 hp2_nd3).1 h
          have he2 : 2 ≤ e2 := by omega
          apply close_smallP
          have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq, he5_2, he23_2, he43_1]
            have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
            have ap2 : 47 * p2 ≤ p2^e2 := by
              have : p2 * p2 ≤ p2^e2 := by simpa [sq] using Nat.pow_le_pow_right P2.pos he2
              exact (Nat.mul_le_mul_right p2 (by omega)).trans this
            have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
            have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
            calc 4304301075 * 47 * (p1 * p2 * p3 * s)
                = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1 * ((47 * p2) * (p3 * s))))))) := by ring
              _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                    (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      have hm3 : p3 % 3 = 1 := by
        rcases hmod_ne0 p3 P3 (by omega) with h | h
        · exact h
        · exfalso
          have he := (not_dvd_sig_of_mod3 P3 hp3_nd3).1 h
          have he2 : 2 ≤ e3' := by omega
          apply close_smallP
          have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq, he5_2, he23_2, he43_1]
            have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
            have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
            have ap3 : 47 * p3 ≤ p3^e3' := by
              have : p3 * p3 ≤ p3^e3' := by simpa [sq] using Nat.pow_le_pow_right P3.pos he2
              exact (Nat.mul_le_mul_right p3 (by omega)).trans this
            have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
            calc 4304301075 * 47 * (p1 * p2 * p3 * s)
                = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1 * (p2 * ((47 * p3) * s))))))) := by ring
              _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                    (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      have hms : s % 3 = 1 := by
        rcases hmod_ne0 s Sp (by omega) with h | h
        · exact h
        · exfalso
          have he := (not_dvd_sig_of_mod3 Sp hs_nd3).1 h
          have he2 : 2 ≤ hs := by omega
          apply close_smallP
          have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq, he5_2, he23_2, he43_1]
            have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
            have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
            have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
            have as' : 47 * s ≤ s^hs := by
              have : s * s ≤ s^hs := by simpa [sq] using Nat.pow_le_pow_right Sp.pos he2
              exact (Nat.mul_le_mul_right s (by omega)).trans this
            calc 4304301075 * 47 * (p1 * p2 * p3 * s)
                = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1 * (p2 * (p3 * (47 * s)))))))) := by ring
              _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                    (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      have he1_1 : e1 = 1 := by
        by_contra hc
        have he2 : 2 ≤ e1 := by omega
        apply close_smallP
        have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
          rw [hprod_eq, he5_2, he23_2, he43_1]
          have ap1 : 47 * p1 ≤ p1^e1 := by
            have : p1 * p1 ≤ p1^e1 := by simpa [sq] using Nat.pow_le_pow_right P1.pos he2
            exact (Nat.mul_le_mul_right p1 hp1g).trans this
          have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
          have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
          have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
          calc 4304301075 * 47 * (p1 * p2 * p3 * s)
              = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * ((47 * p1) * (p2 * (p3 * s))))))) := by ring
            _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      have he2_1 : e2 = 1 := by
        by_contra hc
        have he2 : 2 ≤ e2 := by omega
        apply close_smallP
        have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
          rw [hprod_eq, he5_2, he23_2, he43_1]
          have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
          have ap2 : 47 * p2 ≤ p2^e2 := by
            have : p2 * p2 ≤ p2^e2 := by simpa [sq] using Nat.pow_le_pow_right P2.pos he2
            exact (Nat.mul_le_mul_right p2 (by omega)).trans this
          have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
          have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
          calc 4304301075 * 47 * (p1 * p2 * p3 * s)
              = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1 * ((47 * p2) * (p3 * s))))))) := by ring
            _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      have he3_1 : e3' = 1 := by
        by_contra hc
        have he2 : 2 ≤ e3' := by omega
        apply close_smallP
        have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
          rw [hprod_eq, he5_2, he23_2, he43_1]
          have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
          have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
          have ap3 : 47 * p3 ≤ p3^e3' := by
            have : p3 * p3 ≤ p3^e3' := by simpa [sq] using Nat.pow_le_pow_right P3.pos he2
            exact (Nat.mul_le_mul_right p3 (by omega)).trans this
          have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
          calc 4304301075 * 47 * (p1 * p2 * p3 * s)
              = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1 * (p2 * ((47 * p3) * s))))))) := by ring
            _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      have hhs_1 : hs = 1 := by
        by_contra hc
        have he2 : 2 ≤ hs := by omega
        apply close_smallP
        have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
          rw [hprod_eq, he5_2, he23_2, he43_1]
          have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
          have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
          have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
          have as' : 47 * s ≤ s^hs := by
            have : s * s ≤ s^hs := by simpa [sq] using Nat.pow_le_pow_right Sp.pos he2
            exact (Nat.mul_le_mul_right s (by omega)).trans this
          calc 4304301075 * 47 * (p1 * p2 * p3 * s)
              = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1 * (p2 * (p3 * (47 * s)))))))) := by ring
            _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      -- Now all exponents are exact: e5=2, e23=2, e43=1, e1=e2=e3'=hs=1!
      have hsig_exact : sig (4352175 * M * s^hs) = 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) := by
        rw [hsig_fac, he5_2, he23_2, he43_1, he1_1, he2_1, he3_1, hhs_1]
        rw [sig_3_2, sig_5_2, sig_23_2, sig_29_2, pow_one, sig_43_1,
            pow_one, sig_prime P1, pow_one, sig_prime P2, pow_one, sig_prime P3, pow_one, sig_prime Sp]
        ring
      have hn_exact : 4352175 * M * s^hs = 4304301075 * p1 * p2 * p3 * s := by
        rw [hprod_eq, he5_2, he23_2, he43_1, he1_1, he2_1, he3_1, hhs_1]; ring
      have hdef_m : 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * 4304301075 * p1 * p2 * p3 := by
        have hm_eq : 4352175 * M = 4304301075 * p1 * p2 * p3 := by
          have : 4352175 * M * s = 4304301075 * p1 * p2 * p3 * s := by
            simpa [hhs_1] using hn_exact
          exact Nat.eq_of_mul_eq_mul_right Sp.pos this
        have hsm_eq : sig (4352175 * M) = 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) := by
          have : sig (4352175 * M * s) = sig (4352175 * M) * sig s := sig_mul hcopBM
          rw [hhs_1, pow_one] at hsig_exact
          rw [sig_prime Sp, add_comm 1 s] at this
          have := this.symm.trans hsig_exact
          exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos s) this
        rw [← hsm_eq]
        exact hdefm.trans_eq (by rw [hm_eq]; ring)
      have hp1_lo' : 127 ≤ p1 := by
        by_contra hc; push Not at hc
        have h1 : 2 * 4304301075 * p1 ≤ 8540848316 * (p1 + 1) := by omega
        have h2 : 2 * 4304301075 * p1 * p2 * p3 ≤ 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.le_succ p2)) (Nat.le_succ p3)
        exact not_lt_of_ge h2 hdef_m
      have h12' : p1 < p2 := by linarith only [hp2_lo]
      have h23' : p2 < p3 := by linarith only [hp3_lo]
      have h3s' : p3 < s := by linarith only [hs_lo]
      have hlo' : 2 * 4304301075 * p1 * p2 * p3 * s <
          8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) := by
        have heq' := heq
        rw [hsig_exact, hn_exact] at heq'
        rcases hE2 with rfl | rfl <;> linarith only [heq']
      have hp1_hi' : p1 ≤ 505 :=
        hp1_hi_bound P1.pos P2.pos P3.pos Sp.pos h12' h23' h3s' hlo'
      have hup' : 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) ≤
          2 * 4304301075 * p1 * p2 * p3 * s + 22 := by
        have heq' := heq
        rw [hsig_exact, hn_exact] at heq'
        rcases hE2 with rfl | rfl <;> linarith only [heq']
      exact no_43_e1_small P1 P2 P3 hm1 hm2 hm3 h12' h23' h3s'
        hp1_lo' hp1_hi' hP_lt_base hdef_m hup' hlo'
    rcases hE with rfl | rfl | rfl | rfl
    · exact mod3_case (Or.inl rfl)
    · exact even_case (by rintro ⟨k, hk⟩; have h2 := congrArg (· % 2) (heq.trans hk); simp [Nat.add_mod, Nat.mul_mod] at h2)
    · exact even_case (by rintro ⟨k, hk⟩; have h2 := congrArg (· % 2) (heq.trans hk); simp [Nat.add_mod, Nat.mul_mod] at h2)
    · exact mod3_case (Or.inr rfl)
  · exact small_hits0 E hE0 hE1 hE

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1.H2 :=
  ⟨close_41, close_43⟩
