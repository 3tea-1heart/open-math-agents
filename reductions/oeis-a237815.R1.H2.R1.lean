import OMAReductions.R_oeis_a237815_R1
import Mathlib

-- Reduction oeis-a237815.R1.H2.R1 of step oeis-a237815.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a237815_R1_H2_R1

-- Reflecting windows in gaps between Sophie Germain primes
--
-- The count is 41 throughout [1049,1102]. A chain of primes at distance
-- at most 54 proves the first block, and the same calculation gives runs
-- arbitrarily far out. The factorial lemma explains why bounded offsets
-- cannot suffice.
--
-- For X = 2^k and L = floor(k²/3), let G count length-L windows below X
-- contained in one gap starting at a Sophie Germain prime of Sophie
-- Germain index. Let B count prime-free windows of length L+1 below 2X.
-- The gap ends in both sums are clipped to the cutoff. For even n in
-- [X,2X), reflection gives G ≤ B + (L+1) * a n. The extra endpoint is
-- justified by parity, which also transfers success to the next odd n.
--
-- The independent open estimates compare each sum to floor(2X/k³).
-- For possible sufficient criteria see long_gaps and shifted_bound.

open Finset
open OMA.S_oeis_a237815 (sg P a)

lemma as_list (x : ℕ) :
    sg x = ((List.range (x+1)).filter
      (fun p => decide (p.Prime ∧ (2*p+1).Prime))).length := by
  let L := (List.range (x+1)).filter (fun p => decide (p.Prime ∧ (2*p+1).Prime))
  have e : {q : ℕ | q ≤ x ∧ q.Prime ∧ (2*q+1).Prime} = (↑L.toFinset : Set ℕ) := by
    ext q
    simp [L]
  rw [sg, e, Set.ncard_coe_finset, List.toFinset_card_of_nodup]
  exact (List.nodup_range).filter _


lemma sg_mono : Monotone sg := by
  intro x y h
  exact Set.ncard_le_ncard (s := {q : ℕ | q ≤ x ∧ q.Prime ∧ (2*q+1).Prime})
    (t := {q : ℕ | q ≤ y ∧ q.Prime ∧ (2*q+1).Prime})
    (fun _ hq => ⟨hq.1.trans h, hq.2⟩) ((Set.finite_Iic y).subset fun _ hq => hq.1)

lemma positive {n p : ℕ} (hp : P n p) : 0 < a n := by
  have hs : {t : ℕ | P n t}.Finite := (Set.finite_Iio n).subset fun _ h => h.2.1
  exact (Set.ncard_pos hs).mpr ⟨p,hp⟩

lemma plateau {x y r p n : ℕ} (hx : sg x = r) (hy : sg y = r)
    (hr : r.Prime ∧ (2*r+1).Prime) (hx0 : 0 < x)
    (hp : p.Prime) (hlo : p + x ≤ n) (hhi : n ≤ p + y) : 0 < a n := by
  apply positive (p:=p)
  have e : sg (n-p) = r := le_antisymm
    ((sg_mono (show n-p ≤ y by omega)).trans_eq hy)
    (hx ▸ sg_mono (show x ≤ n-p by omega))
  exact ⟨hp,by omega,by simpa only [e] using hr⟩


/-- No fixed finite list of offsets n-p can solve even the tail. -/
lemma escape (b : ℕ) : ∃ n : ℕ, 10000 < n ∧ ∀ p, P n p → b < n - p := by
  let m := b + 10001
  let n := m.factorial + m
  have hm : b + 10001 = m := rfl
  have hf := Nat.factorial_pos m
  refine ⟨n,by unfold n; omega,?_⟩
  intro p hp
  by_contra! he
  let d := m - (n-p)
  have hd : 2 ≤ d := by unfold d; omega
  have hdm : d ≤ m := Nat.sub_le _ _
  have hpd : p = m.factorial + d := by
    have hp' := hp.2.1
    unfold d
    unfold n at *
    omega
  have hdiv : d ∣ p := by
    rw [hpd]
    exact dvd_add (Nat.dvd_factorial (by omega) hdm) (dvd_refl d)
  rcases (Nat.dvd_prime hp.1).mp hdiv with h|h <;> omega


lemma prime_test {a : ℕ} (D : ℕ) (ha : a < (2+D)*(2+D)) :
    Nat.Prime a ↔ 2 ≤ a ∧ ∀ d ∈ List.range' 2 D, d < a → a % d ≠ 0 := by
  constructor
  · intro h
    refine ⟨h.two_le, fun d hd hlt hm => ?_⟩
    obtain ⟨i,hi,e⟩ := List.mem_range'.mp hd
    exact (Nat.prime_def_lt'.mp h).2 d (by omega) hlt (Nat.dvd_of_mod_eq_zero hm)
  · rintro ⟨h,hdiv⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨h,fun d hd hd' hda => ?_⟩
    have hb := Nat.le_sqrt.mp hd'
    have hd1 : d < 2+D := by
      by_contra! hdD
      have := Nat.mul_le_mul hdD hdD
      omega
    have hd2 : d < a := by nlinarith
    exact hdiv d (List.mem_range'.mpr ⟨d-2,by omega,by omega⟩) hd2 (Nat.mod_eq_zero_of_dvd hda)

lemma fast_rank {x : ℕ} (hx : x < 1104) :
    sg x = ((List.range (x+1)).filter (fun p =>
      (2 ≤ p && (List.range' 2 45).all (fun d => d ≥ p || p % d != 0)) &&
      (2 ≤ 2*p+1 && (List.range' 2 45).all (fun d => d ≥ 2*p+1 || (2*p+1) % d != 0)))).length := by
  rw [as_list]
  congr 1
  apply List.filter_congr
  intro p hp
  have h := List.mem_range.mp hp
  apply Bool.eq_iff_iff.mpr
  simp [prime_test (a:=p) 45 (by norm_num; omega), prime_test (a:=2*p+1) 45 (by norm_num; omega), or_iff_not_imp_left]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma cert_lo : sg 1049 = 41 := by
  rw [fast_rank (by decide)]
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma cert_hi : sg 1102 = 41 := by
  rw [fast_rank (by decide)]
  decide +kernel


lemma span_chain (L : List ℕ) {p b n : ℕ}
    (h : List.IsChain (fun p q : ℕ => q ≤ p + 54) (p :: (L ++ [b])))
    (hprime : ∀ q ∈ p :: L, q.Prime) (hs : p + 1049 ≤ n) (hb : n < b + 1049) :
    ∃ q : ℕ, q.Prime ∧ q + 1049 ≤ n ∧ n ≤ q + 1102 := by
  induction L generalizing p with
  | nil =>
    have hgap := (List.isChain_cons_cons.mp h).1
    exact ⟨p,hprime p (by simp),hs,by omega⟩
  | cons r l ih =>
    obtain ⟨hgap,htail⟩ := List.isChain_cons_cons.mp h
    obtain ⟨hp,hrest⟩ := List.forall_mem_cons.mp hprime
    by_cases hr : r + 1049 ≤ n
    · exact ih htail hrest hr
    · exact ⟨p,hp,hs,by omega⟩


lemma tested_list (L : List ℕ)
    (h : L.all (fun p => 2 ≤ p && p < 15625 &&
      (List.range' 2 123).all (fun d => d ≥ p || p % d != 0)) = true) :
    ∀ p ∈ L, Nat.Prime p := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h1
  apply (prime_test 123 h1.1.2).mpr
  refine ⟨h1.1.1,fun d hd hlt => ?_⟩
  have h2 := List.all_eq_true.mp h1.2 d hd
  simpa [not_le_of_gt hlt] using h2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma initial_block {n : ℕ} (hn : 10000 < n) (hu : n < 16384) : 0 < a n := by
  let L : List ℕ := [9001,9049,9103,9157,9209,9257,9311,9349,9403,9439,9491,
    9539,9587,9631,9679,9733,9787,9839,9887,9941,9973,10009,
    10061,10111,10163,10211,10259,10313,10357,10399,10453,10501,10531,
    10567,10613,10667,10711,10753,10799,10853,10903,10957,11003,11057,
    11093,11131,11177,11213,11261,11311,11353,11399,11447,11497,11551,
    11597,11633,11681,11731,11783,11833,11887,11941,11987,12041,12073,
    12119,12163,12211,12263,12301,12347,12401,12451,12503,12553,12601,
    12653,12703,12757,12809,12853,12907,12959,13009,13063,13109,13163,
    13217,13267,13313,13367,13421,13469,13523,13577,13627,13681,13729,
    13781,13831,13883,13933,13967,14011,14057,14107,14159,14207,14251,
    14303,14347,14401,14449,14503,14557,14593,14639,14683,14737,14783,
    14831,14879,14929,14983,15031,15083,15137,15187,15241,15289]
  have h : List.IsChain (fun p q : ℕ => q ≤ p + 54) (8951 :: (L ++ [15335])) := by
    unfold L
    decide +kernel
  have hprime : ∀ q ∈ 8951 :: L, Nat.Prime q := by
    apply tested_list
    unfold L
    decide +kernel
  obtain ⟨p,hp,hl,hr⟩ := span_chain L (n:=n) h hprime (by omega) (by omega)
  exact plateau cert_lo cert_hi (by norm_num) (by decide) hp hl hr


/-- Unconditionally there are arbitrarily late runs of 54 successful arguments. -/
lemma late_runs (m : ℕ) :
    ∃ b : ℕ, m ≤ b ∧ ∀ n : ℕ, b ≤ n → n < b + 54 → 0 < a n := by
  obtain ⟨p,hm,hp⟩ := Nat.exists_infinite_primes m
  exact ⟨p+1049,by omega, fun n hl hu =>
    plateau cert_lo cert_hi (by norm_num) (by decide) hp hl (by omega)⟩


/-- A gap ends at the first event after q or the cutoff N, whichever comes first. -/
lemma clip_spec (N : ℕ) (S : Finset ℕ) :
    let e := fun q : ℕ => (insert N (S.filter (q < ·))).min' (by simp)
    (∀ q, e q ≤ N) ∧ (∀ q r, r ∈ S → q < r → e q ≤ r) ∧
      (∀ q, e q < N → e q ∈ S ∧ q < e q) := by
  intro e
  refine ⟨fun q => min'_le _ _ (mem_insert_self _ _),
    fun q r hr hqr => min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hr,hqr⟩)),?_⟩
  intro q hl
  have h : e q ∈ insert N (S.filter (q < ·)) := min'_mem _ _
  exact mem_filter.mp ((mem_insert.mp h).resolve_left (ne_of_lt hl))

/-- Counts starts of length L windows after each event (shift d = 0 or 1). -/
lemma count_starts {E : Finset ℕ} {e : ℕ → ℕ} {L : ℕ} (d : ℕ)
    (hL : 0 < L) (hs : ∀ q r, r ∈ E → q < r → e q ≤ r) :
    (E.biUnion fun q => Ico (q+d) (e q + 1 - L)).card =
      ∑ q ∈ E, (e q + 1 - (q + d + L)) := by
  let W := fun q => Ico (q+d) (e q + 1 - L)
  have hd : (↑E : Set ℕ).PairwiseDisjoint W := by
    intro q hq r hr hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨h1,h2⟩ := mem_Ico.mp hx
    obtain ⟨h3,h4⟩ := mem_Ico.mp hx'
    rcases lt_or_gt_of_ne hne with h|h
    · have := hs q r hr h
      omega
    · have := hs r q hq h
      omega
  rw [card_biUnion hd]
  apply sum_congr rfl
  intro q _
  rw [Nat.card_Ico]
  omega


lemma constant_rank {q z : ℕ} (hq : q ≤ z)
    (h : ∀ r, q < r → r ≤ z → r.Prime → (2*r+1).Prime → False) : sg z = sg q := by
  unfold sg
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hr,hp,hp'⟩ => ⟨le_of_not_gt (fun h' => h r h' hr hp hp'),hp,hp'⟩,
    fun ⟨hr,hp,hp'⟩ => ⟨hr.trans hq,hp,hp'⟩⟩


/-- Each start counted on the rank side gives an entire interval of good counts. -/
lemma good_starts (X L : ℕ) (hL : 0 < L) :
    let S := (range X).filter fun q => q.Prime ∧ (2*q+1).Prime
    let e := fun q : ℕ => (insert X (S.filter (q < ·))).min' (by simp)
    let A := S.filter fun q => (sg q).Prime ∧ (2*sg q+1).Prime
    ∃ G : Finset ℕ, G.card = (∑ q ∈ A, (e q + 1 - (q+L))) ∧
      ∀ x ∈ G, 0 < x ∧ x + L ≤ X ∧
        ∀ z, x ≤ z → z < x + L → (sg z).Prime ∧ (2*sg z+1).Prime := by
  intro S e A
  obtain ⟨hcut,hnext,_⟩ := clip_spec X S
  refine ⟨A.biUnion (fun q => Ico (q+0) (e q + 1 - L)),
    count_starts 0 hL (fun q r hr h => hnext q r (mem_filter.mp hr).1 h),?_⟩
  intro x hx
  obtain ⟨q,hq,hxq⟩ := mem_biUnion.mp hx
  obtain ⟨hs,hr⟩ := mem_filter.mp hq
  obtain ⟨hqx,hxe⟩ := mem_Ico.mp hxq
  have hp := (mem_filter.mp hs).2.1.two_le
  have he : e q ≤ X := hcut q
  refine ⟨by omega,by omega,?_⟩
  intro z hz hz'
  have heq : sg z = sg q := by
    apply constant_rank (by omega)
    intro r hqr hrz h1 h2
    have hrS : r ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),h1,h2⟩
    have : e q ≤ r := hnext q r hrS hqr
    omega
  rw [heq]
  exact hr


/-- Every prime-free interval appears in the sum of excess ordinary gap lengths.
The inserted zero takes care of intervals before the first prime. -/
lemma bad_starts (U L : ℕ) (hL : 0 < L) :
    let T := insert 0 ((range U).filter Nat.Prime)
    let e := fun p : ℕ => (insert U (T.filter (p < ·))).min' (by simp)
    ∃ B : Finset ℕ, B.card = (∑ p ∈ T, (e p - (p+L))) ∧
      ∀ y, 0 < y → y + L ≤ U →
        (∀ r, y ≤ r → r < y + L → ¬r.Prime) → y ∈ B := by
  intro T e
  obtain ⟨_,hnext,hend⟩ := clip_spec U T
  refine ⟨T.biUnion (fun p => Ico (p+1) (e p + 1 - L)),?_,?_⟩
  · rw [count_starts 1 hL hnext]
    apply sum_congr rfl
    intro p _
    change e p + 1 - (p+1+L) = e p - (p+L)
    omega
  intro y hy hyU hfree
  let R := T.filter (· < y)
  have hR : R.Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,hy⟩⟩
  let p := R.max' hR
  obtain ⟨hp,hpy⟩ := mem_filter.mp (R.max'_mem hR)
  have hyend : y + L ≤ e p := by
    by_contra! he
    obtain ⟨heT,hpe⟩ := hend p (show e p < U by omega)
    have hye : y ≤ e p := by
      by_contra! hey
      have h : e p ≤ p := R.le_max' (e p) (mem_filter.mpr ⟨heT,hey⟩)
      exact (not_lt_of_ge h) hpe
    have hpos : e p ≠ 0 := by omega
    have hprime := (mem_filter.mp ((mem_insert.mp heT).resolve_left hpos)).2
    exact hfree (e p) hye he hprime
  apply mem_biUnion.mpr
  exact ⟨p,hp,mem_Ico.mpr ⟨hpy,by omega⟩⟩


/-- An even index suffices for both members of its consecutive pair. -/
lemma even_successor {n : ℕ} (hn : n % 2 = 0) (ha : 0 < a n) : 0 < a (n+1) := by
  have hs : {t : ℕ | P n t}.Finite := (Set.finite_Iio n).subset fun _ h => h.2.1
  obtain ⟨p,hp⟩ := (Set.ncard_pos hs).mp ha
  obtain ⟨hprime,hlt,hgood⟩ := (show P n p from hp)
  rcases hprime.eq_two_or_odd with h|h
  · subst p
    apply positive (p:=3)
    have e : n+1-3 = n-2 := by omega
    exact ⟨by norm_num,by omega,by rw [e]; exact hgood⟩
  · have he : sg (n+1-p) = sg (n-p) := by
      apply constant_rank (by omega)
      intro r hr hr' hpr _
      rcases hpr.eq_two_or_odd with h2|ho
      · have h1 : n-p = 1 := by omega
        have heq : sg 1 = 0 := by rw [as_list]; decide
        rw [h1,heq] at hgood
        exact Nat.not_prime_zero hgood.1
      · omega
    exact positive (p:=p) ⟨hprime,by omega,by rw [he]; exact hgood⟩


/-- At even n the reflected window can include one more endpoint.
If p = n+1-x is prime and L ≥ 2, then p is odd and x is even.
A good count at x therefore gives the same count at x-1. -/
lemma extra_endpoint {n x p : ℕ} (hn : n % 2 = 0) (hx : x+2 ≤ n)
    (hp : p.Prime) (he : p+x = n+1)
    (hg : (sg x).Prime ∧ (2*sg x+1).Prime) : P n p := by
  have hx2 : 2 < x := by
    by_contra! h
    have hs : sg 2 = 1 := by rw [as_list]; decide
    have hm := sg_mono h
    have hp2 := hg.1.two_le
    omega
  have er : sg x = sg (n-p) := by
    apply constant_rank (by omega)
    intro r hr hr' hrp _
    rcases hp.eq_two_or_odd with h|h <;> rcases hrp.eq_two_or_odd with h'|h' <;> omega
  exact ⟨hp,by omega,by rw [← er]; exact hg⟩


/-- Reflection is injective on starts. Each reflected window either is prime-free,
or can be charged to a representation and an offset at most L. -/
lemma packing {G B : Finset ℕ} {n X U L : ℕ} (hn : n % 2 = 0)
    (hL : 2 ≤ L) (hX : X ≤ n) (hU : n < U)
    (hg : ∀ x ∈ G, 0 < x ∧ x + L ≤ X ∧
        ∀ z, x ≤ z → z < x + L → (sg z).Prime ∧ (2*sg z+1).Prime)
    (hb : ∀ y, 0 < y → y + (L+1) ≤ U →
        (∀ r, y ≤ r → r < y + (L+1) → ¬r.Prime) → y ∈ B) :
    G.card ≤ B.card + a n * (L+1) := by
  classical
  let S := (range n).filter (P n)
  have hc : a n = S.card := by
    have he : {p : ℕ | P n p} = (↑S : Set ℕ) := by
      ext p
      simp only [S,mem_coe,mem_filter,mem_range,Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨h.2.1,h⟩,fun h => h.2⟩
    rw [a,he,Set.ncard_coe_finset]
  let imageStarts := (S ×ˢ range (L+1)).image (fun t => t.1 - t.2)
  let f := fun x => n + 1 - x - L
  have hinj : Set.InjOn f ↑G := by
    intro x hx x' hx' he
    have h1 := (hg x hx).2.1
    have h2 := (hg x' hx').2.1
    unfold f at he
    omega
  have hs : Set.MapsTo f ↑G ↑(B ∪ imageStarts) := by
    intro x hx
    obtain ⟨hx0,hxX,hxg⟩ := hg x hx
    have hy : 0 < f x := by unfold f; omega
    have hy' : f x + (L+1) ≤ U := by unfold f; omega
    apply mem_union.mpr
    by_cases h : ∃ p, f x ≤ p ∧ p < f x + (L+1) ∧ p.Prime
    · right
      obtain ⟨p,hlo,hhi,hp⟩ := h
      have he : f x + L + x = n+1 := by unfold f; omega
      have hpP : P n p := by
        by_cases h : p < f x + L
        · exact ⟨hp,by omega,hxg (n-p) (by omega) (by omega)⟩
        · exact extra_endpoint hn (by omega) hp (by omega) (hxg x le_rfl (by omega))
      have hpS : p ∈ S := mem_filter.mpr ⟨mem_range.mpr hpP.2.1,hpP⟩
      refine mem_image.mpr ⟨(p,p-f x),mem_product.mpr ⟨hpS,mem_range.mpr ?_⟩,?_⟩
      · change p-f x < L+1
        omega
      · change p-(p-f x) = f x
        omega
    · left
      exact hb (f x) hy hy' (fun r h1 h2 hp => h ⟨r,h1,h2,hp⟩)
  calc
    G.card ≤ (B ∪ imageStarts).card := card_le_card_of_injOn f hs hinj
    _ ≤ B.card + imageStarts.card := card_union_le _ _
    _ ≤ B.card + (S ×ˢ range (L+1)).card := Nat.add_le_add_left card_image_le _
    _ = B.card + a n * (L+1) := by rw [card_product,card_range,hc]


/-- For the lower bound it suffices to count only gaps of length at least 2L. -/
lemma long_gaps (A : Finset ℕ) (e : ℕ → ℕ) (L : ℕ) :
    (A.filter fun q => q+2*L ≤ e q).card * L ≤ ∑ q ∈ A, (e q + 1 - (q+L)) := by
  calc
    _ = ∑ _q ∈ A.filter (fun q => q+2*L ≤ e q), L := by simp
    _ ≤ _ := by
      rw [sum_filter]
      apply sum_le_sum
      intro q _
      split <;> omega

/-- An alternative route to the upper bound uses a second moment at a shorter
cutoff. The inequality follows by completing the square on each long gap. -/
lemma shifted_bound (T : Finset ℕ) (e : ℕ → ℕ) (L d : ℕ) (hd : d ≤ L) :
    4*d * (∑ p ∈ T, (e p - (p+L))) ≤ ∑ p ∈ T, (e p - (p+(L-d)))^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  by_cases h : e p ≤ p+L
  · rw [Nat.sub_eq_zero_of_le h,mul_zero]
    exact Nat.zero_le _
  · have he : e p - (p+(L-d)) = (e p - (p+L)) + d := by omega
    rw [he]
    generalize e p - (p+L) = b
    zify
    nlinarith [sq_nonneg ((b : ℤ) - d)]


/-- Lower bound for the total excess of gaps after Sophie Germain primes
whose index in their own sequence is also a Sophie Germain prime. -/
def H1 : Prop :=
  ∀ k : ℕ, 14 ≤ k →
    let X := 2^k
    let L := k*k/3
    let S := (range X).filter fun q => q.Prime ∧ (2*q+1).Prime
    let e := fun q : ℕ => (insert X (S.filter (q < ·))).min' (by simp)
    let A := S.filter fun q => (sg q).Prime ∧ (2*sg q+1).Prime
    2^(k+1)/k^3 ≤ ∑ q ∈ A, (e q + 1 - (q+L))

/-- Upper bound for the total excess of ordinary prime gaps. -/
def H2 : Prop :=
  ∀ k : ℕ, 14 ≤ k →
    let U := 2^(k+1)
    let L := k*k/3 + 1
    let T := insert 0 ((range U).filter Nat.Prime)
    let e := fun p : ℕ => (insert U (T.filter (p < ·))).min' (by simp)
    (∑ p ∈ T, (e p - (p+L))) < 2^(k+1)/k^3

theorem main : H1 → H2 → OMA.R_oeis_a237815_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases h : n < 16384
  · exact initial_block hn h
  suffices hs : ∀ m, 16384 ≤ m → m % 2 = 0 → 0 < a m by
    by_cases hn' : n % 2 = 0
    · exact hs n (by omega) hn'
    · have hp := even_successor (n:=n-1) (by omega) (hs (n-1) (by omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hp
  clear h hn n
  intro n hn heven
  let k := Nat.log 2 n
  have hk : 14 ≤ k := Nat.le_log_of_pow_le (by decide) (show 2^14 ≤ n by omega)
  have hX : 2^k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hU : n < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hL : 2 ≤ k*k/3 := by
    have := Nat.mul_le_mul hk hk
    omega
  obtain ⟨G,hG,hg⟩ := good_starts (2^k) (k*k/3) (by omega)
  obtain ⟨B,hB,hb⟩ := bad_starts (2^(k+1)) (k*k/3+1) (by omega)
  have hlo : 2^(k+1)/k^3 ≤ G.card := hG.symm ▸ h₁ k hk
  have hhi : B.card < 2^(k+1)/k^3 := hB.symm ▸ h₂ k hk
  have hc := packing heven hL hX hU hg hb
  by_contra! h0
  rw [Nat.eq_zero_of_le_zero h0,zero_mul,add_zero] at hc
  exact (not_le.mpr (hhi.trans_le hlo)) hc

end OMA.R_oeis_a237815_R1_H2_R1
