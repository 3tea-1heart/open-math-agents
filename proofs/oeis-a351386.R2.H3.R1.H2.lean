import OMAReductions.R_oeis_a351386_R2_H3_R1

/-!
# Finite Range Verification for `oeis-a351386.R2.H3.R1.H2` (`50000 <= n < 1000000`)

Proves the weighted prime-counting inequality for all `50000 <= n < 1000000`:
  `3 * sum_{p in (n/13, n/2], p prime} w(n/p) <= 2 * (pi(n) - pi(n/2))`
by decomposing the LHS into 7 prime-counting intervals `pi(n/q) - pi(n/(q+1))`,
covering `[50000, 999999]` by 51 monotone blocks `[L, R]` with multiple-of-30 endpoints,
and verifying exact values of `pi(x)` at all 667 distinct endpoints in a single
wheel-30 tiered primorial-GCD sweep from `1020` to `939240` via `decide +kernel`.
-/

namespace OeisA351386H2

open Finset

def pi (x : ℕ) : ℕ := ((Icc 1 x).filter Nat.Prime).card

def isPMin (m : ℕ) : Bool := decide (2 ≤ m) && (m.minFac == m)

lemma isPMin_iff (m : ℕ) : isPMin m = true ↔ Nat.Prime m := by
  simp only [isPMin, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hm, hmf⟩
    have hm1 : m ≠ 1 := by omega
    rw [← hmf]; exact Nat.minFac_prime hm1
  · intro hp; exact ⟨hp.two_le, hp.minFac_eq⟩

lemma pi_1020 : pi 1020 = 171 := by
  unfold pi
  have h1 : Icc 1 1020 = (List.range' 1 1020).toFinset := by
    ext m; simp only [mem_Icc, List.mem_toFinset, List.mem_range']
    constructor
    · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [h1]
  have hflt : ((List.range' 1 1020).toFinset.filter Nat.Prime) =
      ((List.range' 1 1020).filter isPMin).toFinset := by
    ext m; simp only [mem_filter, List.mem_toFinset, List.mem_filter, isPMin_iff]
  have hnd : (List.range' 1 1020).Nodup := List.nodup_range'
  rw [hflt, List.toFinset_card_of_nodup (hnd.filter isPMin)]
  decide +kernel

lemma pi_add_Ioc (x y : ℕ) (hxy : x ≤ y) :
    pi y = pi x + ((Ioc x y).filter Nat.Prime).card := by
  unfold pi
  have hdisj : Disjoint ((Icc 1 x).filter Nat.Prime) ((Ioc x y).filter Nat.Prime) := by
    rw [disjoint_left]
    intro m hm1 hm2
    simp only [mem_filter, mem_Icc, mem_Ioc] at hm1 hm2; omega
  rw [← card_union_of_disjoint hdisj]
  congr 1; ext m
  simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    by_cases hmx : m ≤ x
    · left; exact ⟨⟨h1, hmx⟩, hp⟩
    · right; exact ⟨⟨by omega, h2⟩, hp⟩
  · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
    · exact ⟨⟨h1, h2.trans hxy⟩, hp⟩
    · exact ⟨⟨by omega, h2⟩, hp⟩

lemma pi_mono {x y : ℕ} (h : x ≤ y) : pi x ≤ pi y := by
  rw [pi_add_Ioc x y h]; omega

lemma card_Icc_succ_prime (a b : ℕ) (hab : a ≤ b) :
    ((Icc (a + 1) b).filter Nat.Prime).card = pi b - pi a := by
  have heq : Icc (a + 1) b = Ioc a b := by ext m; simp only [mem_Icc, mem_Ioc]; omega
  rw [heq]; have h := pi_add_Ioc a b hab; omega

def gcdFast : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, b => if b == 0 then a else gcdFast fuel b (a % b)

lemma mod_lt_half {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) : 2 * (a % b) < a := by
  by_cases h : 2 * b ≤ a
  · have := Nat.mod_lt a hb; omega
  · have hq : a / b = 1 := by
      have h1 : 1 ≤ a / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
      have h2 : a / b < 2 := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
      omega
    have := Nat.div_add_mod a b
    rw [hq] at this; omega

lemma gcdFast_two_step (k : ℕ) : ∀ a b, b < a → a < 2 ^ k → gcdFast (2 * k + 1) a b = Nat.gcd a b := by
  induction k with
  | zero =>
    intro a b hba ha
    have hb0 : b = 0 := by omega
    subst hb0; simp [gcdFast]
  | succ k ih =>
    intro a b hba ha
    by_cases hb0 : b = 0
    · subst hb0; simp [gcdFast]
    · have hb0' : (b == 0) = false := by simp [hb0]
      have hstep1 : gcdFast (2 * (k + 1) + 1) a b = gcdFast (2 * k + 2) b (a % b) := by
        show gcdFast ((2 * k + 2) + 1) a b = _
        simp only [gcdFast, hb0', Bool.false_eq_true, ↓reduceIte]
      rw [hstep1]
      have hgcd1 : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
      rw [hgcd1]
      by_cases hr0 : a % b = 0
      · rw [hr0]; simp [gcdFast]
      · have hr0' : (a % b == 0) = false := by simp [hr0]
        have hstep2 : gcdFast (2 * k + 2) b (a % b) = gcdFast (2 * k + 1) (a % b) (b % (a % b)) := by
          show gcdFast ((2 * k + 1) + 1) b (a % b) = _
          simp only [gcdFast, hr0', Bool.false_eq_true, ↓reduceIte]
        rw [hstep2]
        have hgcd2 : Nat.gcd b (a % b) = Nat.gcd (a % b) (b % (a % b)) := by
          rw [Nat.gcd_comm b (a % b), Nat.gcd_rec (a % b) b, Nat.gcd_comm]
        rw [hgcd2]
        have hlt1 : b % (a % b) < a % b := Nat.mod_lt b (by omega)
        have hhalf : 2 * (a % b) < a := mod_lt_half (by omega) (by omega)
        have hlt2 : a % b < 2 ^ k := by rw [pow_succ] at ha; omega
        exact ih (a % b) (b % (a % b)) hlt1 hlt2

def isPM (P m : ℕ) : Bool :=
  if m % 7 == 0 || m % 11 == 0 || m % 13 == 0 || m % 17 == 0 ||
     m % 19 == 0 || m % 23 == 0 || m % 29 == 0 then false
  else gcdFast 41 m (P % m) == 1

lemma coprime_list_prod {m : ℕ} (hm : Nat.Prime m) :
    ∀ (ps : List ℕ), (∀ q ∈ ps, 0 < q ∧ q < m) → Nat.Coprime m ps.prod
  | [], _ => Nat.coprime_one_right m
  | q :: qs, hq => by
    rw [List.prod_cons]
    refine Nat.Coprime.mul_right ?_ (coprime_list_prod hm qs fun r hr => hq r (List.mem_cons_of_mem _ hr))
    rw [hm.coprime_iff_not_dvd]
    intro hdvd
    have hlt := hq q List.mem_cons_self
    have := Nat.le_of_dvd hlt.1 hdvd; omega

lemma isPM_iff {P B m : ℕ} {ps : List ℕ}
    (hB31 : 31 ≤ B)
    (hPeq : P = ps.prod)
    (hps_le : ∀ q ∈ ps, 0 < q ∧ q ≤ B)
    (hP_dvd : ∀ p : ℕ, 31 ≤ p → p ≤ B → p.Prime → P % p = 0)
    (hm_lo : B < m) (hm_hi : m < B * B) (hm_cap : m < 2 ^ 20)
    (h2 : m % 2 ≠ 0) (h3 : m % 3 ≠ 0) (h5 : m % 5 ≠ 0) :
    isPM P m = true ↔ Nat.Prime m := by
  have hgcd_eq : gcdFast 41 m (P % m) = Nat.gcd m P := by
    have hmodlt : P % m < m := Nat.mod_lt P (by omega)
    rw [gcdFast_two_step 20 m (P % m) hmodlt hm_cap]
    rw [Nat.gcd_comm m (P % m), ← Nat.gcd_rec m P]
  unfold isPM
  constructor
  · intro h
    split_ifs at h with hsm
    rw [beq_iff_eq, hgcd_eq] at h
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hsm
    by_contra hnp
    have hm1 : m ≠ 1 := by omega
    let p := m.minFac
    have hp_pr : p.Prime := Nat.minFac_prime hm1
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp_sq : p * p ≤ m := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hp_le : p ≤ B := by nlinarith
    have hp_ge : 31 ≤ p := by
      by_contra hlt
      push Not at hlt
      have hp2 : p ≠ 2 := fun he => h2 (Nat.mod_eq_zero_of_dvd (he ▸ hp_dvd))
      have hp3 : p ≠ 3 := fun he => h3 (Nat.mod_eq_zero_of_dvd (he ▸ hp_dvd))
      have hp5 : p ≠ 5 := fun he => h5 (Nat.mod_eq_zero_of_dvd (he ▸ hp_dvd))
      have hp7 : p ≠ 7 := fun he => hsm.1.1.1.1.1.1 (Nat.mod_eq_zero_of_dvd (he ▸ hp_dvd))
      have hp11 : p ≠ 11 := fun he => hsm.1.1.1.1.1.2 (Nat.mod_eq_zero_of_dvd (he ▸ hp_dvd))
      have hp13 : p ≠ 13 := fun he => hsm.1.1.1.1.2 (Nat.mod_eq_zero_of_dvd (he ▸ hp_dvd))
      have hp17 : p ≠ 17 := fun he => hsm.1.1.1.2 (Nat.mod_eq_zero_of_dvd (he ▸ hp_dvd))
      have hp19 : p ≠ 19 := fun he => hsm.1.1.2 (Nat.mod_eq_zero_of_dvd (he ▸ hp_dvd))
      have hp23 : p ≠ 23 := fun he => hsm.1.2 (Nat.mod_eq_zero_of_dvd (he ▸ hp_dvd))
      have hp29 : p ≠ 29 := fun he => hsm.2 (Nat.mod_eq_zero_of_dvd (he ▸ hp_dvd))
      interval_cases p <;> first | omega | exact absurd hp_pr (by decide)
    have hp_dvdP : p ∣ P := Nat.dvd_of_mod_eq_zero (hP_dvd p hp_ge hp_le hp_pr)
    have hp_dvd1 : p ∣ 1 := h ▸ Nat.dvd_gcd hp_dvd hp_dvdP
    have := Nat.le_of_dvd (by decide) hp_dvd1
    exact absurd hp_pr.two_le (by omega)
  · intro hm_pr
    have hnot : ∀ d : ℕ, 2 ≤ d → d < m → m % d ≠ 0 := by
      intro d hd1 hd2 hmod
      have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
      rcases hm_pr.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
    have hsm : (m % 7 == 0 || m % 11 == 0 || m % 13 == 0 || m % 17 == 0 ||
        m % 19 == 0 || m % 23 == 0 || m % 29 == 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨⟨⟨⟨⟨⟨hnot 7 (by omega) (by omega), hnot 11 (by omega) (by omega)⟩,
        hnot 13 (by omega) (by omega)⟩, hnot 17 (by omega) (by omega)⟩,
        hnot 19 (by omega) (by omega)⟩, hnot 23 (by omega) (by omega)⟩,
        hnot 29 (by omega) (by omega)⟩
    rw [if_neg (by rw [hsm]; decide), beq_iff_eq, hgcd_eq, hPeq]
    exact coprime_list_prod hm_pr ps fun q hq => ⟨(hps_le q hq).1, lt_of_le_of_lt (hps_le q hq).2 hm_lo⟩

def cntW30 (P x : ℕ) : ℕ :=
  (if isPM P (x + 1) then 1 else 0) +
  (if isPM P (x + 7) then 1 else 0) +
  (if isPM P (x + 11) then 1 else 0) +
  (if isPM P (x + 13) then 1 else 0) +
  (if isPM P (x + 17) then 1 else 0) +
  (if isPM P (x + 19) then 1 else 0) +
  (if isPM P (x + 23) then 1 else 0) +
  (if isPM P (x + 29) then 1 else 0)

lemma card_Ioc_w30 {P B k : ℕ} {ps : List ℕ}
    (hB31 : 31 ≤ B) (hPeq : P = ps.prod) (hps_le : ∀ q ∈ ps, 0 < q ∧ q ≤ B)
    (hP_dvd : ∀ p : ℕ, 31 ≤ p → p ≤ B → p.Prime → P % p = 0)
    (hk_lo : B < 30 * k) (hk_hi : 30 * (k + 1) < B * B) (hk_cap : 30 * (k + 1) < 2 ^ 20) :
    ((Ioc (30 * k) (30 * (k + 1))).filter Nat.Prime).card = cntW30 P (30 * k) := by
  let x := 30 * k
  have hsub : (Ioc x (x + 30)).filter Nat.Prime =
      ({x + 1, x + 7, x + 11, x + 13, x + 17, x + 19, x + 23, x + 29} : Finset ℕ).filter Nat.Prime := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      have hm_gt5 : 5 < m := by omega
      have h2m : m % 2 ≠ 0 := fun h => by
        rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
      have h3m : m % 3 ≠ 0 := fun h => by
        rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
      have h5m : m % 5 ≠ 0 := fun h => by
        rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
      have hr : m - x ≤ 30 ∧ 1 ≤ m - x := by omega
      have hx30 : x % 30 = 0 := by omega
      obtain ⟨r, hr1, hr2, rfl⟩ : ∃ r, 1 ≤ r ∧ r ≤ 30 ∧ m = x + r := ⟨m - x, by omega, by omega, by omega⟩
      refine ⟨?_, hp⟩
      interval_cases r <;> omega
    · rintro ⟨hm, hp⟩
      refine ⟨?_, hp⟩
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have heq30 : 30 * (k + 1) = x + 30 := by omega
  rw [heq30, hsub]
  have hiff : ∀ r ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ),
      (isPM P (x + r) = true ↔ Nat.Prime (x + r)) := by
    intro r hr
    have hr_ok : r ≤ 29 ∧ (x + r) % 2 ≠ 0 ∧ (x + r) % 3 ≠ 0 ∧ (x + r) % 5 ≠ 0 := by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact isPM_iff hB31 hPeq hps_le hP_dvd (by omega) (by omega) (by omega) hr_ok.2.1 hr_ok.2.2.1 hr_ok.2.2.2
  have hc : ∀ (S : Finset ℕ), (S.filter Nat.Prime).card = ∑ m ∈ S, if Nat.Prime m then 1 else 0 := by
    intro S; rw [Finset.card_filter]
  rw [hc]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
  unfold cntW30
  have h1 := hiff 1 (by decide); have h7 := hiff 7 (by decide)
  have h11 := hiff 11 (by decide); have h13 := hiff 13 (by decide)
  have h17 := hiff 17 (by decide); have h19 := hiff 19 (by decide)
  have h23 := hiff 23 (by decide); have h29 := hiff 29 (by decide)
  simp only [← h1, ← h7, ← h11, ← h13, ← h17, ← h19, ← h23, ← h29]
  dsimp only [x]
  omega

def countBlocks (P : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, x, acc => countBlocks P n (x + 30) (acc + cntW30 P x)

lemma countBlocks_add (P : ℕ) : ∀ n x acc, countBlocks P n x acc = acc + countBlocks P n x 0
  | 0, _, acc => by simp [countBlocks]
  | n + 1, x, acc => by
    simp only [countBlocks]
    rw [countBlocks_add P n (x + 30) (acc + cntW30 P x),
        countBlocks_add P n (x + 30) (0 + cntW30 P x)]
    omega

lemma pi_add_blocks {P B : ℕ} {ps : List ℕ}
    (hB31 : 31 ≤ B) (hPeq : P = ps.prod) (hps_le : ∀ q ∈ ps, 0 < q ∧ q ≤ B)
    (hP_dvd : ∀ p : ℕ, 31 ≤ p → p ≤ B → p.Prime → P % p = 0) :
    ∀ n k, B < 30 * k → 30 * (k + n) < B * B → 30 * (k + n) < 2 ^ 20 →
      pi (30 * (k + n)) = pi (30 * k) + countBlocks P n (30 * k) 0
  | 0, k, _, _, _ => by simp [countBlocks]
  | n + 1, k, hlo, hhi, hcap => by
    have h1 : pi (30 * (k + 1)) = pi (30 * k) + cntW30 P (30 * k) := by
      rw [pi_add_Ioc (30 * k) (30 * (k + 1)) (by omega),
          card_Ioc_w30 hB31 hPeq hps_le hP_dvd hlo (by omega) (by omega)]
    have h2 := pi_add_blocks hB31 hPeq hps_le hP_dvd n (k + 1) (by omega) (by omega) (by omega)
    have hkn : k + (n + 1) = (k + 1) + n := by omega
    rw [hkn, h2, h1]
    simp only [countBlocks]
    rw [countBlocks_add P n (30 * k + 30) (0 + cntW30 P (30 * k))]
    have h30 : 30 * (k + 1) = 30 * k + 30 := by omega
    rw [h30]; omega

def checkSegs30 (P B : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | x, c, (x', c') :: rest =>
    decide (x ≤ x') && decide (x % 30 = 0) && decide (x' % 30 = 0) &&
    decide (B < x) && decide (x' < B * B) && decide (x' < 2 ^ 20) &&
    (c + countBlocks P ((x' - x) / 30) x 0 == c') &&
    checkSegs30 P B x' c' rest

lemma checkSegs30_sound {P B : ℕ} {ps : List ℕ}
    (hB31 : 31 ≤ B) (hPeq : P = ps.prod) (hps_le : ∀ q ∈ ps, 0 < q ∧ q ≤ B)
    (hP_dvd : ∀ p : ℕ, 31 ≤ p → p ≤ B → p.Prime → P % p = 0) :
    ∀ (segs : List (ℕ × ℕ)) (x c : ℕ),
      checkSegs30 P B x c segs = true → pi x = c → ∀ p ∈ segs, pi p.1 = p.2
  | [], _, _, _, _, _, hp => by simp at hp
  | (x', c') :: rest, x, c, hchk, hpi, p, hp => by
    simp only [checkSegs30, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨hle, hx30⟩, hx'30⟩, hlo⟩, hhi⟩, hcap⟩, hcnt⟩, hrest⟩ := hchk
    have hx_eq : x = 30 * (x / 30) := by omega
    have hx'_eq : x' = 30 * (x / 30 + (x' - x) / 30) := by omega
    have hpi' : pi x' = c' := by
      rw [hx'_eq, pi_add_blocks hB31 hPeq hps_le hP_dvd ((x' - x) / 30) (x / 30)
          (by omega) (by omega) (by omega), ← hx_eq, hpi, hcnt]
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hpi'
    · exact checkSegs30_sound hB31 hPeq hps_le hP_dvd rest x' c' hrest hpi' p hmem

inductive PiTree where
  | leaf : PiTree
  | node : ℕ → ℕ → PiTree → PiTree → PiTree

def PiTree.get : PiTree → ℕ → Option ℕ
  | .leaf, _ => none
  | .node x v l r, q =>
    if q == x then some v
    else if q < x then l.get q
    else r.get q

def PiTree.toList : PiTree → List (ℕ × ℕ)
  | .leaf => []
  | .node x v l r => l.toList ++ [(x, v)] ++ r.toList

lemma PiTree.mem_toList_of_get : ∀ {t : PiTree} {q v : ℕ},
    t.get q = some v → (q, v) ∈ t.toList
  | .leaf, _, _, h => by simp [PiTree.get] at h
  | .node x w l r, q, v, h => by
    simp only [PiTree.get] at h
    simp only [PiTree.toList, List.mem_append, List.mem_singleton]
    by_cases he : q == x
    · rw [if_pos he] at h; rw [beq_iff_eq] at he; injection h with hv
      left; right; exact Prod.ext he hv.symm
    · rw [if_neg he] at h
      by_cases hlt : q < x
      · rw [if_pos hlt] at h; left; left; exact PiTree.mem_toList_of_get h
      · rw [if_neg hlt] at h; right; exact PiTree.mem_toList_of_get h

lemma PiTree.get_sound {t : PiTree} (hall : ∀ p ∈ t.toList, pi p.1 = p.2)
    {x v : ℕ} (hg : t.get x = some v) : pi x = v :=
  hall (x, v) (PiTree.mem_toList_of_get hg)

def weight (q : ℕ) : ℕ :=
  match q with | 3 | 5 | 7 | 9 | 11 => 1 | 8 | 12 => 2 | _ => 0

lemma div_eq_iff_mem_Icc {n p q : ℕ} (hp : 0 < p) (hq : 1 ≤ q) :
    n / p = q ↔ p ∈ Icc (n / (q + 1) + 1) (n / q) := by
  rw [mem_Icc]
  constructor
  · intro h
    have h1 : q * p ≤ n := by rw [← h]; exact Nat.div_mul_le_self n p
    have h2 : n < (q + 1) * p := by
      have := Nat.lt_div_mul_add (a := n) hp; rw [h] at this; linarith
    have hle : p ≤ n / q := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by linarith)
    have hlt : n / (q + 1) < p := (Nat.div_lt_iff_lt_mul (by omega : 0 < q + 1)).mpr (by linarith)
    omega
  · intro ⟨h1, h2⟩
    have hle : p * q ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp h2
    have hlt : n < p * (q + 1) := (Nat.div_lt_iff_lt_mul (by omega : 0 < q + 1)).mp (by omega)
    have hge : q ≤ n / p := (Nat.le_div_iff_mul_le hp).mpr (by linarith)
    have hle' : n / p < q + 1 := (Nat.div_lt_iff_lt_mul hp).mpr (by linarith)
    omega

lemma sum_eq_pi_diff (n : ℕ) (_hn : 256 ≤ n) :
    (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime, weight (n / p)) =
      (pi (n / 3) - pi (n / 4)) + (pi (n / 5) - pi (n / 6)) + (pi (n / 7) - pi (n / 8)) +
      2 * (pi (n / 8) - pi (n / 9)) + (pi (n / 9) - pi (n / 10)) +
      (pi (n / 11) - pi (n / 12)) + 2 * (pi (n / 12) - pi (n / 13)) := by
  have hpart : ∀ q ∈ ({3, 5, 7, 8, 9, 11, 12} : Finset ℕ),
      ((Icc (n / 13 + 1) (n / 2)).filter Nat.Prime).filter (fun p => n / p = q) =
        (Icc (n / (q + 1) + 1) (n / q)).filter Nat.Prime := by
    intro q hq
    have hq3 : 3 ≤ q ∧ q ≤ 12 := by
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    ext p
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, _⟩, hp⟩, hdiv⟩
      have hm := (div_eq_iff_mem_Icc hp.pos (by omega)).mp hdiv
      rw [mem_Icc] at hm; exact ⟨hm, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      have hdiv := (div_eq_iff_mem_Icc hp.pos (by omega)).mpr (mem_Icc.mpr ⟨h1, h2⟩)
      have hle2 : n / q ≤ n / 2 := Nat.div_le_div_left (by omega) (by decide)
      have hge13 : n / 13 ≤ n / (q + 1) := Nat.div_le_div_left (by omega) (by omega)
      exact ⟨⟨⟨by omega, by omega⟩, hp⟩, hdiv⟩
  let S := (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime
  have hsum : ∑ p ∈ S, weight (n / p) =
      ∑ q ∈ ({3, 5, 7, 8, 9, 11, 12} : Finset ℕ), weight q * (S.filter (fun p => n / p = q)).card := by
    have h1 : ∑ p ∈ S, weight (n / p) =
        ∑ p ∈ S, ∑ q ∈ ({3, 5, 7, 8, 9, 11, 12} : Finset ℕ), if n / p = q then weight q else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_ite_eq]
      simp only [mem_insert, mem_singleton]
      generalize n / p = q
      by_cases hq : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 11 ∨ q = 12
      · rw [if_pos hq]
      · rw [if_neg hq]; unfold weight; split <;> simp_all
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum]
  have hcards : ∀ q ∈ ({3, 5, 7, 8, 9, 11, 12} : Finset ℕ),
      (S.filter (fun p => n / p = q)).card = pi (n / q) - pi (n / (q + 1)) := by
    intro q hq
    rw [hpart q hq]
    have hq1 : 1 ≤ q := by
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact card_Icc_succ_prime (n / (q + 1)) (n / q) (Nat.div_le_div_left (by omega) (by omega))
  rw [Finset.sum_congr rfl (fun q hq => by rw [hcards q hq])]
  simp [weight]; omega

def fl30 (x : ℕ) : ℕ := (x / 30) * 30
def cl30 (x : ℕ) : ℕ := ((x + 29) / 30) * 30

lemma fl30_le (x : ℕ) : fl30 x ≤ x := by unfold fl30; omega
lemma le_cl30 (x : ℕ) : x ≤ cl30 x := by unfold cl30; omega

def optGuard (o : Option ℕ) (f : ℕ → Bool) : Bool :=
  match o with | none => false | some v => f v

lemma optGuard_eq_true {o : Option ℕ} {f : ℕ → Bool} (h : optGuard o f = true) :
    ∃ v, o = some v ∧ f v = true := by
  cases o with
  | none => simp [optGuard] at h
  | some v => exact ⟨v, rfl, h⟩

def checkBlock (t : PiTree) (L R : ℕ) : Bool :=
  optGuard (t.get (fl30 L)) fun pL =>
  optGuard (t.get (cl30 (R / 2))) fun pR2 =>
  optGuard (t.get (cl30 (R / 3))) fun pR3 =>
  optGuard (t.get (fl30 (L / 4))) fun pL4 =>
  optGuard (t.get (cl30 (R / 5))) fun pR5 =>
  optGuard (t.get (fl30 (L / 6))) fun pL6 =>
  optGuard (t.get (cl30 (R / 7))) fun pR7 =>
  optGuard (t.get (fl30 (L / 8))) fun pL8 =>
  optGuard (t.get (cl30 (R / 8))) fun pR8 =>
  optGuard (t.get (fl30 (L / 9))) fun pL9 =>
  optGuard (t.get (cl30 (R / 9))) fun pR9 =>
  optGuard (t.get (fl30 (L / 10))) fun pL10 =>
  optGuard (t.get (cl30 (R / 11))) fun pR11 =>
  optGuard (t.get (fl30 (L / 12))) fun pL12 =>
  optGuard (t.get (cl30 (R / 12))) fun pR12 =>
  optGuard (t.get (fl30 (L / 13))) fun pL13 =>
  decide (L ≤ R) &&
  decide (3 * ((pR3 - pL4) + (pR5 - pL6) + (pR7 - pL8) +
    2 * (pR8 - pL9) + (pR9 - pL10) + (pR11 - pL12) + 2 * (pR12 - pL13)) ≤ 2 * (pL - pR2))

lemma checkBlock_sound {t : PiTree} (ht : ∀ x v, t.get x = some v → pi x = v)
    {L R n : ℕ} (hchk : checkBlock t L R = true) (hL : 50000 ≤ L) (hnL : L ≤ n) (hnR : n ≤ R) :
    3 * (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime, weight (n / p))
      ≤ 2 * ((Icc (n / 2 + 1) n).filter Nat.Prime).card := by
  unfold checkBlock at hchk
  obtain ⟨pL, h1, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pR2, h2, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pR3, h3, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pL4, h4, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pR5, h5, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pL6, h6, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pR7, h7, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pL8, h8, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pR8, h9, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pL9, h10, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pR9, h11, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pL10, h12, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pR11, h13, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pL12, h14, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pR12, h15, hchk⟩ := optGuard_eq_true hchk
  obtain ⟨pL13, h16, hchk⟩ := optGuard_eq_true hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have e1 := ht _ _ h1; have e2 := ht _ _ h2; have e3 := ht _ _ h3; have e4 := ht _ _ h4
  have e5 := ht _ _ h5; have e6 := ht _ _ h6; have e7 := ht _ _ h7; have e8 := ht _ _ h8
  have e9 := ht _ _ h9; have e10 := ht _ _ h10; have e11 := ht _ _ h11; have e12 := ht _ _ h12
  have e13 := ht _ _ h13; have e14 := ht _ _ h14; have e15 := ht _ _ h15; have e16 := ht _ _ h16
  rw [sum_eq_pi_diff n (by omega), card_Icc_succ_prime (n / 2) n (Nat.div_le_self n 2)]
  have d0 : pL - pR2 ≤ pi n - pi (n / 2) :=
    tsub_le_tsub (e1 ▸ pi_mono ((fl30_le L).trans hnL))
      (e2 ▸ pi_mono ((Nat.div_le_div_right hnR).trans (le_cl30 _)))
  have d1 : pi (n / 3) - pi (n / 4) ≤ pR3 - pL4 :=
    tsub_le_tsub (e3 ▸ pi_mono ((Nat.div_le_div_right hnR).trans (le_cl30 _)))
      (e4 ▸ pi_mono ((fl30_le _).trans (Nat.div_le_div_right hnL)))
  have d2 : pi (n / 5) - pi (n / 6) ≤ pR5 - pL6 :=
    tsub_le_tsub (e5 ▸ pi_mono ((Nat.div_le_div_right hnR).trans (le_cl30 _)))
      (e6 ▸ pi_mono ((fl30_le _).trans (Nat.div_le_div_right hnL)))
  have d3 : pi (n / 7) - pi (n / 8) ≤ pR7 - pL8 :=
    tsub_le_tsub (e7 ▸ pi_mono ((Nat.div_le_div_right hnR).trans (le_cl30 _)))
      (e8 ▸ pi_mono ((fl30_le _).trans (Nat.div_le_div_right hnL)))
  have d4 : pi (n / 8) - pi (n / 9) ≤ pR8 - pL9 :=
    tsub_le_tsub (e9 ▸ pi_mono ((Nat.div_le_div_right hnR).trans (le_cl30 _)))
      (e10 ▸ pi_mono ((fl30_le _).trans (Nat.div_le_div_right hnL)))
  have d5 : pi (n / 9) - pi (n / 10) ≤ pR9 - pL10 :=
    tsub_le_tsub (e11 ▸ pi_mono ((Nat.div_le_div_right hnR).trans (le_cl30 _)))
      (e12 ▸ pi_mono ((fl30_le _).trans (Nat.div_le_div_right hnL)))
  have d6 : pi (n / 11) - pi (n / 12) ≤ pR11 - pL12 :=
    tsub_le_tsub (e13 ▸ pi_mono ((Nat.div_le_div_right hnR).trans (le_cl30 _)))
      (e14 ▸ pi_mono ((fl30_le _).trans (Nat.div_le_div_right hnL)))
  have d7 : pi (n / 12) - pi (n / 13) ≤ pR12 - pL13 :=
    tsub_le_tsub (e15 ▸ pi_mono ((Nat.div_le_div_right hnR).trans (le_cl30 _)))
      (e16 ▸ pi_mono ((fl30_le _).trans (Nat.div_le_div_right hnL)))
  linarith only [hchk.2, d0, d1, d2, d3, d4, d5, d6, d7]

def checkCover (t : PiTree) : ℕ → List (ℕ × ℕ) → Bool
  | cur, [] => decide (1000000 ≤ cur)
  | cur, (L, R) :: rest =>
    decide (L ≤ cur) && decide (50000 ≤ L) && checkBlock t L R && checkCover t (R + 1) rest

lemma checkCover_sound {t : PiTree} (ht : ∀ x v, t.get x = some v → pi x = v) :
    ∀ (bs : List (ℕ × ℕ)) (cur : ℕ), checkCover t cur bs = true →
      ∀ n, cur ≤ n → n < 1000000 →
        3 * (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime, weight (n / p))
          ≤ 2 * ((Icc (n / 2 + 1) n).filter Nat.Prime).card
  | [], cur, hchk, n, hcn, hn1e6 => by
    simp only [checkCover, decide_eq_true_eq] at hchk; omega
  | (L, R) :: rest, cur, hchk, n, hcn, hn1e6 => by
    simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hLc, h50k⟩, hblk⟩, hrest⟩ := hchk
    by_cases hnR : n ≤ R
    · exact checkBlock_sound ht hblk h50k (by omega) hnR
    · exact checkCover_sound ht rest (R + 1) hrest n (by omega) hn1e6

def ps1 : List ℕ := [31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499]
def ps2 : List ℕ := [31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743]
def ps3 : List ℕ := [31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971]

def P1 : ℕ := 19297132133290726813971018815316643222021007906050796890654944141103983485386407719010740093278496405421577698502654892748057682700473269430201809722261198425526265249870535462242964827416584698443
def P2 : ℕ := 448827387686707952769991671485502629441555262423127074156674015796979349843441208837371385738531892537350703485207228528074840677311839587530397035443593135154804823076829632276706329389826893917055319307933572943807427112895912467784481614885754036847791539091203049042370635828533147097083997460777
def P3 : ℕ := 3191107281645021690205854110905460762326141060595003434304910321723360910294772691257878869658324925597636277561320808174917156802129630843761338330956254591700529590963912633517577774910890846463479444404542556239788213796775967845776065195626392854677287209505224179148596596393452689156116242646016620476977653332136924266863777506422676212610928228352058460119332480958086101124488410204881

def hP1_eq : PLift (P1 = ps1.prod) := ⟨by decide +kernel⟩
def hP2_eq : PLift (P2 = ps2.prod) := ⟨by decide +kernel⟩
def hP3_eq : PLift (P3 = ps3.prod) := ⟨by decide +kernel⟩

def hps1_le : PLift (ps1.all (fun q => decide (0 < q ∧ q ≤ 499)) = true) := ⟨by decide +kernel⟩
def hps2_le : PLift (ps2.all (fun q => decide (0 < q ∧ q ≤ 743)) = true) := ⟨by decide +kernel⟩
def hps3_le : PLift (ps3.all (fun q => decide (0 < q ∧ q ≤ 971)) = true) := ⟨by decide +kernel⟩

def hP1_dvd_chk : PLift ((List.range' 31 469).all (fun p => !isPMin p || (P1 % p == 0)) = true) := ⟨by decide +kernel⟩
def hP2_dvd_chk : PLift ((List.range' 31 713).all (fun p => !isPMin p || (P2 % p == 0)) = true) := ⟨by decide +kernel⟩
def hP3_dvd_chk : PLift ((List.range' 31 941).all (fun p => !isPMin p || (P3 % p == 0)) = true) := ⟨by decide +kernel⟩

lemma dvd_of_range_chk {P B len : ℕ} (hlen : 31 + len = B + 1)
    (hchk : (List.range' 31 len).all (fun p => !isPMin p || (P % p == 0)) = true) :
    ∀ p : ℕ, 31 ≤ p → p ≤ B → p.Prime → P % p = 0 := by
  intro p hp1 hp2 hpr
  have hmem : p ∈ List.range' 31 len := List.mem_range'.mpr ⟨p - 31, by omega, by omega⟩
  have h := List.all_eq_true.mp hchk p hmem
  have hisp : isPMin p = true := (isPMin_iff p).mpr hpr
  simp [hisp] at h
  exact h

def seg0 : List (ℕ × ℕ) := [(3840,532), (4050,558), (4140,570), (4260,584), (4380,597), (4410,600), (4530,615), (4620,623), (4650,628), (4800,646), (4920,657), (4980,666), (5070,677), (5190,691), (5220,693), (5250,697), (5370,708), (5490,725), (5520,729), (5550,732), (5670,747), (5700,750), (5820,763), (5850,768), (5880,774), (6000,783), (6030,786), (6150,801), (6180,804), (6210,807), (6240,811), (6330,824), (6360,828), (6510,842), (6540,844), (6570,849), (6600,853), (6720,867), (6870,884), (6900,887), (6930,890), (6960,893), (7110,911), (7290,929), (7350,936), (7380,938), (7530,954), (7560,959), (7710,978), (7740,981), (7770,985), (7800,987), (7830,990), (7980,1006), (8010,1008), (8190,1027), (8220,1030), (8250,1035), (8280,1038), (8310,1042), (8430,1054), (8460,1057), (8670,1079), (8700,1084), (8730,1087), (8760,1092), (8790,1095), (8940,1111), (8970,1115), (9180,1137), (9210,1142), (9240,1145), (9270,1147), (9450,1170), (9480,1175), (9720,1198), (9750,1203), (9780,1205), (9810,1209), (9840,1214), (9990,1229), (10050,1233), (10290,1262), (10320,1265), (10350,1270), (10410,1274), (10560,1289), (10620,1295), (10680,1302), (10890,1324), (10920,1327), (10950,1330), (11010,1336), (11160,1351), (11250,1359), (11340,1370), (11550,1391), (11580,1393), (11640,1399), (11820,1416), (11910,1427), (12030,1440), (12240,1462), (12270,1467), (12300,1470), (12330,1473), (12480,1489), (12510,1493), (12660,1513), (12750,1521), (12960,1543), (12990,1547), (13020,1551), (13050,1555), (13080,1556), (13170,1566), (13260,1576), (13440,1592), (13530,1602), (13710,1621), (13740,1625), (13770,1629), (13800,1632), (13830,1634), (13890,1641), (13920,1645), (13980,1650), (14070,1658), (14250,1674), (14340,1681), (14550,1704), (14580,1708), (14610,1710), (14670,1718), (14730,1723), (14760,1729), (14910,1746), (15090,1762), (15210,1775), (15420,1801), (15450,1804), (15540,1812), (15570,1816), (15630,1822), (15750,1837), (16020,1864), (16140,1878), (16350,1896), (16380,1899), (16410,1900), (16470,1908), (16500,1912), (16530,1914), (16590,1919), (16680,1929), (16980,1957), (17160,1976), (17340,1993), (17370,1996), (17400,2001), (17460,2007), (17490,2012), (17520,2016), (17580,2021), (17640,2027), (18000,2064), (18210,2085), (18360,2103), (18420,2109), (18450,2113), (18540,2123), (18570,2125), (18600,2128), (18660,2130), (18720,2137), (19110,2169), (19380,2193), (19440,2203), (19530,2214), (19560,2219), (19680,2226), (19740,2234), (19770,2238), (19860,2246), (20310,2293), (20580,2321), (20640,2326), (20730,2333), (20760,2339), (20850,2345), (21000,2360), (21090,2371), (21570,2421), (21810,2446), (21840,2449), (21870,2453), (21960,2460), (21990,2462), (22020,2466), (22050,2470), (22080,2475), (22290,2497), (22320,2500), (22380,2504), (22920,2557), (23160,2584), (23190,2587), (23310,2598), (23340,2603), (23670,2633), (23700,2637), (23730,2638), (24330,2702), (24570,2724), (24600,2726), (24630,2728), (24720,2736), (24750,2738), (24780,2740), (24810,2744), (25110,2770), (25140,2774), (25170,2778), (25200,2781), (25830,2842), (26040,2864), (26070,2866), (26190,2879), (26220,2881), (26250,2884), (26340,2894), (26370,2896), (26670,2923), (26700,2928), (26730,2934), (27420,2996), (27540,3008), (27570,3010), (27660,3017), (27810,3037), (27840,3040), (27870,3042), (27900,3044), (27990,3054), (28020,3057), (28290,3081), (28350,3086), (28380,3087), (28410,3091), (29130,3165), (29160,3169), (29190,3172), (29340,3188), (29520,3204), (29610,3213), (29640,3216), (29730,3223), (30030,3248), (30150,3261), (30180,3263), (30870,3329), (30900,3332), (30960,3337), (31080,3348)]
def seg1 : List (ℕ × ℕ) := [(31290,3373), (31320,3375), (31500,3389), (31560,3396), (31590,3399), (31890,3425), (32010,3434), (32100,3445), (32730,3511), (32790,3516), (32940,3530), (32970,3533), (33090,3547), (33210,3559), (33420,3579), (33450,3580), (33480,3584), (33510,3587), (33870,3627), (34020,3639), (34110,3644), (34140,3647), (34740,3710), (34950,3729), (34980,3731), (35040,3734), (35220,3752), (35490,3777), (35520,3780), (35580,3788), (35610,3792), (36000,3824), (36210,3843), (36270,3849), (36300,3852), (36780,3899), (36870,3908), (36900,3912), (37170,3937), (37260,3946), (37320,3951), (37680,3990), (37710,3993), (37830,4000), (38250,4037), (38520,4059), (38550,4060), (38580,4064), (38910,4098), (39090,4114), (39120,4119), (39510,4157), (39600,4164), (40020,4205), (40050,4208), (40230,4224), (40260,4228), (40620,4257), (40950,4288), (40980,4290), (41010,4291), (41190,4311), (41340,4325), (41490,4338), (42000,4392), (42030,4396), (42090,4402), (42540,4449), (42570,4451), (42780,4473), (42810,4476), (42840,4479), (43080,4502), (43530,4535), (43620,4545), (43680,4551), (43770,4557), (44010,4579), (44580,4634), (44640,4639), (44730,4649), (45270,4696), (45510,4718), (45600,4727), (45750,4738), (46260,4783), (46320,4790), (46350,4793), (46440,4798), (46650,4821), (47340,4881), (47430,4890), (47610,4908), (48150,4957), (48390,4977), (48540,4994), (48660,5004), (49170,5053), (49200,5057), (49410,5076), (49440,5080), (49470,5083), (49980,5130), (50250,5157), (50400,5172), (50670,5194), (51180,5236), (51210,5240), (51420,5259), (51600,5281), (51750,5295), (52110,5328), (52170,5333), (52320,5348), (52500,5359), (52560,5366), (52590,5371), (52740,5384), (53370,5442), (53520,5454), (53940,5496), (54420,5537), (54450,5541), (54660,5562), (54690,5565), (54900,5581), (55050,5594), (55140,5603), (55320,5617), (55680,5650), (55710,5653), (55770,5658), (55920,5675), (56730,5751), (56850,5764), (57390,5820), (57840,5860), (57870,5863), (58140,5886), (58170,5890), (58350,5906), (58410,5913), (58530,5923), (58680,5936), (59040,5968), (59250,5992), (59310,5995), (59490,6015), (60300,6085), (60360,6090), (61020,6147), (61500,6186)]
def seg2 : List (ℕ × ℕ) := [(61770,6214), (61920,6223), (61950,6226), (62190,6250), (62220,6255), (62550,6280), (63000,6320), (63090,6326), (63300,6341), (64050,6418), (64200,6430), (64920,6487), (65430,6535), (65490,6539), (65880,6580), (65910,6582), (65970,6588), (66120,6602), (66150,6603), (66240,6610), (66870,6663), (67080,6684), (67380,6710), (67410,6713), (68100,6781), (68250,6793), (69060,6859), (69480,6897), (69660,6907), (69690,6909), (69840,6923), (70020,6939), (70110,6945), (70140,6950), (70290,6966), (70530,6988), (71010,7033), (71370,7068), (71760,7102), (71790,7105), (72240,7150), (72450,7166), (72570,7177), (73530,7260), (73770,7283), (73800,7285), (74130,7311), (74160,7315), (74370,7336), (74550,7352), (74580,7356), (74790,7375), (75360,7425), (75960,7478), (76410,7517), (76440,7519), (77070,7574), (77130,7577), (78120,7670), (78270,7685), (78300,7687), (78870,7735), (78900,7739), (79020,7746), (79320,7773), (79620,7799), (80040,7839), (80880,7915), (81930,8010), (81990,8017), (82650,8079), (83010,8108), (83340,8135), (83400,8140), (83880,8181), (84000,8190), (84390,8224), (84420,8227), (84750,8258), (85110,8289), (85410,8312), (86100,8369), (87120,8460), (87240,8470), (87480,8490), (88020,8547), (89220,8641), (89250,8644), (89850,8700), (89880,8701), (90150,8730), (90540,8766), (90930,8796), (91710,8862)]
def seg3 : List (ℕ × ℕ) := [(92580,8941), (92640,8946), (92880,8974), (93300,9012), (93900,9058), (94740,9134), (94950,9153), (94980,9155), (95670,9221), (95700,9221), (95880,9240), (96300,9277), (98340,9443), (98430,9452), (98850,9487), (98940,9499), (100500,9632), (101100,9680), (101910,9757), (101940,9761), (102000,9766), (102390,9804), (104160,9948), (104340,9964), (104370,9966), (104700,9994), (105030,10026), (105150,10033), (106770,10177), (107640,10242), (107670,10244), (108540,10323), (108870,10348), (110250,10468), (111120,10545), (111480,10572), (111570,10580), (111840,10606), (113490,10749), (114630,10839), (114660,10843), (115560,10917), (115680,10929), (116640,11013), (117390,11079), (117420,11080), (118530,11175), (118620,11182), (118980,11214), (120750,11364), (123000,11563)]
def seg4 : List (ℕ × ℕ) := [(123030,11566), (123480,11603), (125010,11735), (126030,11823), (126240,11842), (126600,11870), (128430,12023), (130860,12237), (130950,12239), (131040,12247), (133800,12480), (134190,12511), (134220,12515), (134790,12560), (136560,12722), (138960,12924), (139320,12949), (142080,13192), (142800,13249), (142860,13252), (143520,13304), (145200,13437), (147540,13636), (148260,13695), (150780,13913), (151950,14021), (152850,14097), (154260,14211)]
def seg5 : List (ℕ × ℕ) := [(156480,14391), (156540,14397), (157740,14500), (160140,14696), (161790,14835), (164010,15016), (165960,15171), (167760,15320), (170250,15520), (172260,15689), (174480,15874), (176040,15994), (178470,16198), (181110,16422), (183450,16617), (185790,16815)]
def seg6 : List (ℕ × ℕ) := [(186600,16884), (187860,16988), (189900,17159), (192630,17383), (197730,17798), (197880,17808), (200010,17986), (202200,18163), (204810,18368), (210000,18807), (210360,18842), (215280,19231), (217770,19428)]
def seg7 : List (ℕ × ℕ) := [(223110,19868), (223680,19915), (229290,20374), (231420,20552), (234810,20816), (237060,20986), (237960,21050), (246030,21715), (249000,21964)]
def seg8 : List (ℕ × ℕ) := [(252000,22203), (253230,22293), (261750,22971), (267570,23445), (269610,23615), (278670,24332), (284130,24764)]
def seg9 : List (ℕ × ℕ) := [(287070,24995), (296580,25736), (301500,26123), (305760,26472), (313110,27041), (315540,27237)]
def seg10 : List (ℕ × ℕ) := [(320250,27632), (333360,28668), (335550,28840), (340470,29220), (356970,30519)]
def seg11 : List (ℕ × ℕ) := [(362160,30917), (379830,32284), (385200,32700), (404430,34188)]
def seg12 : List (ℕ × ℕ) := [(409590,34578), (430620,36202), (435510,36605)]
def seg13 : List (ℕ × ℕ) := [(458640,38360), (462780,38664), (469650,39196)]
def seg14 : List (ℕ × ℕ) := [(492000,40920), (500010,41539)]
def seg15 : List (ℕ × ℕ) := [(523440,43321), (552000,45476)]
def seg16 : List (ℕ × ℕ) := [(557280,45870), (593100,48577)]
def seg17 : List (ℕ × ℕ) := [(631050,51411)]
def seg18 : List (ℕ × ℕ) := [(671040,54388)]
def seg19 : List (ℕ × ℕ) := [(713880,57596)]
def seg20 : List (ℕ × ℕ) := [(759600,60947)]
def seg21 : List (ℕ × ℕ) := [(808800,64595)]
def seg22 : List (ℕ × ℕ) := [(861210,68438)]
def seg23 : List (ℕ × ℕ) := [(917250,72532)]
def seg24 : List (ℕ × ℕ) := [(939240,74135)]
def segOk0 : PLift (checkSegs30 P1 499 1020 171 seg0 = true) := ⟨by decide +kernel⟩
def segOk1 : PLift (checkSegs30 P1 499 31080 3348 seg1 = true) := ⟨by decide +kernel⟩
def segOk2 : PLift (checkSegs30 P1 499 61500 6186 seg2 = true) := ⟨by decide +kernel⟩
def segOk3 : PLift (checkSegs30 P1 499 91710 8862 seg3 = true) := ⟨by decide +kernel⟩
def segOk4 : PLift (checkSegs30 P1 499 123000 11563 seg4 = true) := ⟨by decide +kernel⟩
def segOk5 : PLift (checkSegs30 P1 499 154260 14211 seg5 = true) := ⟨by decide +kernel⟩
def segOk6 : PLift (checkSegs30 P1 499 185790 16815 seg6 = true) := ⟨by decide +kernel⟩
def segOk7 : PLift (checkSegs30 P1 499 217770 19428 seg7 = true) := ⟨by decide +kernel⟩
def segOk8 : PLift (checkSegs30 P2 743 249000 21964 seg8 = true) := ⟨by decide +kernel⟩
def segOk9 : PLift (checkSegs30 P2 743 284130 24764 seg9 = true) := ⟨by decide +kernel⟩
def segOk10 : PLift (checkSegs30 P2 743 315540 27237 seg10 = true) := ⟨by decide +kernel⟩
def segOk11 : PLift (checkSegs30 P2 743 356970 30519 seg11 = true) := ⟨by decide +kernel⟩
def segOk12 : PLift (checkSegs30 P2 743 404430 34188 seg12 = true) := ⟨by decide +kernel⟩
def segOk13 : PLift (checkSegs30 P2 743 435510 36605 seg13 = true) := ⟨by decide +kernel⟩
def segOk14 : PLift (checkSegs30 P2 743 469650 39196 seg14 = true) := ⟨by decide +kernel⟩
def segOk15 : PLift (checkSegs30 P2 743 500010 41539 seg15 = true) := ⟨by decide +kernel⟩
def segOk16 : PLift (checkSegs30 P3 971 552000 45476 seg16 = true) := ⟨by decide +kernel⟩
def segOk17 : PLift (checkSegs30 P3 971 593100 48577 seg17 = true) := ⟨by decide +kernel⟩
def segOk18 : PLift (checkSegs30 P3 971 631050 51411 seg18 = true) := ⟨by decide +kernel⟩
def segOk19 : PLift (checkSegs30 P3 971 671040 54388 seg19 = true) := ⟨by decide +kernel⟩
def segOk20 : PLift (checkSegs30 P3 971 713880 57596 seg20 = true) := ⟨by decide +kernel⟩
def segOk21 : PLift (checkSegs30 P3 971 759600 60947 seg21 = true) := ⟨by decide +kernel⟩
def segOk22 : PLift (checkSegs30 P3 971 808800 64595 seg22 = true) := ⟨by decide +kernel⟩
def segOk23 : PLift (checkSegs30 P3 971 861210 68438 seg23 = true) := ⟨by decide +kernel⟩
def segOk24 : PLift (checkSegs30 P3 971 917250 72532 seg24 = true) := ⟨by decide +kernel⟩

def segList : List (List (ℕ × ℕ)) := [seg0, seg1, seg2, seg3, seg4, seg5, seg6, seg7, seg8, seg9, seg10, seg11, seg12, seg13, seg14, seg15, seg16, seg17, seg18, seg19, seg20, seg21, seg22, seg23, seg24]
def allSegs : List (ℕ × ℕ) := segList.flatten

def piTree : PiTree := (.node 42810 4476 (.node 18360 2103 (.node 10320 1265 (.node 6960 893 (.node 5670 747 (.node 4920 657 (.node 4410 600 (.node 4140 570 (.node 4050 558 (.node 3840 532 .leaf .leaf) .leaf) (.node 4380 597 (.node 4260 584 .leaf .leaf) .leaf)) (.node 4650 628 (.node 4620 623 (.node 4530 615 .leaf .leaf) .leaf) (.node 4800 646 .leaf .leaf))) (.node 5250 697 (.node 5190 691 (.node 5070 677 (.node 4980 666 .leaf .leaf) .leaf) (.node 5220 693 .leaf .leaf)) (.node 5520 729 (.node 5490 725 (.node 5370 708 .leaf .leaf) .leaf) (.node 5550 732 .leaf .leaf)))) (.node 6330 824 (.node 6030 786 (.node 5850 768 (.node 5820 763 (.node 5700 750 .leaf .leaf) .leaf) (.node 6000 783 (.node 5880 774 .leaf .leaf) .leaf)) (.node 6210 807 (.node 6180 804 (.node 6150 801 .leaf .leaf) .leaf) (.node 6240 811 .leaf .leaf))) (.node 6600 853 (.node 6540 844 (.node 6510 842 (.node 6360 828 .leaf .leaf) .leaf) (.node 6570 849 .leaf .leaf)) (.node 6900 887 (.node 6870 884 (.node 6720 867 .leaf .leaf) .leaf) (.node 6930 890 .leaf .leaf))))) (.node 8670 1079 (.node 7830 990 (.node 7560 959 (.node 7350 936 (.node 7290 929 (.node 7110 911 .leaf .leaf) .leaf) (.node 7530 954 (.node 7380 938 .leaf .leaf) .leaf)) (.node 7770 985 (.node 7740 981 (.node 7710 978 .leaf .leaf) .leaf) (.node 7800 987 .leaf .leaf))) (.node 8250 1035 (.node 8190 1027 (.node 8010 1008 (.node 7980 1006 .leaf .leaf) .leaf) (.node 8220 1030 .leaf .leaf)) (.node 8430 1054 (.node 8310 1042 (.node 8280 1038 .leaf .leaf) .leaf) (.node 8460 1057 .leaf .leaf)))) (.node 9450 1170 (.node 8970 1115 (.node 8760 1092 (.node 8730 1087 (.node 8700 1084 .leaf .leaf) .leaf) (.node 8940 1111 (.node 8790 1095 .leaf .leaf) .leaf)) (.node 9240 1145 (.node 9210 1142 (.node 9180 1137 .leaf .leaf) .leaf) (.node 9270 1147 .leaf .leaf))) (.node 9810 1209 (.node 9750 1203 (.node 9720 1198 (.node 9480 1175 .leaf .leaf) .leaf) (.node 9780 1205 .leaf .leaf)) (.node 10050 1233 (.node 9990 1229 (.node 9840 1214 .leaf .leaf) .leaf) (.node 10290 1262 .leaf .leaf)))))) (.node 13920 1645 (.node 12300 1470 (.node 11250 1359 (.node 10890 1324 (.node 10560 1289 (.node 10410 1274 (.node 10350 1270 .leaf .leaf) .leaf) (.node 10680 1302 (.node 10620 1295 .leaf .leaf) .leaf)) (.node 11010 1336 (.node 10950 1330 (.node 10920 1327 .leaf .leaf) .leaf) (.node 11160 1351 .leaf .leaf))) (.node 11820 1416 (.node 11580 1393 (.node 11550 1391 (.node 11340 1370 .leaf .leaf) .leaf) (.node 11640 1399 .leaf .leaf)) (.node 12240 1462 (.node 12030 1440 (.node 11910 1427 .leaf .leaf) .leaf) (.node 12270 1467 .leaf .leaf)))) (.node 13170 1566 (.node 12960 1543 (.node 12510 1493 (.node 12480 1489 (.node 12330 1473 .leaf .leaf) .leaf) (.node 12750 1521 (.node 12660 1513 .leaf .leaf) .leaf)) (.node 13050 1555 (.node 13020 1551 (.node 12990 1547 .leaf .leaf) .leaf) (.node 13080 1556 .leaf .leaf))) (.node 13740 1625 (.node 13530 1602 (.node 13440 1592 (.node 13260 1576 .leaf .leaf) .leaf) (.node 13710 1621 .leaf .leaf)) (.node 13830 1634 (.node 13800 1632 (.node 13770 1629 .leaf .leaf) .leaf) (.node 13890 1641 .leaf .leaf))))) (.node 16140 1878 (.node 14910 1746 (.node 14580 1708 (.node 14250 1674 (.node 14070 1658 (.node 13980 1650 .leaf .leaf) .leaf) (.node 14550 1704 (.node 14340 1681 .leaf .leaf) .leaf)) (.node 14730 1723 (.node 14670 1718 (.node 14610 1710 .leaf .leaf) .leaf) (.node 14760 1729 .leaf .leaf))) (.node 15540 1812 (.node 15420 1801 (.node 15210 1775 (.node 15090 1762 .leaf .leaf) .leaf) (.node 15450 1804 .leaf .leaf)) (.node 15750 1837 (.node 15630 1822 (.node 15570 1816 .leaf .leaf) .leaf) (.node 16020 1864 .leaf .leaf)))) (.node 17340 1993 (.node 16530 1914 (.node 16410 1900 (.node 16380 1899 (.node 16350 1896 .leaf .leaf) .leaf) (.node 16500 1912 (.node 16470 1908 .leaf .leaf) .leaf)) (.node 16980 1957 (.node 16680 1929 (.node 16590 1919 .leaf .leaf) .leaf) (.node 17160 1976 .leaf .leaf))) (.node 17520 2016 (.node 17460 2007 (.node 17400 2001 (.node 17370 1996 .leaf .leaf) .leaf) (.node 17490 2012 .leaf .leaf)) (.node 18000 2064 (.node 17640 2027 (.node 17580 2021 .leaf .leaf) .leaf) (.node 18210 2085 .leaf .leaf))))))) (.node 29190 3172 (.node 23670 2633 (.node 20760 2339 (.node 19530 2214 (.node 18660 2130 (.node 18540 2123 (.node 18450 2113 (.node 18420 2109 .leaf .leaf) .leaf) (.node 18600 2128 (.node 18570 2125 .leaf .leaf) .leaf)) (.node 19380 2193 (.node 19110 2169 (.node 18720 2137 .leaf .leaf) .leaf) (.node 19440 2203 .leaf .leaf))) (.node 19860 2246 (.node 19740 2234 (.node 19680 2226 (.node 19560 2219 .leaf .leaf) .leaf) (.node 19770 2238 .leaf .leaf)) (.node 20640 2326 (.node 20580 2321 (.node 20310 2293 .leaf .leaf) .leaf) (.node 20730 2333 .leaf .leaf)))) (.node 22050 2470 (.node 21840 2449 (.node 21090 2371 (.node 21000 2360 (.node 20850 2345 .leaf .leaf) .leaf) (.node 21810 2446 (.node 21570 2421 .leaf .leaf) .leaf)) (.node 21990 2462 (.node 21960 2460 (.node 21870 2453 .leaf .leaf) .leaf) (.node 22020 2466 .leaf .leaf))) (.node 22920 2557 (.node 22320 2500 (.node 22290 2497 (.node 22080 2475 .leaf .leaf) .leaf) (.node 22380 2504 .leaf .leaf)) (.node 23310 2598 (.node 23190 2587 (.node 23160 2584 .leaf .leaf) .leaf) (.node 23340 2603 .leaf .leaf))))) (.node 26340 2894 (.node 25110 2770 (.node 24630 2728 (.node 24330 2702 (.node 23730 2638 (.node 23700 2637 .leaf .leaf) .leaf) (.node 24600 2726 (.node 24570 2724 .leaf .leaf) .leaf)) (.node 24780 2740 (.node 24750 2738 (.node 24720 2736 .leaf .leaf) .leaf) (.node 24810 2744 .leaf .leaf))) (.node 26040 2864 (.node 25200 2781 (.node 25170 2778 (.node 25140 2774 .leaf .leaf) .leaf) (.node 25830 2842 .leaf .leaf)) (.node 26220 2881 (.node 26190 2879 (.node 26070 2866 .leaf .leaf) .leaf) (.node 26250 2884 .leaf .leaf)))) (.node 27870 3042 (.node 27540 3008 (.node 26700 2928 (.node 26670 2923 (.node 26370 2896 .leaf .leaf) .leaf) (.node 27420 2996 (.node 26730 2934 .leaf .leaf) .leaf)) (.node 27810 3037 (.node 27660 3017 (.node 27570 3010 .leaf .leaf) .leaf) (.node 27840 3040 .leaf .leaf))) (.node 28350 3086 (.node 28020 3057 (.node 27990 3054 (.node 27900 3044 .leaf .leaf) .leaf) (.node 28290 3081 .leaf .leaf)) (.node 29130 3165 (.node 28410 3091 (.node 28380 3087 .leaf .leaf) .leaf) (.node 29160 3169 .leaf .leaf)))))) (.node 35580 3788 (.node 32730 3511 (.node 30960 3337 (.node 30030 3248 (.node 29610 3213 (.node 29520 3204 (.node 29340 3188 .leaf .leaf) .leaf) (.node 29730 3223 (.node 29640 3216 .leaf .leaf) .leaf)) (.node 30870 3329 (.node 30180 3263 (.node 30150 3261 .leaf .leaf) .leaf) (.node 30900 3332 .leaf .leaf))) (.node 31560 3396 (.node 31320 3375 (.node 31290 3373 (.node 31080 3348 .leaf .leaf) .leaf) (.node 31500 3389 .leaf .leaf)) (.node 32010 3434 (.node 31890 3425 (.node 31590 3399 .leaf .leaf) .leaf) (.node 32100 3445 .leaf .leaf)))) (.node 34020 3639 (.node 33420 3579 (.node 32970 3533 (.node 32940 3530 (.node 32790 3516 .leaf .leaf) .leaf) (.node 33210 3559 (.node 33090 3547 .leaf .leaf) .leaf)) (.node 33510 3587 (.node 33480 3584 (.node 33450 3580 .leaf .leaf) .leaf) (.node 33870 3627 .leaf .leaf))) (.node 34980 3731 (.node 34740 3710 (.node 34140 3647 (.node 34110 3644 .leaf .leaf) .leaf) (.node 34950 3729 .leaf .leaf)) (.node 35490 3777 (.node 35220 3752 (.node 35040 3734 .leaf .leaf) .leaf) (.node 35520 3780 .leaf .leaf))))) (.node 39120 4119 (.node 37320 3951 (.node 36780 3899 (.node 36210 3843 (.node 36000 3824 (.node 35610 3792 .leaf .leaf) .leaf) (.node 36300 3852 (.node 36270 3849 .leaf .leaf) .leaf)) (.node 37170 3937 (.node 36900 3912 (.node 36870 3908 .leaf .leaf) .leaf) (.node 37260 3946 .leaf .leaf))) (.node 38520 4059 (.node 37830 4000 (.node 37710 3993 (.node 37680 3990 .leaf .leaf) .leaf) (.node 38250 4037 .leaf .leaf)) (.node 38910 4098 (.node 38580 4064 (.node 38550 4060 .leaf .leaf) .leaf) (.node 39090 4114 .leaf .leaf)))) (.node 41010 4291 (.node 40230 4224 (.node 40020 4205 (.node 39600 4164 (.node 39510 4157 .leaf .leaf) .leaf) (.node 40050 4208 .leaf .leaf)) (.node 40950 4288 (.node 40620 4257 (.node 40260 4228 .leaf .leaf) .leaf) (.node 40980 4290 .leaf .leaf))) (.node 42030 4396 (.node 41490 4338 (.node 41340 4325 (.node 41190 4311 .leaf .leaf) .leaf) (.node 42000 4392 .leaf .leaf)) (.node 42570 4451 (.node 42540 4449 (.node 42090 4402 .leaf .leaf) .leaf) (.node 42780 4473 .leaf .leaf)))))))) (.node 89220 8641 (.node 61950 6226 (.node 52170 5333 (.node 47430 4890 (.node 45270 4696 (.node 43770 4557 (.node 43530 4535 (.node 43080 4502 (.node 42840 4479 .leaf .leaf) .leaf) (.node 43680 4551 (.node 43620 4545 .leaf .leaf) .leaf)) (.node 44640 4639 (.node 44580 4634 (.node 44010 4579 .leaf .leaf) .leaf) (.node 44730 4649 .leaf .leaf))) (.node 46320 4790 (.node 45750 4738 (.node 45600 4727 (.node 45510 4718 .leaf .leaf) .leaf) (.node 46260 4783 .leaf .leaf)) (.node 46650 4821 (.node 46440 4798 (.node 46350 4793 .leaf .leaf) .leaf) (.node 47340 4881 .leaf .leaf)))) (.node 49980 5130 (.node 49170 5053 (.node 48390 4977 (.node 48150 4957 (.node 47610 4908 .leaf .leaf) .leaf) (.node 48660 5004 (.node 48540 4994 .leaf .leaf) .leaf)) (.node 49440 5080 (.node 49410 5076 (.node 49200 5057 .leaf .leaf) .leaf) (.node 49470 5083 .leaf .leaf))) (.node 51210 5240 (.node 50670 5194 (.node 50400 5172 (.node 50250 5157 .leaf .leaf) .leaf) (.node 51180 5236 .leaf .leaf)) (.node 51750 5295 (.node 51600 5281 (.node 51420 5259 .leaf .leaf) .leaf) (.node 52110 5328 .leaf .leaf))))) (.node 56730 5751 (.node 54660 5562 (.node 53370 5442 (.node 52560 5366 (.node 52500 5359 (.node 52320 5348 .leaf .leaf) .leaf) (.node 52740 5384 (.node 52590 5371 .leaf .leaf) .leaf)) (.node 54420 5537 (.node 53940 5496 (.node 53520 5454 .leaf .leaf) .leaf) (.node 54450 5541 .leaf .leaf))) (.node 55320 5617 (.node 55050 5594 (.node 54900 5581 (.node 54690 5565 .leaf .leaf) .leaf) (.node 55140 5603 .leaf .leaf)) (.node 55770 5658 (.node 55710 5653 (.node 55680 5650 .leaf .leaf) .leaf) (.node 55920 5675 .leaf .leaf)))) (.node 59040 5968 (.node 58170 5890 (.node 57840 5860 (.node 57390 5820 (.node 56850 5764 .leaf .leaf) .leaf) (.node 58140 5886 (.node 57870 5863 .leaf .leaf) .leaf)) (.node 58530 5923 (.node 58410 5913 (.node 58350 5906 .leaf .leaf) .leaf) (.node 58680 5936 .leaf .leaf))) (.node 60360 6090 (.node 59490 6015 (.node 59310 5995 (.node 59250 5992 .leaf .leaf) .leaf) (.node 60300 6085 .leaf .leaf)) (.node 61770 6214 (.node 61500 6186 (.node 61020 6147 .leaf .leaf) .leaf) (.node 61920 6223 .leaf .leaf)))))) (.node 73770 7283 (.node 67410 6713 (.node 65490 6539 (.node 63300 6341 (.node 62550 6280 (.node 62220 6255 (.node 62190 6250 .leaf .leaf) .leaf) (.node 63090 6326 (.node 63000 6320 .leaf .leaf) .leaf)) (.node 64920 6487 (.node 64200 6430 (.node 64050 6418 .leaf .leaf) .leaf) (.node 65430 6535 .leaf .leaf))) (.node 66150 6603 (.node 65970 6588 (.node 65910 6582 (.node 65880 6580 .leaf .leaf) .leaf) (.node 66120 6602 .leaf .leaf)) (.node 67080 6684 (.node 66870 6663 (.node 66240 6610 .leaf .leaf) .leaf) (.node 67380 6710 .leaf .leaf)))) (.node 70290 6966 (.node 69690 6909 (.node 69060 6859 (.node 68250 6793 (.node 68100 6781 .leaf .leaf) .leaf) (.node 69660 6907 (.node 69480 6897 .leaf .leaf) .leaf)) (.node 70110 6945 (.node 70020 6939 (.node 69840 6923 .leaf .leaf) .leaf) (.node 70140 6950 .leaf .leaf))) (.node 71790 7105 (.node 71370 7068 (.node 71010 7033 (.node 70530 6988 .leaf .leaf) .leaf) (.node 71760 7102 .leaf .leaf)) (.node 72570 7177 (.node 72450 7166 (.node 72240 7150 .leaf .leaf) .leaf) (.node 73530 7260 .leaf .leaf))))) (.node 79620 7799 (.node 76440 7519 (.node 74580 7356 (.node 74160 7315 (.node 74130 7311 (.node 73800 7285 .leaf .leaf) .leaf) (.node 74550 7352 (.node 74370 7336 .leaf .leaf) .leaf)) (.node 75960 7478 (.node 75360 7425 (.node 74790 7375 .leaf .leaf) .leaf) (.node 76410 7517 .leaf .leaf))) (.node 78300 7687 (.node 78120 7670 (.node 77130 7577 (.node 77070 7574 .leaf .leaf) .leaf) (.node 78270 7685 .leaf .leaf)) (.node 79020 7746 (.node 78900 7739 (.node 78870 7735 .leaf .leaf) .leaf) (.node 79320 7773 .leaf .leaf)))) (.node 84390 8224 (.node 83010 8108 (.node 81930 8010 (.node 80880 7915 (.node 80040 7839 .leaf .leaf) .leaf) (.node 82650 8079 (.node 81990 8017 .leaf .leaf) .leaf)) (.node 83880 8181 (.node 83400 8140 (.node 83340 8135 .leaf .leaf) .leaf) (.node 84000 8190 .leaf .leaf))) (.node 86100 8369 (.node 85110 8289 (.node 84750 8258 (.node 84420 8227 .leaf .leaf) .leaf) (.node 85410 8312 .leaf .leaf)) (.node 87480 8490 (.node 87240 8470 (.node 87120 8460 .leaf .leaf) .leaf) (.node 88020 8547 .leaf .leaf))))))) (.node 151950 14021 (.node 111120 10545 (.node 98430 9452 (.node 93300 9012 (.node 90930 8796 (.node 89880 8701 (.node 89850 8700 (.node 89250 8644 .leaf .leaf) .leaf) (.node 90540 8766 (.node 90150 8730 .leaf .leaf) .leaf)) (.node 92640 8946 (.node 92580 8941 (.node 91710 8862 .leaf .leaf) .leaf) (.node 92880 8974 .leaf .leaf))) (.node 95670 9221 (.node 94950 9153 (.node 94740 9134 (.node 93900 9058 .leaf .leaf) .leaf) (.node 94980 9155 .leaf .leaf)) (.node 96300 9277 (.node 95880 9240 (.node 95700 9221 .leaf .leaf) .leaf) (.node 98340 9443 .leaf .leaf)))) (.node 104370 9966 (.node 101940 9761 (.node 100500 9632 (.node 98940 9499 (.node 98850 9487 .leaf .leaf) .leaf) (.node 101910 9757 (.node 101100 9680 .leaf .leaf) .leaf)) (.node 104160 9948 (.node 102390 9804 (.node 102000 9766 .leaf .leaf) .leaf) (.node 104340 9964 .leaf .leaf))) (.node 107640 10242 (.node 105150 10033 (.node 105030 10026 (.node 104700 9994 .leaf .leaf) .leaf) (.node 106770 10177 .leaf .leaf)) (.node 108870 10348 (.node 108540 10323 (.node 107670 10244 .leaf .leaf) .leaf) (.node 110250 10468 .leaf .leaf))))) (.node 126240 11842 (.node 117420 11080 (.node 114660 10843 (.node 111840 10606 (.node 111570 10580 (.node 111480 10572 .leaf .leaf) .leaf) (.node 114630 10839 (.node 113490 10749 .leaf .leaf) .leaf)) (.node 116640 11013 (.node 115680 10929 (.node 115560 10917 .leaf .leaf) .leaf) (.node 117390 11079 .leaf .leaf))) (.node 123000 11563 (.node 118980 11214 (.node 118620 11182 (.node 118530 11175 .leaf .leaf) .leaf) (.node 120750 11364 .leaf .leaf)) (.node 125010 11735 (.node 123480 11603 (.node 123030 11566 .leaf .leaf) .leaf) (.node 126030 11823 .leaf .leaf)))) (.node 138960 12924 (.node 133800 12480 (.node 130860 12237 (.node 128430 12023 (.node 126600 11870 .leaf .leaf) .leaf) (.node 131040 12247 (.node 130950 12239 .leaf .leaf) .leaf)) (.node 134790 12560 (.node 134220 12515 (.node 134190 12511 .leaf .leaf) .leaf) (.node 136560 12722 .leaf .leaf))) (.node 143520 13304 (.node 142800 13249 (.node 142080 13192 (.node 139320 12949 .leaf .leaf) .leaf) (.node 142860 13252 .leaf .leaf)) (.node 148260 13695 (.node 147540 13636 (.node 145200 13437 .leaf .leaf) .leaf) (.node 150780 13913 .leaf .leaf)))))) (.node 253230 22293 (.node 189900 17159 (.node 170250 15520 (.node 160140 14696 (.node 156480 14391 (.node 154260 14211 (.node 152850 14097 .leaf .leaf) .leaf) (.node 157740 14500 (.node 156540 14397 .leaf .leaf) .leaf)) (.node 165960 15171 (.node 164010 15016 (.node 161790 14835 .leaf .leaf) .leaf) (.node 167760 15320 .leaf .leaf))) (.node 181110 16422 (.node 176040 15994 (.node 174480 15874 (.node 172260 15689 .leaf .leaf) .leaf) (.node 178470 16198 .leaf .leaf)) (.node 186600 16884 (.node 185790 16815 (.node 183450 16617 .leaf .leaf) .leaf) (.node 187860 16988 .leaf .leaf)))) (.node 223110 19868 (.node 204810 18368 (.node 197880 17808 (.node 197730 17798 (.node 192630 17383 .leaf .leaf) .leaf) (.node 202200 18163 (.node 200010 17986 .leaf .leaf) .leaf)) (.node 215280 19231 (.node 210360 18842 (.node 210000 18807 .leaf .leaf) .leaf) (.node 217770 19428 .leaf .leaf))) (.node 237060 20986 (.node 231420 20552 (.node 229290 20374 (.node 223680 19915 .leaf .leaf) .leaf) (.node 234810 20816 .leaf .leaf)) (.node 249000 21964 (.node 246030 21715 (.node 237960 21050 .leaf .leaf) .leaf) (.node 252000 22203 .leaf .leaf))))) (.node 409590 34578 (.node 315540 27237 (.node 287070 24995 (.node 269610 23615 (.node 267570 23445 (.node 261750 22971 .leaf .leaf) .leaf) (.node 284130 24764 (.node 278670 24332 .leaf .leaf) .leaf)) (.node 305760 26472 (.node 301500 26123 (.node 296580 25736 .leaf .leaf) .leaf) (.node 313110 27041 .leaf .leaf))) (.node 356970 30519 (.node 335550 28840 (.node 333360 28668 (.node 320250 27632 .leaf .leaf) .leaf) (.node 340470 29220 .leaf .leaf)) (.node 385200 32700 (.node 379830 32284 (.node 362160 30917 .leaf .leaf) .leaf) (.node 404430 34188 .leaf .leaf)))) (.node 557280 45870 (.node 469650 39196 (.node 458640 38360 (.node 435510 36605 (.node 430620 36202 .leaf .leaf) .leaf) (.node 462780 38664 .leaf .leaf)) (.node 523440 43321 (.node 500010 41539 (.node 492000 40920 .leaf .leaf) .leaf) (.node 552000 45476 .leaf .leaf))) (.node 759600 60947 (.node 671040 54388 (.node 631050 51411 (.node 593100 48577 .leaf .leaf) .leaf) (.node 713880 57596 .leaf .leaf)) (.node 917250 72532 (.node 861210 68438 (.node 808800 64595 .leaf .leaf) .leaf) (.node 939240 74135 .leaf .leaf)))))))))
set_option maxHeartbeats 4000000 in
def treeEqOk : PLift ((piTree.toList == allSegs) = true) := ⟨by decide +kernel⟩

def blocks : List (ℕ × ℕ) := [(50000,52741), (52742,55687), (55688,59041), (59042,62552), (62553,66156), (66157,69851), (69852,73801), (73802,78122), (78123,82654), (82655,87491), (87492,92647), (92648,98341), (98342,104167), (104168,110254), (110255,116651), (116652,123486), (123487,130958), (130959,138961), (138962,147541), (147542,156487), (156488,165962), (165963,176041), (176042,186601), (186602,197881), (197882,210007), (210008,223112), (223113,237061), (237062,252002), (252003,267578), (267579,284140), (284141,301502), (301503,320254), (320255,340472), (340473,362167), (362168,385207), (385208,409598), (409599,435518), (435519,462782), (462783,492007), (492008,523442), (523443,557291), (557292,593104), (593105,631056), (631057,671042), (671043,713882), (713883,759611), (759612,808807), (808808,861212), (861213,917254), (917255,939248), (939249,999999)]
set_option maxHeartbeats 4000000 in
def coverOk : PLift (checkCover piTree 50000 blocks = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma allSegs_sound : ∀ p ∈ allSegs, pi p.1 = p.2 := by
  have hdvd1 := dvd_of_range_chk (B := 499) (len := 469) (by omega) hP1_dvd_chk.down
  have hle1 : ∀ q ∈ ps1, 0 < q ∧ q ≤ 499 := fun q hq => of_decide_eq_true (List.all_eq_true.mp hps1_le.down q hq)
  have hdvd2 := dvd_of_range_chk (B := 743) (len := 713) (by omega) hP2_dvd_chk.down
  have hle2 : ∀ q ∈ ps2, 0 < q ∧ q ≤ 743 := fun q hq => of_decide_eq_true (List.all_eq_true.mp hps2_le.down q hq)
  have hdvd3 := dvd_of_range_chk (B := 971) (len := 941) (by omega) hP3_dvd_chk.down
  have hle3 : ∀ q ∈ ps3, 0 < q ∧ q ≤ 971 := fun q hq => of_decide_eq_true (List.all_eq_true.mp hps3_le.down q hq)
  have h0 : pi 1020 = 171 := pi_1020
  have hs0 : ∀ p ∈ seg0, pi p.1 = p.2 := checkSegs30_sound (by omega) hP1_eq.down hle1 hdvd1 seg0 1020 171 segOk0.down h0
  have h1 : pi 31080 = 3348 := hs0 (31080, 3348) (by decide +kernel)
  have hs1 : ∀ p ∈ seg1, pi p.1 = p.2 := checkSegs30_sound (by omega) hP1_eq.down hle1 hdvd1 seg1 31080 3348 segOk1.down h1
  have h2 : pi 61500 = 6186 := hs1 (61500, 6186) (by decide +kernel)
  have hs2 : ∀ p ∈ seg2, pi p.1 = p.2 := checkSegs30_sound (by omega) hP1_eq.down hle1 hdvd1 seg2 61500 6186 segOk2.down h2
  have h3 : pi 91710 = 8862 := hs2 (91710, 8862) (by decide +kernel)
  have hs3 : ∀ p ∈ seg3, pi p.1 = p.2 := checkSegs30_sound (by omega) hP1_eq.down hle1 hdvd1 seg3 91710 8862 segOk3.down h3
  have h4 : pi 123000 = 11563 := hs3 (123000, 11563) (by decide +kernel)
  have hs4 : ∀ p ∈ seg4, pi p.1 = p.2 := checkSegs30_sound (by omega) hP1_eq.down hle1 hdvd1 seg4 123000 11563 segOk4.down h4
  have h5 : pi 154260 = 14211 := hs4 (154260, 14211) (by decide +kernel)
  have hs5 : ∀ p ∈ seg5, pi p.1 = p.2 := checkSegs30_sound (by omega) hP1_eq.down hle1 hdvd1 seg5 154260 14211 segOk5.down h5
  have h6 : pi 185790 = 16815 := hs5 (185790, 16815) (by decide +kernel)
  have hs6 : ∀ p ∈ seg6, pi p.1 = p.2 := checkSegs30_sound (by omega) hP1_eq.down hle1 hdvd1 seg6 185790 16815 segOk6.down h6
  have h7 : pi 217770 = 19428 := hs6 (217770, 19428) (by decide +kernel)
  have hs7 : ∀ p ∈ seg7, pi p.1 = p.2 := checkSegs30_sound (by omega) hP1_eq.down hle1 hdvd1 seg7 217770 19428 segOk7.down h7
  have h8 : pi 249000 = 21964 := hs7 (249000, 21964) (by decide +kernel)
  have hs8 : ∀ p ∈ seg8, pi p.1 = p.2 := checkSegs30_sound (by omega) hP2_eq.down hle2 hdvd2 seg8 249000 21964 segOk8.down h8
  have h9 : pi 284130 = 24764 := hs8 (284130, 24764) (by decide +kernel)
  have hs9 : ∀ p ∈ seg9, pi p.1 = p.2 := checkSegs30_sound (by omega) hP2_eq.down hle2 hdvd2 seg9 284130 24764 segOk9.down h9
  have h10 : pi 315540 = 27237 := hs9 (315540, 27237) (by decide +kernel)
  have hs10 : ∀ p ∈ seg10, pi p.1 = p.2 := checkSegs30_sound (by omega) hP2_eq.down hle2 hdvd2 seg10 315540 27237 segOk10.down h10
  have h11 : pi 356970 = 30519 := hs10 (356970, 30519) (by decide +kernel)
  have hs11 : ∀ p ∈ seg11, pi p.1 = p.2 := checkSegs30_sound (by omega) hP2_eq.down hle2 hdvd2 seg11 356970 30519 segOk11.down h11
  have h12 : pi 404430 = 34188 := hs11 (404430, 34188) (by decide +kernel)
  have hs12 : ∀ p ∈ seg12, pi p.1 = p.2 := checkSegs30_sound (by omega) hP2_eq.down hle2 hdvd2 seg12 404430 34188 segOk12.down h12
  have h13 : pi 435510 = 36605 := hs12 (435510, 36605) (by decide +kernel)
  have hs13 : ∀ p ∈ seg13, pi p.1 = p.2 := checkSegs30_sound (by omega) hP2_eq.down hle2 hdvd2 seg13 435510 36605 segOk13.down h13
  have h14 : pi 469650 = 39196 := hs13 (469650, 39196) (by decide +kernel)
  have hs14 : ∀ p ∈ seg14, pi p.1 = p.2 := checkSegs30_sound (by omega) hP2_eq.down hle2 hdvd2 seg14 469650 39196 segOk14.down h14
  have h15 : pi 500010 = 41539 := hs14 (500010, 41539) (by decide +kernel)
  have hs15 : ∀ p ∈ seg15, pi p.1 = p.2 := checkSegs30_sound (by omega) hP2_eq.down hle2 hdvd2 seg15 500010 41539 segOk15.down h15
  have h16 : pi 552000 = 45476 := hs15 (552000, 45476) (by decide +kernel)
  have hs16 : ∀ p ∈ seg16, pi p.1 = p.2 := checkSegs30_sound (by omega) hP3_eq.down hle3 hdvd3 seg16 552000 45476 segOk16.down h16
  have h17 : pi 593100 = 48577 := hs16 (593100, 48577) (by decide +kernel)
  have hs17 : ∀ p ∈ seg17, pi p.1 = p.2 := checkSegs30_sound (by omega) hP3_eq.down hle3 hdvd3 seg17 593100 48577 segOk17.down h17
  have h18 : pi 631050 = 51411 := hs17 (631050, 51411) (by decide +kernel)
  have hs18 : ∀ p ∈ seg18, pi p.1 = p.2 := checkSegs30_sound (by omega) hP3_eq.down hle3 hdvd3 seg18 631050 51411 segOk18.down h18
  have h19 : pi 671040 = 54388 := hs18 (671040, 54388) (by decide +kernel)
  have hs19 : ∀ p ∈ seg19, pi p.1 = p.2 := checkSegs30_sound (by omega) hP3_eq.down hle3 hdvd3 seg19 671040 54388 segOk19.down h19
  have h20 : pi 713880 = 57596 := hs19 (713880, 57596) (by decide +kernel)
  have hs20 : ∀ p ∈ seg20, pi p.1 = p.2 := checkSegs30_sound (by omega) hP3_eq.down hle3 hdvd3 seg20 713880 57596 segOk20.down h20
  have h21 : pi 759600 = 60947 := hs20 (759600, 60947) (by decide +kernel)
  have hs21 : ∀ p ∈ seg21, pi p.1 = p.2 := checkSegs30_sound (by omega) hP3_eq.down hle3 hdvd3 seg21 759600 60947 segOk21.down h21
  have h22 : pi 808800 = 64595 := hs21 (808800, 64595) (by decide +kernel)
  have hs22 : ∀ p ∈ seg22, pi p.1 = p.2 := checkSegs30_sound (by omega) hP3_eq.down hle3 hdvd3 seg22 808800 64595 segOk22.down h22
  have h23 : pi 861210 = 68438 := hs22 (861210, 68438) (by decide +kernel)
  have hs23 : ∀ p ∈ seg23, pi p.1 = p.2 := checkSegs30_sound (by omega) hP3_eq.down hle3 hdvd3 seg23 861210 68438 segOk23.down h23
  have h24 : pi 917250 = 72532 := hs23 (917250, 72532) (by decide +kernel)
  have hs24 : ∀ p ∈ seg24, pi p.1 = p.2 := checkSegs30_sound (by omega) hP3_eq.down hle3 hdvd3 seg24 917250 72532 segOk24.down h24
  intro p hp
  obtain ⟨s, hs, hps⟩ := List.mem_flatten.mp hp
  simp only [segList, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs0 p hps
  · exact hs1 p hps
  · exact hs2 p hps
  · exact hs3 p hps
  · exact hs4 p hps
  · exact hs5 p hps
  · exact hs6 p hps
  · exact hs7 p hps
  · exact hs8 p hps
  · exact hs9 p hps
  · exact hs10 p hps
  · exact hs11 p hps
  · exact hs12 p hps
  · exact hs13 p hps
  · exact hs14 p hps
  · exact hs15 p hps
  · exact hs16 p hps
  · exact hs17 p hps
  · exact hs18 p hps
  · exact hs19 p hps
  · exact hs20 p hps
  · exact hs21 p hps
  · exact hs22 p hps
  · exact hs23 p hps
  · exact hs24 p hps

lemma piTree_sound (x v : ℕ) (hg : piTree.get x = some v) : pi x = v :=
  PiTree.get_sound ((beq_iff_eq.mp treeEqOk.down) ▸ allSegs_sound) hg

theorem main_h2 : OMA.R_oeis_a351386_R2_H3_R1.H2 := by
  intro n hn1 hn2
  exact checkCover_sound piTree_sound blocks 50000 coverOk.down n hn1 hn2

end OeisA351386H2

theorem OMA.solution : OMA.R_oeis_a351386_R2_H3_R1.H2 := OeisA351386H2.main_h2
