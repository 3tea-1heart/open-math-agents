import OMAStatements.S_oeis_a402275
import Mathlib

-- Credit: @kumagi
-- Source: https://oeis.org/A402275
-- Prime index, factorial gap and extension lemmas adapted from R1.
-- Credit: @gawydion
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a402275.R1.lean (via LTS Wiki)

namespace OMA.R_oeis_a402275_R2

open OMA.S_oeis_a402275

lemma primeAt_prime (k : ℕ) : (primeAt k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

lemma primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma primeAt_count {p : ℕ} (hp : p.Prime) : primeAt (Nat.count Nat.Prime p) = p :=
  Nat.nth_count hp

lemma exists_large_gap (M : ℕ) : ∃ m : ℕ, M < m ∧ 10 < gap m := by
  let P : ℕ := max (primeAt (M + 1)) 12 + 12
  let F : ℕ := P.factorial
  have hP12 : 12 ≤ P := by omega
  have hPM : primeAt (M + 1) < P := by omega
  have hPF : P ≤ F := Nat.self_le_factorial P
  have hnot_prime : ∀ d : ℕ, 2 ≤ d → d ≤ 12 → ¬ (F + d).Prime := by
    intro d hd2 hd12 hp
    have hdP : d ≤ P := le_trans hd12 hP12
    have hdvdF : d ∣ F := Nat.dvd_factorial (by omega) hdP
    have hdvd : d ∣ F + d := dvd_add hdvdF (dvd_refl d)
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2
    · omega
    · have hFpos : 0 < F := Nat.factorial_pos P
      omega
  have hex : ∃ k : ℕ, F + 2 ≤ primeAt k := by
    obtain ⟨p, hple, hp⟩ := Nat.exists_infinite_primes (F + 2)
    exact ⟨Nat.count Nat.Prime p, by rwa [primeAt_count hp]⟩
  classical
  let k₀ : ℕ := Nat.find hex
  have hk₀_ge : F + 2 ≤ primeAt k₀ := Nat.find_spec hex
  have hk₀_gt : M + 1 < k₀ := by
    by_contra hle
    push Not at hle
    have h1 : primeAt k₀ ≤ primeAt (M + 1) := primeAt_strictMono.monotone hle
    omega
  let m : ℕ := k₀ - 1
  have hm_succ : m + 1 = k₀ := by omega
  have hm_lt : m < k₀ := by omega
  have hm_le : primeAt m < F + 2 := lt_of_not_ge (Nat.find_min hex hm_lt)
  have hk₀_prime : (primeAt k₀).Prime := primeAt_prime k₀
  have hk₀_ge13 : F + 13 ≤ primeAt k₀ := by
    by_contra hlt
    push Not at hlt
    have hd2 : 2 ≤ primeAt k₀ - F := by omega
    have hd12 : primeAt k₀ - F ≤ 12 := by omega
    have heq : F + (primeAt k₀ - F) = primeAt k₀ := by omega
    exact hnot_prime (primeAt k₀ - F) hd2 hd12 (by rwa [heq])
  refine ⟨m, by omega, ?_⟩
  unfold gap
  rw [hm_succ]
  omega

lemma extend_to_cluster {m a b : ℕ} (hma : m < a) (hab : a ≤ b)
    (hm : 10 < gap m) (hrun : ∀ k ∈ Finset.Ico a b, gap k ≤ 10) :
    ∃ i j : ℕ, m < i ∧ IsCluster i j ∧ primeAt b - primeAt a ≤ primeAt j - primeAt i := by
  classical
  have hex_r : ∃ r : ℕ, b ≤ r ∧ 10 < gap r := by
    obtain ⟨r, hr, hgr⟩ := exists_large_gap b
    exact ⟨r, le_of_lt hr, hgr⟩
  let j : ℕ := Nat.find hex_r
  have hj_spec : b ≤ j ∧ 10 < gap j := Nat.find_spec hex_r
  let S : Finset ℕ := (Finset.Ico m a).filter (fun k => 10 < gap k)
  have hS_ne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_refl m, hma⟩, hm⟩⟩
  let m' : ℕ := S.max' hS_ne
  have hm'_mem : m' ∈ S := Finset.max'_mem S hS_ne
  have hm'_ico : m ≤ m' ∧ m' < a := Finset.mem_Ico.mp (Finset.mem_filter.mp hm'_mem).1
  have hm'_gap : 10 < gap m' := (Finset.mem_filter.mp hm'_mem).2
  let i : ℕ := m' + 1
  have hi_le_a : i ≤ a := hm'_ico.2
  have hi_le_j : i ≤ j := le_trans hi_le_a (le_trans hab hj_spec.1)
  refine ⟨i, j, by omega, ?_, ?_⟩
  · refine ⟨hi_le_j, Or.inr ?_, ?_, hj_spec.2⟩
    · simpa [i] using hm'_gap
    · intro k hk
      rw [Finset.mem_Ico] at hk
      by_cases hka : k < a
      · by_contra hgt
        push Not at hgt
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hka⟩, hgt⟩
        have hkle : k ≤ m' := Finset.le_max' S k hkS
        omega
      · by_cases hkb : k < b
        · exact hrun k (Finset.mem_Ico.mpr ⟨by omega, hkb⟩)
        · by_contra hgt
          push Not at hgt
          have hmin := Nat.find_min hex_r hk.2
          exact hmin ⟨by omega, hgt⟩
  · have hia : primeAt i ≤ primeAt a := primeAt_strictMono.monotone hi_le_a
    have hbj : primeAt b ≤ primeAt j := primeAt_strictMono.monotone hj_spec.1
    omega

lemma constellation_gaps {h : List ℕ} {a₀ b₀ n : ℕ}
    (hhead : h.head? = some a₀) (hlast : h.getLast? = some b₀)
    (hpw : h.Pairwise (· < ·))
    (hgap : ∀ (i : ℕ) (hi : i + 1 < h.length), h[i + 1] - h[i] ≤ 10)
    (hpr : ∀ x ∈ h, (n + x).Prime) :
    let a := Nat.count Nat.Prime (n + a₀)
    let b := Nat.count Nat.Prime (n + b₀)
    primeAt a = n + a₀ ∧ primeAt b = n + b₀ ∧ a ≤ b ∧
      ∀ k ∈ Finset.Ico a b, gap k ≤ 10 := by
  have hne : h ≠ [] := by
    intro he
    simp [he] at hhead
  have hlen : 0 < h.length := List.length_pos_of_ne_nil hne
  have ha₀_mem : a₀ ∈ h := List.mem_of_head? hhead
  have hb₀_mem : b₀ ∈ h := List.mem_of_getLast? hlast
  have h0_eq : h[0]'hlen = a₀ := by
    rw [List.head?_eq_getElem?] at hhead
    rw [List.getElem?_eq_getElem hlen] at hhead
    exact Option.some.inj hhead
  have hlast_eq : h[h.length - 1]'(by omega) = b₀ := by
    rw [List.getLast?_eq_getElem?] at hlast
    rw [List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  have ha_eq : primeAt (Nat.count Nat.Prime (n + a₀)) = n + a₀ := primeAt_count (hpr a₀ ha₀_mem)
  have hb_eq : primeAt (Nat.count Nat.Prime (n + b₀)) = n + b₀ := primeAt_count (hpr b₀ hb₀_mem)
  have ha₀_le_b₀ : a₀ ≤ b₀ := by
    by_cases h1 : h.length = 1
    · have : 0 = h.length - 1 := by omega
      rw [← h0_eq, ← hlast_eq]
      simp [this]
    · have hlt : 0 < h.length - 1 := by omega
      have := (List.pairwise_iff_getElem.mp hpw) 0 (h.length - 1) hlen (by omega) hlt
      rw [h0_eq, hlast_eq] at this
      exact le_of_lt this
  have hab : Nat.count Nat.Prime (n + a₀) ≤ Nat.count Nat.Prime (n + b₀) := by
    by_contra hlt
    push Not at hlt
    have := primeAt_strictMono hlt
    rw [ha_eq, hb_eq] at this
    omega
  refine ⟨ha_eq, hb_eq, hab, ?_⟩
  intro k hk
  rw [Finset.mem_Ico] at hk
  have hpk_ge : n + a₀ ≤ primeAt k := by
    rw [← ha_eq]
    exact primeAt_strictMono.monotone hk.1
  have hpk_lt : primeAt k < n + b₀ := by
    rw [← hb_eq]
    exact primeAt_strictMono hk.2
  classical
  let T : Finset ℕ := (Finset.range h.length).filter (fun i =>
    if hi : i < h.length then n + h[i] ≤ primeAt k else False)
  have h0T : 0 ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen, ?_⟩
    simp [hlen, h0_eq, hpk_ge]
  have hT_ne : T.Nonempty := ⟨0, h0T⟩
  let r : ℕ := T.max' hT_ne
  have hrT : r ∈ T := Finset.max'_mem T hT_ne
  have hr_lt : r < h.length := Finset.mem_range.mp (Finset.mem_filter.mp hrT).1
  have hr_le : n + h[r] ≤ primeAt k := by
    have hspec := (Finset.mem_filter.mp hrT).2
    simpa [hr_lt] using hspec
  have hr1_lt : r + 1 < h.length := by
    by_contra hge
    have heq : r = h.length - 1 := by omega
    have : h[r] = b₀ := by
      rw [← hlast_eq]
      congr 1
    omega
  have hr1_gt : primeAt k < n + h[r + 1] := by
    by_contra hle
    push Not at hle
    have hr1T : r + 1 ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1_lt, ?_⟩
      simp [hr1_lt, hle]
    have := Finset.le_max' T (r + 1) hr1T
    omega
  have hr1_prime : (n + h[r + 1]).Prime := hpr (h[r + 1]) (List.getElem_mem hr1_lt)
  let c : ℕ := Nat.count Nat.Prime (n + h[r + 1])
  have hc_eq : primeAt c = n + h[r + 1] := primeAt_count hr1_prime
  have hk_lt_c : k < c := by
    by_contra hle
    push Not at hle
    have := primeAt_strictMono.monotone hle
    rw [hc_eq] at this
    omega
  have hpk1_le : primeAt (k + 1) ≤ n + h[r + 1] := by
    rw [← hc_eq]
    exact primeAt_strictMono.monotone hk_lt_c
  have hstep : h[r + 1] - h[r] ≤ 10 := hgap r hr1_lt
  unfold gap
  omega



/-- Consecutive tens would cover every residue modulo three. A nine is
impossible by parity. Thus a step of ten must be followed by at most eight. -/
lemma reach {x b r : ℕ} {xs : List ℕ} (hr : r < 3)
    (hres : ∀ u ∈ x :: xs, u%2 = 0 ∧ u%3 ≠ r)
    (hc : (x :: xs).IsChain (fun a b : ℕ => a < b ∧ b ≤ a+10))
    (hb : (x :: xs).getLast? = some b) :
    b ≤ x+9*xs.length+(if (x+10)%3 = r then 0 else 1) := by
  induction xs generalizing x with
  | nil => simp at hb; omega
  | cons y ys ih =>
    obtain ⟨⟨hxy,hy⟩,h⟩ := List.isChain_cons_cons.mp hc
    have he : (y :: ys).getLast? = some b := by simpa using hb
    have h1 := hres x (by simp)
    have h2 := hres y (by simp)
    have := ih (fun u hu => hres u (List.mem_cons_of_mem _ hu)) h he
    simp only [List.length_cons]
    by_cases hten : y = x+10
    · subst y
      have hx : (x+10+10)%3 = r := by
        have hm : x%3 < 3 := Nat.mod_lt _ (by decide)
        rw [Nat.add_mod x 10 3] at h2
        rw [Nat.add_mod (x+10) 10 3,Nat.add_mod x 10 3]
        generalize x%3 = a at *
        interval_cases a <;> interval_cases r <;> norm_num at *
      rw [if_pos hx] at this
      rw [if_neg h2.2]
      omega
    · have h8 : y ≤ x+8 := by omega
      split_ifs at * <;> omega

/-- Check a search tree by following any putative path through it. A branch
can be cut off by the remaining span budget or a local obstruction. Prefix L
has already been processed, x is the current point and xs is the suffix. -/
lemma exhaust (P : List (List ℕ)) (r : ℕ) (hr : r < 3)
    (k : ℕ) (L : List ℕ) (x b : ℕ) (xs : List ℕ)
    (ha : (∀ p : ℕ, p.Prime → ∃ r < p, ∀ u ∈ L ++ (x :: xs), u%p ≠ r))
    (hc : (x :: xs).IsChain (fun a b : ℕ => a < b ∧ b ≤ a+10))
    (hb : (x :: xs).getLast? = some b) (hl : 111 < b) (hk : xs.length ≤ k)
    (hres : ∀ u ∈ x :: xs, u%2 = 0 ∧ u%3 ≠ r)
    (cert : (List.range (k+1)).foldl (fun (f : List ℕ → ℕ → Bool) j L x =>
        if x+9*j+1 ≤ 111 then true
        else if x%2 = 0 ∧ x%3 ≠ r then
          (decide (111 < x → (∀ p ∈ [5,7,11,13], ∃ r ∈ List.range p,
            ∀ u ∈ L ++ [x], u%p ≠ r) → L ++ [x] ∈ P)) &&
          (List.range 10).all (fun d => f (L ++ [x]) (x+d+1))
        else true)
      (fun _ _ => true) L x = true) :
    L ++ (x :: xs) ∈ P := by
  induction k using Nat.strong_induction_on generalizing L x xs
  rename_i k ih
  have onPrefix (p : ℕ) (hp : p.Prime) :
      ∃ r ∈ List.range p, ∀ u ∈ L ++ [x], u%p ≠ r := by
    obtain ⟨r,hr,hu⟩ := ha p hp
    refine ⟨r,List.mem_range.mpr hr,?_⟩
    intro u h
    apply hu
    simpa only [List.mem_append,List.mem_singleton,List.mem_cons] using
      (show u ∈ L ∨ u = x ∨ u ∈ xs from by
        simp only [List.mem_append,List.mem_singleton] at h
        tauto)
  have h23 := hres x (by simp)
  have big := reach hr hres hc hb
  have hcut : ¬ x+9*k+1 ≤ 111 := by split at big <;> omega
  rw [List.range_succ (n := k),List.foldl_append,List.foldl_cons,List.foldl_nil] at cert
  simp only [if_neg hcut,if_pos h23,Bool.and_eq_true,decide_eq_true_eq] at cert
  cases k with
  | zero =>
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    simp at hb
    exact cert.1 (by omega) (fun p hp => onPrefix p
      ((by decide : ∀ a ∈ [5,7,11,13], Nat.Prime a) p hp))
  | succ k =>
    cases xs with
    | nil =>
      simp at hb
      exact cert.1 (by omega) (fun p hp => onPrefix p
        ((by decide : ∀ a ∈ [5,7,11,13], Nat.Prime a) p hp))
    | cons y ys =>
      obtain ⟨⟨hxy,hy⟩,h⟩ := List.isChain_cons_cons.mp hc
      have ht := List.all_eq_true.mp cert.2 (y-x-1) (List.mem_range.mpr (by omega))
      rw [show x+(y-x-1)+1 = y by omega] at ht
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        ih k (by omega) (L ++ [x]) y ys (by simpa using ha) h (by simpa using hb)
          (by simpa using hk) (fun u hu => hres u (List.mem_cons_of_mem _ hu)) ht

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem classify {xs : List ℕ} {b : ℕ}
    (ha : ∀ p : ℕ, p.Prime → ∃ r < p, ∀ u ∈ 0 :: xs, u%p ≠ r)
    (hc : (0 :: xs).IsChain (fun a b : ℕ => a < b ∧ b ≤ a+10))
    (hb : (0 :: xs).getLast? = some b) (hl : 111 < b) (hk : xs.length ≤ 13) :
    0 :: xs ∈ ([
    [0,10,18,28,36,46,54,64,70,78,88,96,106,114],
    [0,10,18,28,36,46,54,60,70,78,88,96,106,114],
    [0,10,18,28,36,46,52,60,70,78,88,96,106,112],
    [0,10,18,28,36,46,52,60,70,78,88,96,102,112],
    [0,10,16,24,34,42,52,60,66,76,84,94,102,112],
    [0,8,18,26,36,44,54,60,68,78,86,96,104,114],
    [0,8,18,26,36,44,50,60,68,78,86,96,104,114],
    [0,6,16,24,34,42,52,60,66,76,84,94,102,112]] : List (List ℕ)) := by
  obtain ⟨r,hr,hr'⟩ := ha 3 Nat.prime_three
  obtain ⟨q,hq,hq'⟩ := ha 2 Nat.prime_two
  have hres : ∀ u ∈ 0 :: xs, u%2 = 0 ∧ u%3 ≠ r := by
    intro u hu
    have := hq' 0 (by simp)
    have := hq' u hu
    exact ⟨by omega,hr' u hu⟩
  refine exhaust _ r hr 13 [] 0 b xs ha hc hb hl hk hres ?_
  have hn := hr' 0 (by simp)
  have hpos : 0 < r := by omega
  interval_cases r <;> decide +kernel


/-- For large moduli it is enough to count the distinct marks. -/
lemma local_check {L : List ℕ}
    (h : ∀ p ∈ List.range (L.length+1), Nat.Prime p →
      ∃ r ∈ List.range p, ∀ u ∈ L, u%p ≠ r) : (∀ p : ℕ, p.Prime → ∃ r < p, ∀ u ∈ L, u%p ≠ r) := by
  intro p hp
  by_cases hle : p ≤ L.length
  · obtain ⟨r,hr,hu⟩ := h p (List.mem_range.mpr (by omega)) hp
    exact ⟨r,List.mem_range.mp hr,hu⟩
  obtain ⟨r,hr,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (L.toFinset.image (fun u => u%p)).card < (Finset.range p).card by
      rw [Finset.card_range]
      exact lt_of_le_of_lt (Finset.card_image_le.trans L.toFinset_card_le) (by omega))
  exact ⟨r,Finset.mem_range.mp hr,fun u hu he =>
    hm (Finset.mem_image.mpr ⟨u,List.mem_toFinset.mpr hu,he⟩)⟩

set_option maxHeartbeats 2000000 in
theorem eight_patterns :
    ∀ L ∈ ([
    [0,10,18,28,36,46,54,64,70,78,88,96,106,114],
    [0,10,18,28,36,46,54,60,70,78,88,96,106,114],
    [0,10,18,28,36,46,52,60,70,78,88,96,106,112],
    [0,10,18,28,36,46,52,60,70,78,88,96,102,112],
    [0,10,16,24,34,42,52,60,66,76,84,94,102,112],
    [0,8,18,26,36,44,54,60,68,78,86,96,104,114],
    [0,8,18,26,36,44,50,60,68,78,86,96,104,114],
    [0,6,16,24,34,42,52,60,66,76,84,94,102,112]] : List (List ℕ)), (L.length = 14 ∧ L.head? = some 0 ∧
      (∃ b ∈ [112,114], L.getLast? = some b) ∧
      L.IsChain (fun a b : ℕ => a < b ∧ b ≤ a+10) ∧
      L.Pairwise (· < ·)) ∧ (∀ p : ℕ, p.Prime → ∃ r < p, ∀ u ∈ L, u%p ≠ r) := by
  have hc : ∀ L ∈ ([
    [0,10,18,28,36,46,54,64,70,78,88,96,106,114],
    [0,10,18,28,36,46,54,60,70,78,88,96,106,114],
    [0,10,18,28,36,46,52,60,70,78,88,96,106,112],
    [0,10,18,28,36,46,52,60,70,78,88,96,102,112],
    [0,10,16,24,34,42,52,60,66,76,84,94,102,112],
    [0,8,18,26,36,44,54,60,68,78,86,96,104,114],
    [0,8,18,26,36,44,50,60,68,78,86,96,104,114],
    [0,6,16,24,34,42,52,60,66,76,84,94,102,112]] : List (List ℕ)), (L.length = 14 ∧ L.head? = some 0 ∧
      (∃ b ∈ [112,114], L.getLast? = some b) ∧
      L.IsChain (fun a b : ℕ => a < b ∧ b ≤ a+10) ∧
      L.Pairwise (· < ·)) ∧
      (∀ p ∈ List.range (L.length+1), Nat.Prime p →
        ∃ r ∈ List.range p, ∀ u ∈ L, u%p ≠ r) := by decide +kernel
  exact fun L hL => ⟨(hc L hL).1,local_check (hc L hL).2⟩

/-- The lower bound is unconditional, even for marked primes which skip
some of the primes in the interval. Equality forces one of eight patterns. -/
theorem sparse_bound {t b : ℕ} {xs : List ℕ} (ht : 14 < t)
    (hpr : ∀ u ∈ 0 :: xs, Nat.Prime (t+u))
    (hc : (0 :: xs).IsChain (fun a b : ℕ => a < b ∧ b ≤ a+10))
    (hb : (0 :: xs).getLast? = some b) (hl : 111 < b) :
    14 ≤ (0 :: xs).length ∧ ((0 :: xs).length = 14 →
      0 :: xs ∈ ([
    [0,10,18,28,36,46,54,64,70,78,88,96,106,114],
    [0,10,18,28,36,46,54,60,70,78,88,96,106,114],
    [0,10,18,28,36,46,52,60,70,78,88,96,106,112],
    [0,10,18,28,36,46,52,60,70,78,88,96,102,112],
    [0,10,16,24,34,42,52,60,66,76,84,94,102,112],
    [0,8,18,26,36,44,54,60,68,78,86,96,104,114],
    [0,8,18,26,36,44,50,60,68,78,86,96,104,114],
    [0,6,16,24,34,42,52,60,66,76,84,94,102,112]] : List (List ℕ))) := by
  by_cases hk : xs.length ≤ 13
  · have ha : ∀ p : ℕ, p.Prime → ∃ r < p, ∀ u ∈ 0 :: xs, u%p ≠ r := by
      apply local_check
      intro p hp hprp
      have := List.mem_range.mp hp
      simp only [List.length_cons] at this
      refine ⟨(p-t%p)%p,List.mem_range.mpr (Nat.mod_lt _ hprp.pos),?_⟩
      intro u hu he
      have hd : p ∣ t+u := by
        apply Nat.modEq_zero_iff_dvd.mp
        calc
          t+u ≡ t%p + (p-t%p) [MOD p] := (Nat.mod_modEq _ _).symm.add he
          _ = p := Nat.add_sub_of_le (Nat.mod_lt _ hprp.pos).le
          _ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
      exact (Nat.prime_def_lt'.mp (hpr u hu)).2 p hprp.two_le (by omega) hd
    have hL := classify ha hc hb hl hk
    exact ⟨(eight_patterns _ hL).1.1.ge,fun _ => hL⟩
  · simp only [List.length_cons]
    exact ⟨by omega,fun h => by omega⟩

open Finset

/-- Any composite survivor has a pair of proper factors just above X.
Their excesses a ≤ b have a+b ≤ 2k. Fold the part b > k across the
diagonal so all possible products fit in one k by k square. Also, each
factor is too small to be composite, giving the second bound by counting
unordered pairs of primes, with repetitions allowed. -/
lemma product_cover (X k : ℕ) (hX : 2 ≤ X) (hk : X+2*k ≤ X*X) :
    ∃ F : Finset ℕ, F.card ≤ (min (k*k) (Nat.choose (((Ioc X (X+2*k)).filter Nat.Prime).card+1) 2)) ∧ ∀ m : ℕ, X*X ≤ m →
      m < X*X+(2*k+1)*X →
      (∀ p : ℕ, p.Prime → p ≤ X → ¬ p ∣ m) → ¬ m.Prime → m ∈ F := by
  let U := Icc 1 k
  let f := fun z : ℕ × ℕ =>
    if z.1 ≤ z.2 then (X+z.1)*(X+z.2) else (X+z.2)*(X+(2*k+1-z.1))
  let Q := (Ioc X (X+2*k)).filter Nat.Prime
  let g : Sym2 ℕ → ℕ := Sym2.lift ⟨Nat.mul,Nat.mul_comm⟩
  let A := (U ×ˢ U).image f
  let D := Q.sym2.image g
  refine ⟨A ∩ D,le_min ?_ ?_,?_⟩
  · refine (card_le_card (inter_subset_left (s₁ := A) (s₂ := D))).trans
      (card_image_le.trans ?_)
    simp [U,Nat.card_Icc]
  · refine (card_le_card (inter_subset_right (s₁ := A) (s₂ := D))).trans
      (card_image_le.trans ?_)
    rw [card_sym2]
  intro m hm hhi rough hcomp
  have hm' : 2 ≤ m := by nlinarith
  obtain ⟨d,hdv,hd,hdm⟩ := Nat.exists_dvd_of_not_prime2 hm' hcomp
  obtain ⟨e,he⟩ := hdv
  have he2 : 2 ≤ e := by
    by_contra! h
    interval_cases e <;> simp at he <;> omega
  have big (r : ℕ) (hr : 2 ≤ r) (h : r ∣ m) : X < r := by
    by_contra! hle
    exact rough r.minFac (Nat.minFac_prime (by omega))
      ((Nat.minFac_le_of_dvd hr (dvd_refl r)).trans hle)
      ((Nat.minFac_dvd r).trans h)
  have h1 := big d hd ⟨e,he⟩
  have h2 := big e he2 ⟨d,he.trans (Nat.mul_comm d e)⟩
  let a := min d e-X
  let b := max d e-X
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hab : a ≤ b := by dsimp [a,b]; omega
  have prod : m = (X+a)*(X+b) := by
    dsimp [a,b]
    rw [Nat.add_sub_of_le (by omega),Nat.add_sub_of_le (by omega)]
    rcases le_total d e with h | h
    · simpa [min_eq_left h,max_eq_right h] using he
    · simpa [min_eq_right h,max_eq_left h,mul_comm] using he
  have hsum : a+b ≤ 2*k := by
    by_contra! h
    have := Nat.mul_le_mul_right X (show 2*k+1 ≤ a+b by omega)
    nlinarith
  have isPrime (w : ℕ) (hw : X < w) (hw' : w ≤ X+2*k) (hdw : w ∣ m) :
      w ∈ Q := by
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hw,hw'⟩,?_⟩
    by_contra hn
    have hfac := Nat.minFac_sq_le_self (by omega : 0 < w) hn
    have hgt := big w.minFac (Nat.minFac_prime (by omega : w ≠ 1)).two_le
      ((Nat.minFac_dvd w).trans hdw)
    nlinarith
  have hdQ := isPrime (X+a) (by omega) (by omega) ⟨X+b,prod⟩
  have heQ := isPrime (X+b) (by omega) (by omega) ⟨X+a,prod.trans (Nat.mul_comm _ _)⟩
  refine mem_inter.mpr ⟨?_,mem_image.mpr ⟨Sym2.mk (X+a) (X+b),
    mk_mem_sym2_iff.mpr ⟨hdQ,heQ⟩,prod.symm⟩⟩
  by_cases h : b ≤ k
  · exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_Icc.mpr ⟨ha,by omega⟩,mem_Icc.mpr ⟨by omega,h⟩⟩,
      by simpa [f,hab] using prod.symm⟩
  · let c := 2*k+1-b
    have hac : a < c := by dsimp [c]; omega
    have hck : c ≤ k := by dsimp [c]; omega
    exact mem_image.mpr ⟨(c,a),mem_product.mpr
      ⟨mem_Icc.mpr ⟨by omega,hck⟩,mem_Icc.mpr ⟨ha,by omega⟩⟩,
      by simpa [f,not_le.mpr hac,show 2*k+1-c=b by dsimp [c]; omega] using prod.symm⟩


/-- A lower bound on a finite sieve count at arbitrarily high cutoffs.
Only the eight shortest patterns are tested. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ X k : ℕ, B < X ∧ 0 < k ∧ X+2*k ≤ X*X ∧
    ∃ L ∈ ([
    [0,10,18,28,36,46,54,64,70,78,88,96,106,114],
    [0,10,18,28,36,46,54,60,70,78,88,96,106,114],
    [0,10,18,28,36,46,52,60,70,78,88,96,106,112],
    [0,10,18,28,36,46,52,60,70,78,88,96,102,112],
    [0,10,16,24,34,42,52,60,66,76,84,94,102,112],
    [0,8,18,26,36,44,54,60,68,78,86,96,104,114],
    [0,8,18,26,36,44,50,60,68,78,86,96,104,114],
    [0,6,16,24,34,42,52,60,66,76,84,94,102,112]] : List (List ℕ)), ∃ S : Finset ℕ,
    14*(min (k*k) (Nat.choose (((Ioc X (X+2*k)).filter Nat.Prime).card+1) 2)) < S.card ∧ (∀ t ∈ S, X*X ≤ t ∧ ∀ a ∈ L,
      t+a < X*X+(2*k+1)*X ∧ ∀ p : ℕ, p.Prime → p ≤ X → ¬ p ∣ t+a)

/-- The uniform loss estimate for all finite patterns. -/
def H2 : Prop :=
  ∀ X k : ℕ, 2 ≤ X → X+2*k ≤ X*X → ∀ (L : List ℕ) (S : Finset ℕ),
    (∀ t ∈ S, X*X ≤ t ∧ ∀ a ∈ L,
      t+a < X*X+(2*k+1)*X ∧ ∀ p : ℕ, p.Prime → p ≤ X → ¬ p ∣ t+a) →
    (∀ t ∈ S, ∃ a ∈ L, ¬ Nat.Prime (t+a)) → S.card ≤ L.length*(min (k*k) (Nat.choose (((Ioc X (X+2*k)).filter Nat.Prime).card+1) 2))

theorem loss_bound : H2 := by
  intro X k hX hk L S hs hb
  obtain ⟨F,hF,hcover⟩ := product_cover X k hX hk
  let f : ℕ × ℕ → ℕ := fun z => z.2 - z.1
  have hsub : S ⊆ (L.toFinset ×ˢ F).image f := by
    intro t ht
    obtain ⟨a,ha,hc⟩ := hb t ht
    obtain ⟨hl,h⟩ := hs t ht
    obtain ⟨hh,hr⟩ := h a ha
    have hm := hcover (t+a) (by omega) hh hr hc
    exact mem_image.mpr ⟨(a,t+a),mem_product.mpr ⟨List.mem_toFinset.mpr ha,hm⟩,
      Nat.add_sub_cancel t a⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product]
  exact Nat.mul_le_mul L.toFinset_card_le hF

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402275.main := by
  intro h1 h2 B
  obtain ⟨m,hBm,hgm⟩ := exists_large_gap B
  obtain ⟨X,k,hX,_,hk,L,hL,S,hsize,hs⟩ := h1 (max 2 (primeAt m))
  obtain ⟨hlen,hhead,⟨b₀,hb,hlast⟩,hc,hpw⟩ := (eight_patterns _ hL).1
  have hspan : 111 < b₀ - 0 := by simp at hb; omega
  have hgap : ∀ i : ℕ, ∀ hi : i+1 < L.length, L[i+1] - L[i] ≤ 10 := by
    intro i hi
    have h := (List.isChain_iff_getElem.mp hc i hi).2
    omega
  have hex : ∃ n ∈ S, ∀ a ∈ L, Nat.Prime (n+a) := by
    by_contra! h
    have := h2 X k (by omega) hk L S hs h
    rw [hlen] at this
    omega
  obtain ⟨n,hn,hpr⟩ := hex
  have hmn : primeAt m < n := by
    have := (hs n hn).1
    have : X ≤ X*X := Nat.le_mul_of_pos_right X (by omega)
    omega
  obtain ⟨ha_eq, hb_eq, hab, hrun⟩ := constellation_gaps hhead hlast hpw hgap hpr
  let a := Nat.count Nat.Prime (n + 0)
  let b := Nat.count Nat.Prime (n + b₀)
  have hma : m < a := by
    by_contra hle
    push Not at hle
    have := primeAt_strictMono.monotone hle
    change primeAt a ≤ primeAt m at this
    rw [ha_eq] at this
    omega
  obtain ⟨i, j, hmi, hclust, hspan_le⟩ := extend_to_cluster hma hab hgm hrun
  refine ⟨i, j, lt_trans hBm hmi, hclust, ?_⟩
  change primeAt b - primeAt a ≤ primeAt j - primeAt i at hspan_le
  rw [ha_eq, hb_eq] at hspan_le
  omega


theorem sieve_suffices : H1 → type_of% @OMA.S_oeis_a402275.main :=
  fun h => main h loss_bound

end OMA.R_oeis_a402275_R2
