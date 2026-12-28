import OMAReductions.R_oeis_a390642_R1_H1_R1_H2_R1

-- Reduction oeis-a390642.R1.H1.R1.H2.R1.H1.R1 of step oeis-a390642.R1.H1.R1.H2.R1.H1
-- Credit: @flash631

/-!
# Two interval tests for Rosen's sequence

The parent asks for a common lower limit of quadratic growth for the
terms and their partial sums. Write u(n) = a(n)/n². Test an interval
[n,dn] only when u(n) is close to its smallest value on that interval.
The test bounds just the other endpoint. The two factors are 2 and 3.

At indices approaching the lower limit both tests apply. They allow
propagation to any finite set of multiples of the form 2^i 3^j.
Products of these powers give a geometric progression with ratio
arbitrarily close to one. Monotonicity then gives simultaneous upper
bounds all the way back to a small initial interval.

The quadratic estimates use the exact pair counts from the first
reduction, OMA.R_oeis_a390642_R1.greedy_invariants.
-/

namespace OMA.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a390642 Filter Finset

/-
The increment argument follows Cinna Davis's proof for the Rosen sequence
(https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-954-rosen-sequence).
See also Lopez's argument using the pair count at the sequence terms
(https://github.com/Javilop/erdos-954-rosen/blob/08699bcd09e90d282cb800d372a9ef97fa2f5736/paper.tex).
-/
set_option maxHeartbeats 1500000 in
private theorem rosen_bounds (n : ℕ) : n^2 ≤ 4 * a n ∧ a n ≤ n^2 := by
  classical
  let rosenTriangle (n : ℕ) : Finset (ℕ × ℕ) :=
    (range n ×ˢ range n).filter fun p => p.1 ≤ p.2

  have rosenTriangle_mem {p : ℕ × ℕ} {n : ℕ} :
      p ∈ rosenTriangle n ↔ p.1 ≤ p.2 ∧ p.2 < n := by
    simp only [rosenTriangle, mem_filter, mem_product, mem_range]
    omega

  have rosenTriangle_mono {m n : ℕ} (h : m ≤ n) :
      rosenTriangle m ⊆ rosenTriangle n := by
    intro p hp
    obtain ⟨ho, hb⟩ := rosenTriangle_mem.mp hp
    exact rosenTriangle_mem.mpr ⟨ho, hb.trans_le h⟩

  have rosenTriangle_card (n : ℕ) :
      2 * (rosenTriangle n).card = n * (n + 1) := by
    induction n with
    | zero => simp [rosenTriangle]
    | succ n ih =>
      let row (p : ℕ) : ℕ × ℕ := (p, n)
      have hs : rosenTriangle (n + 1) = rosenTriangle n ∪ (range (n + 1)).image row := by
        ext p
        simp only [rosenTriangle_mem, mem_union, mem_image, mem_range]
        constructor
        · rintro ⟨ho, hb⟩
          by_cases hh : p.2 < n
          · exact Or.inl ⟨ho, hh⟩
          · have e : n = p.2 := by omega
            exact Or.inr ⟨p.1, by omega, Prod.ext rfl e⟩
        · rintro (⟨ho, hb⟩ | ⟨i, hi, rfl⟩)
          · exact ⟨ho, by omega⟩
          · exact ⟨by dsimp [row]; omega, by simp [row]⟩
      have hd : Disjoint (rosenTriangle n) ((range (n + 1)).image row) := by
        rw [Finset.disjoint_left]
        intro p hp hq
        rcases mem_image.mp hq with ⟨i, _, rfl⟩
        exact (Nat.lt_irrefl n) (rosenTriangle_mem.mp hp).2
      have hc : ((range (n + 1)).image row).card = n + 1 := by
        rw [card_image_of_injOn, card_range]
        intro i _ j _ hij
        exact congrArg Prod.fst hij
      rw [hs, card_union_of_disjoint hd, hc]
      nlinarith

  have rosen_upper (n : ℕ) : a n ≤ (rosenTriangle n).card := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have hx := OMA.R_oeis_a390642_R1.greedy_invariants.2 n
      have hb :
          ((range n ×ˢ range n).filter
            (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ a (p.1 + 1) + a (p.2 + 1) ≤ a (n + 1))).card
          ≤ (rosenTriangle n).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hp, ho, _⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hp, ho⟩
      have hn := rosenTriangle_card n
      have hs := rosenTriangle_card (n + 1)
      change a (n + 1) ≤ (rosenTriangle (n + 1)).card
      nlinarith

  /- Unordered pairs counted at the term `a n`, including the `n` pairs `(0, j)`.
  The pair `(0, 0)` is omitted so the count equals `a n`. -/
  let rosenPairs (n : ℕ) : Finset (ℕ × ℕ) := by
    exact (rosenTriangle (n + 1)).filter fun p => 0 < p.2 ∧ a p.1 + a p.2 ≤ a n

  have rosenPairs_mem {n : ℕ} {p : ℕ × ℕ} :
      p ∈ rosenPairs n ↔ p.1 ≤ p.2 ∧ p.2 ≤ n ∧ 0 < p.2 ∧ a p.1 + a p.2 ≤ a n := by
    simp only [rosenPairs, mem_filter, rosenTriangle_mem, Nat.lt_succ_iff]
    tauto

  have rosenPairs_mono {m n : ℕ} (hm : m ≤ n) : rosenPairs m ⊆ rosenPairs n := by
    intro p hp
    obtain ⟨ho, hb, hj, hs⟩ := rosenPairs_mem.mp hp
    exact rosenPairs_mem.mpr ⟨ho, hb.trans hm, hj,
      hs.trans (OMA.R_oeis_a390642_R1.greedy_invariants.1.monotone hm)⟩

  have rosenPairs_card (n : ℕ) : (rosenPairs n).card = a n := by
    cases n with
    | zero =>
      have he : rosenPairs 0 = ∅ := by
        ext p
        simp only [rosenPairs_mem, Finset.notMem_empty, iff_false]
        omega
      rw [he, card_empty]
      rfl
    | succ m =>
      let z (j : ℕ) : ℕ × ℕ := (0, j + 1)
      let f (ij : ℕ × ℕ) : ℕ × ℕ := (ij.1 + 1, ij.2 + 1)
      let old := (range m ×ˢ range m).filter
        (fun ij : ℕ × ℕ => ij.1 ≤ ij.2 ∧ a (ij.1+1) + a (ij.2+1) ≤ a (m+1))
      have ha := OMA.R_oeis_a390642_R1.greedy_invariants.1
      have h0 : a 0 = 0 := rfl
      have hc : old.card + (m + 1) = a (m + 1) :=
        OMA.R_oeis_a390642_R1.greedy_invariants.2 m
      have hz : ((range (m + 1)).image z).card = m + 1 := by
        rw [card_image_of_injOn, card_range]
        intro i _ j _ hij
        have e := congrArg Prod.snd hij
        change i + 1 = j + 1 at e
        omega
      have hf : (old.image f).card = old.card := by
        apply card_image_of_injOn
        intro i _ j _ hij
        apply Prod.ext
        · have e := congrArg Prod.fst hij
          change i.1 + 1 = j.1 + 1 at e
          omega
        · have e := congrArg Prod.snd hij
          change i.2 + 1 = j.2 + 1 at e
          omega
      have hd : Disjoint (old.image f) ((range (m + 1)).image z) := by
        rw [Finset.disjoint_left]
        intro p hp hq
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        obtain ⟨j, _, hj⟩ := mem_image.mp hq
        have e : 0 = i.1 + 1 := congrArg Prod.fst hj
        omega
      have he : rosenPairs (m + 1) = old.image f ∪ (range (m + 1)).image z := by
        ext p
        obtain ⟨i, j⟩ := p
        simp only [rosenPairs_mem, mem_union, mem_image, mem_range]
        constructor
        · rintro ⟨hij, hj, hj0, hs⟩
          change i ≤ j at hij
          change j ≤ m + 1 at hj
          change 0 < j at hj0
          change a i + a j ≤ a (m + 1) at hs
          rcases i with _ | i
          · exact Or.inr ⟨j - 1, by omega, Prod.ext rfl (by dsimp [z]; omega)⟩
          · have hi : 0 < a (i + 1) := h0 ▸ ha (Nat.zero_lt_succ i)
            have hj' : j < m + 1 := by
              by_contra! h
              have hm := ha.monotone h
              omega
            have e : j - 1 + 1 = j := by omega
            refine Or.inl ⟨(i, j - 1), ?_, Prod.ext rfl e⟩
            simp only [old, mem_filter, mem_product, mem_range, e]
            exact ⟨⟨by omega, by omega⟩, by omega, hs⟩
        · rintro (⟨p, hp, heq⟩ | ⟨t, ht, heq⟩)
          · have e1 : p.1 + 1 = i := congrArg Prod.fst heq
            have e2 : p.2 + 1 = j := congrArg Prod.snd heq
            rw [← e1, ← e2]
            obtain ⟨hp', hij, hs⟩ := mem_filter.mp hp
            have hj' := mem_range.mp (mem_product.mp hp').2
            exact ⟨by omega, by omega, Nat.zero_lt_succ _, hs⟩
          · have e1 : 0 = i := congrArg Prod.fst heq
            have e2 : t + 1 = j := congrArg Prod.snd heq
            rw [← e1, ← e2]
            have h : t + 1 ≤ m + 1 := by omega
            exact ⟨Nat.zero_le _, h, Nat.zero_lt_succ _,
              by simpa [h0] using ha.monotone h⟩
      rw [he, card_union_of_disjoint hd, hf, hz, hc]

  have rosen_inc_card (k h : ℕ) (hh : 2*h ≤ k+1) (hkl : h ≤ k) :
      a (k-h) + (rosenTriangle h).card ≤ a k := by
    induction h using Nat.strong_induction_on with
    | h h ih =>
      -- Row `t` supplies `t + 1` pairs with second index `k - t`.
      let f (p : ℕ × ℕ) : ℕ × ℕ := (p.1, k - p.2)
      have hf : ((rosenTriangle h).image f).card = (rosenTriangle h).card := by
        apply card_image_of_injOn
        intro i hi j hj hij
        have hi' := (rosenTriangle_mem.mp hi).2
        have hj' := (rosenTriangle_mem.mp hj).2
        have efst := congrArg Prod.fst hij
        change i.1 = j.1 at efst
        apply Prod.ext efst
        have e := congrArg Prod.snd hij
        change k - i.2 = k - j.2 at e
        omega
      have hb : (rosenTriangle h).image f ⊆ rosenPairs k \ rosenPairs (k-h) := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        obtain ⟨ho, ht⟩ := rosenTriangle_mem.mp hp
        have hu := ih p.2 ht (by omega) (by omega)
        have hi := (rosen_upper p.1).trans (card_le_card (rosenTriangle_mono ho))
        apply Finset.mem_sdiff.mpr
        refine ⟨rosenPairs_mem.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · dsimp [f]; omega
        · dsimp [f]; omega
        · dsimp [f]; omega
        · dsimp [f]; omega
        · intro hp'
          have hp'' := (rosenPairs_mem.mp hp').2.1
          dsimp [f] at hp''
          omega
      have hc := card_le_card hb
      rw [hf, card_sdiff_of_subset (rosenPairs_mono (Nat.sub_le k h)), rosenPairs_card,
        rosenPairs_card] at hc
      have ha := OMA.R_oeis_a390642_R1.greedy_invariants.1.monotone (Nat.sub_le k h)
      omega

  have rosen_superadd (i j : ℕ) : a i + a j ≤ a (i + j) := by
    suffices hw : ∀ u v : ℕ, u ≤ v → a u + a v ≤ a (u + v) by
      rcases le_total i j with h | h
      · exact hw i j h
      · simpa only [add_comm] using hw j i h
    intro u v huv
    have hi := rosen_inc_card (u + v) u (by omega) (by omega)
    have hu := rosen_upper u
    rw [show u + v - u = v by omega] at hi
    omega

  have rosen_lower (n : ℕ) : n^2 ≤ 4 * a n := by
    let r := (n + 1) / 2
    let rect := range r ×ˢ range r
    -- Reflect the entries below the diagonal to pairs with second index greater than `r`.
    let f (p : ℕ × ℕ) : ℕ × ℕ :=
      if p.1 ≤ p.2 then (p.1, p.2 + 1) else (p.2, n + 1 - p.1)
    have hr : n ≤ 2*r ∧ 2*r ≤ n + 1 := by dsimp [r]; omega
    have hf : (rect.image f).card = r*r := by
      rw [card_image_of_injOn, card_product, card_range]
      intro i hi j hj hij
      obtain ⟨hi₁, hi₂⟩ := mem_product.mp hi
      obtain ⟨hj₁, hj₂⟩ := mem_product.mp hj
      simp only [mem_range] at hi₁ hi₂ hj₁ hj₂
      have h₁ := congrArg Prod.fst hij
      have h₂ := congrArg Prod.snd hij
      by_cases hi' : i.1 ≤ i.2 <;> by_cases hj' : j.1 ≤ j.2 <;>
        simp only [f, hi', hj', if_true, if_false] at h₁ h₂
      · exact Prod.ext h₁ (by omega)
      · omega
      · omega
      · exact Prod.ext (by omega) h₁
    have hs : rect.image f ⊆ rosenPairs n := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      obtain ⟨hq₁, hq₂⟩ := mem_product.mp hq
      simp only [mem_range] at hq₁ hq₂
      have hb : (f q).1 + (f q).2 ≤ n := by
        by_cases h : q.1 ≤ q.2 <;> simp only [f, h, if_true, if_false] <;> omega
      have hsort : (f q).1 ≤ (f q).2 := by
        by_cases h : q.1 ≤ q.2 <;> simp only [f, h, if_true, if_false] <;> omega
      have hpos : 0 < (f q).2 := by
        by_cases h : q.1 ≤ q.2 <;> simp only [f, h, if_true, if_false] <;> omega
      exact rosenPairs_mem.mpr ⟨hsort, by omega, hpos,
        (rosen_superadd _ _).trans (OMA.R_oeis_a390642_R1.greedy_invariants.1.monotone hb)⟩
    have hc := card_le_card hs
    rw [hf, rosenPairs_card] at hc
    have sq : n*n ≤ (2*r)*(2*r) := Nat.mul_le_mul hr.1 hr.1
    nlinarith

  refine ⟨rosen_lower n, ?_⟩
  have hu := rosen_upper n
  have ht := rosenTriangle_card n
  cases n with
  | zero => exact Nat.zero_le _
  | succ m => nlinarith

/-- Products of powers of two and three admit two distinct values
as close in ratio as any prescribed factor `(K + 1) / K`. -/
private theorem close_powers (K : ℕ) (hK : 0 < K) :
    ∃ i j k l : ℕ, 2^i * 3^j < 2^k * 3^l ∧
      K * (2^k * 3^l) ≤ (K+1) * (2^i * 3^j) := by
  let e (i : ℕ) := Nat.log 3 (2^i)
  let b (i : ℕ) : ℕ := 3 ^ e i
  let bin (i : ℕ) := K * 2^i / b i
  have hpos (i : ℕ) : 0 < b i := by dsimp [b]; positivity
  have hle (i : ℕ) : b i ≤ 2^i :=
    Nat.pow_log_le_self 3 (by positivity)
  have hup (i : ℕ) : 2^i < 3 * b i := by
    simpa only [e, b, Nat.succ_eq_add_one, pow_succ, Nat.mul_comm] using
      Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^i)
  have hm : Set.MapsTo bin (range (3*K+1) : Set ℕ) (range (3*K) : Set ℕ) := by
    intro i _
    change bin i ∈ range (3*K)
    rw [mem_range]
    apply (Nat.div_lt_iff_lt_mul (hpos i)).mpr
    calc
      K * 2^i < K * (3 * b i) := Nat.mul_lt_mul_of_pos_left (hup i) hK
      _ = (3*K) * b i := by ring
  have hc : (range (3*K)).card < (range (3*K+1)).card := by simp
  obtain ⟨u, _, v, _, huv, hbin⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  obtain ⟨i, k, hik, he⟩ : ∃ i k : ℕ, i < k ∧ bin i = bin k := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, hbin⟩
    · exact ⟨v, u, h, hbin.symm⟩
  have hcompare {u v : ℕ} (hs : bin u = bin v) :
      K * (2^v * b u) ≤ (K+1) * (2^u * b v) := by
    have hl : bin u * b u ≤ K * 2^u := Nat.div_mul_le_self _ _
    have hh : K * 2^v < (bin v + 1) * b v :=
      (Nat.div_lt_iff_lt_mul (hpos v)).mp (Nat.lt_succ_self (bin v))
    calc
      K * (2^v * b u) = (K * 2^v) * b u := by ring
      _ ≤ ((bin v + 1) * b v) * b u := Nat.mul_le_mul_right _ hh.le
      _ = (bin u * b u) * b v + b u * b v := by rw [← hs]; ring
      _ ≤ (K * 2^u) * b v + 2^u * b v :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul_right _ (hle u))
      _ = (K+1) * (2^u * b v) := by ring
  have hne : 2^i * b k ≠ 2^k * b i := by
    intro hx
    have hpower : (2:ℕ)^k = 2^i * 2^(k-i) := by
      rw [← pow_add, Nat.add_sub_of_le hik.le]
    have hcancel : b k = 2^(k-i) * b i := by
      rw [hpower, Nat.mul_assoc] at hx
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hx
    have hEven : b k = 2 * (2^(k-i-1)*b i) := by
      have hs : (2:ℕ)^(k-i) = 2^(1 + (k-i-1)) :=
        congrArg (fun t : ℕ => (2:ℕ)^t) (by omega)
      rw [hcancel, hs, pow_add, pow_one, Nat.mul_assoc]
    have hOdd : b k % 2 = 1 := by
      dsimp [b]
      rw [Nat.pow_mod]
      norm_num
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, e k, k, e i, h, hcompare he⟩
  · exact ⟨k, e i, i, e k, h, hcompare he.symm⟩

/-- A finite grid of products of powers of two and three. Its first point is
small compared to the last, and adjacent points are close in ratio. -/
private theorem power_grid (K A B : ℕ) (hK : 0 < K) (hA : 0 < A) (hlt : A < B)
    (hab : K * B ≤ (K+1)*A)
    (ha : ∃ i j : ℕ, A = 2^i * 3^j) (hb : ∃ i j : ℕ, B = 2^i * 3^j) :
    ∃ (M : ℕ) (g : ℕ → ℕ), 0 < g M ∧
      (∀ s, s ≤ M → ∃ i j : ℕ, g s = 2^i * 3^j) ∧
      ∀ n i : ℕ, i < g M * n → ∃ s, s ≤ M ∧ i ≤ g s * n ∧
        (K * (g s * n) ≤ g M * n ∨ K * (g s * n) ≤ (K+1) * i) := by
  let M := A*K
  let g (s : ℕ) := A^(M-s) * B^s
  have hg0 : g 0 = A^M := by simp [g]
  have hgM : g M = B^M := by simp [g]
  have hgrow (t : ℕ) : (A+t)*A^t ≤ A*B^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep : (A+(t+1))*A ≤ (A+t)*B := calc
        (A+(t+1))*A ≤ (A+t)*(A+1) := by nlinarith
        _ ≤ (A+t)*B := Nat.mul_le_mul_left _ (by omega)
      calc
        (A+(t+1))*A^(t+1) = ((A+(t+1))*A)*A^t := by rw [pow_succ]; ac_rfl
        _ ≤ ((A+t)*B)*A^t := Nat.mul_le_mul_right _ hstep
        _ = ((A+t)*A^t)*B := by ac_rfl
        _ ≤ (A*B^t)*B := Nat.mul_le_mul_right _ ih
        _ = A*B^(t+1) := by rw [pow_succ]; ac_rfl
  have hspan : K*g 0 ≤ g M := by
    rw [hg0, hgM]
    apply Nat.le_of_mul_le_mul_left ?_ hA
    calc
      A*(K*A^M) = M*A^M := by dsimp [M]; ac_rfl
      _ ≤ (A+M)*A^M := Nat.mul_le_mul_right _ (by omega)
      _ ≤ A*B^M := hgrow M
  have hadj (s : ℕ) (hs : s < M) : K*g (s+1) ≤ (K+1)*g s := by
    have hdiff : M-s = (M-(s+1))+1 := by omega
    calc
      K*g (s+1) = (A^(M-(s+1))*B^s)*(K*B) := by simp only [g, pow_succ B s]; ac_rfl
      _ ≤ (A^(M-(s+1))*B^s)*((K+1)*A) := Nat.mul_le_mul_left _ hab
      _ = (K+1)*g s := by simp only [g, hdiff, pow_succ A (M-(s+1))]; ac_rfl
  refine ⟨M, g, ?_, ?_, ?_⟩
  · rw [hgM]
    exact Nat.zero_lt_one.trans (Nat.one_lt_pow (Nat.mul_pos hA hK).ne' (by omega))
  · intro s _
    obtain ⟨i, j, ea⟩ := ha
    obtain ⟨k, l, eb⟩ := hb
    refine ⟨i*(M-s)+k*s, j*(M-s)+l*s, ?_⟩
    simp only [g, ea, eb, mul_pow, ← pow_mul, pow_add]
    ac_rfl
  · intro n i hi
    have hex : ∃ s, s ≤ M ∧ i ≤ g s*n := ⟨M, le_rfl, hi.le⟩
    let s := Nat.find hex
    have hmin : s ≤ M ∧ i ≤ g s*n := Nat.find_spec hex
    refine ⟨s, hmin.1, hmin.2, ?_⟩
    by_cases hzero : s = 0
    · left
      rw [hzero, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right n hspan
    · right
      have hprev : g (s-1)*n < i := by
        apply lt_of_not_ge
        intro hc
        have hlt' : s-1 < Nat.find hex := by change s-1 < s; omega
        exact (Nat.find_min hex hlt') ⟨by omega, hc⟩
      have hstep := hadj (s-1) (by omega)
      rw [show s-1+1 = s by omega] at hstep
      calc
        K*(g s*n) = (K*g s)*n := by ac_rfl
        _ ≤ ((K+1)*g (s-1))*n := Nat.mul_le_mul_right _ hstep
        _ = (K+1)*(g (s-1)*n) := by ac_rfl
        _ ≤ (K+1)*i := Nat.mul_le_mul_left _ hprev.le

/-- Choose a lower limit by the order property. -/
private lemma lower_limit (u : ℕ → ℝ)
    (hb : ∀ n, 1 ≤ n → 1/4 ≤ u n ∧ u n ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, c - ε ≤ u n) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, u n ≤ c + ε) := by
  let S := {y : ℝ | ∀ᶠ n : ℕ in atTop, y ≤ u n}
  have h1 : (1:ℝ)/4 ∈ S := by
    exact (eventually_ge_atTop 1).mono fun n hn => (hb n hn).1
  have upper : ∀ y ∈ S, y ≤ 1 := by
    intro y hy
    change ∀ᶠ n : ℕ in atTop, y ≤ u n at hy
    obtain ⟨n,hn,hb'⟩ := (hy.and (eventually_ge_atTop 1)).exists
    exact hn.trans (hb n hb').2
  have hS : BddAbove S := ⟨1, fun y hy => upper y hy⟩
  have hn : S.Nonempty := ⟨_,h1⟩
  refine ⟨sSup S, lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (le_csSup hS h1),
    csSup_le hn upper, ?_, ?_⟩
  · intro ε he
    obtain ⟨x,hx,hlt⟩ := exists_lt_of_lt_csSup hn (sub_lt_self _ he)
    change ∀ᶠ n : ℕ in atTop, x ≤ u n at hx
    exact hx.mono fun n h => hlt.le.trans h
  · intro ε he
    by_contra contrary
    have hh : sSup S + ε ∈ S := by
      change ∀ᶠ n : ℕ in atTop, sSup S + ε ≤ u n
      by_contra h
      exact contrary ((not_eventually.mp h).mono fun n hn => (lt_of_not_ge hn).le)
    exact (not_lt.mpr (le_csSup hS hh)) (lt_add_of_pos_right _ he)

/-- Return to the same lower level on a finite collection of
multiplicative scales. No bound on their number is needed. -/
private lemma joint_low (u : ℕ → ℝ) (c : ℝ)
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, c - ε ≤ u n)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, u n ≤ c + ε)
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      (∀ j, n ≤ j → j ≤ 2*n → u n ≤ u j + δ) → u (2*n) ≤ u n + ε)
    (h3 : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      (∀ j, n ≤ j → j ≤ 3*n → u n ≤ u j + δ) → u (3*n) ≤ u n + ε)
    (g : ℕ → ℕ) (M : ℕ) (hg : ∀ s, s ≤ M → ∃ i j : ℕ, g s = 2^i * 3^j)
    {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, ∀ s ≤ M, u (g s * n) ≤ c + ε := by
  let Good (d : ℕ) := 0 < d ∧ ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, u n ≤ c + δ → u (d*n) ≤ c + r
  have basic (d : ℕ) (hd : 0 < d)
      (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
        (∀ j, n ≤ j → j ≤ d*n → u n ≤ u j + δ) → u (d*n) ≤ u n + ε) :
      Good d := by
    refine ⟨hd, ?_⟩
    intro r hr
    obtain ⟨δ,hδ,hstep⟩ := h (r/2) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlow (δ/2) (by positivity))
    refine ⟨min (δ/2) (r/2), by positivity, ?_⟩
    filter_upwards [hstep, eventually_ge_atTop N] with n hn hn' hu
    have hu' := le_trans hu (add_le_add_right (min_le_left _ _) c)
    have he' := le_trans hu (add_le_add_right (min_le_right _ _) c)
    have htest : ∀ j, n ≤ j → j ≤ d*n → u n ≤ u j + δ := by
      intro j hj _
      have := hN j (hn'.trans hj)
      linarith
    exact (hn htest).trans (by linarith)
  have mulGood {a b : ℕ} (ha : Good a) (hb : Good b) : Good (a*b) := by
    refine ⟨Nat.mul_pos ha.1 hb.1,?_⟩
    intro r hr
    obtain ⟨δ,hδ,hx⟩ := ha.2 r hr
    obtain ⟨η,hη,hy⟩ := hb.2 δ hδ
    obtain ⟨N,hN⟩ := eventually_atTop.mp hx
    refine ⟨η,hη,?_⟩
    filter_upwards [hy, eventually_ge_atTop N] with n hn hn' hu
    rw [Nat.mul_assoc]
    exact hN (b*n) (hn'.trans (Nat.le_mul_of_pos_left n hb.1)) (hn hu)
  have powerGood {d : ℕ} (hd : Good d) (i : ℕ) : Good (d^i) := by
    induction i with
    | zero =>
      rw [pow_zero]
      refine ⟨by decide, fun r hr => ⟨r,hr,?_⟩⟩
      exact Eventually.of_forall fun n hn => by simpa using hn
    | succ i ih => rw [pow_succ]; exact mulGood ih hd
  have hg' (s : ℕ) (hs : s ≤ M) : Good (g s) := by
    obtain ⟨i,j,eq⟩ := hg s hs
    rw [eq]
    exact mulGood (powerGood (basic 2 (by decide) h2) i)
      (powerGood (basic 3 (by decide) h3) j)
  have common (t : ℕ) (ht : t ≤ M) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, u n ≤ c + δ →
        ∀ s ≤ t, u (g s*n) ≤ c + ε := by
    induction t with
    | zero =>
      obtain ⟨δ,hδ,h⟩ := (hg' 0 ht).2 ε he
      refine ⟨δ,hδ,?_⟩
      filter_upwards [h] with n hn hu s hs
      exact (Nat.eq_zero_of_le_zero hs).symm ▸ hn hu
    | succ t ih =>
      obtain ⟨δ,hδ,h⟩ := ih (by omega)
      obtain ⟨η,hη,h'⟩ := (hg' (t+1) ht).2 ε he
      refine ⟨min δ η, by positivity, ?_⟩
      filter_upwards [h,h'] with n hn hn' hu s hs
      rcases Nat.eq_or_lt_of_le hs with rfl|hlt
      · exact hn' (hu.trans (add_le_add_right (min_le_right _ _) _))
      · exact hn (hu.trans (add_le_add_right (min_le_left _ _) _)) s (by omega)
  obtain ⟨δ,hδ,h⟩ := common M le_rfl
  exact ((hfreq δ hδ).and_eventually h).mono fun _ hn => hn.2 hn.1

private lemma grid_error {c ε η N i x K : ℝ}
    (hc : c ≤ 1) (he : 0 < ε) (ht' : η ≤ 1) (htt : η ≤ ε/2)
    (hk : 1 ≤ K) (hk' : 12 ≤ K*ε)
    (hi : 0 ≤ i) (hN : i ≤ N) (hx : i ≤ x) (hgap : K*(x-i) ≤ N) :
    (c+η)*x^2 - c*i^2 ≤ ε*N^2 := by
  have hk0 : 0 < K := lt_of_lt_of_le zero_lt_one hk
  have hN0 := hi.trans hN
  have hx' : x + i ≤ 3*N := by nlinarith [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hx)]
  have hs : x^2 - i^2 ≤ ε/4 * N^2 := by
    apply le_of_mul_le_mul_left _ hk0
    calc
      _ = K*(x-i)*(x+i) := by ring
      _ ≤ N*(3*N) := mul_le_mul hgap hx' (by linarith) hN0
      _ ≤ K*(ε/4*N^2) := by nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg N)]
  have sqi := pow_le_pow_left₀ hi hN 2
  have sqx := pow_le_pow_left₀ hi hx 2
  have h1 := mul_le_mul (show c+η ≤ 2 by linarith) hs (sub_nonneg.mpr sqx) (by norm_num)
  have h2 := mul_le_mul htt sqi (sq_nonneg _) (by positivity)
  linarith

/-- Test the right endpoint of a doubling interval. -/
def H1 : Prop :=
  let u := fun n : ℕ => (a n : ℝ) / (n : ℝ)^2
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    (∀ j, n ≤ j → j ≤ 2*n → u n ≤ u j + δ) → u (2*n) ≤ u n + ε

/-- Test the right endpoint of a tripling interval. -/
def H2 : Prop :=
  let u := fun n : ℕ => (a n : ℝ) / (n : ℝ)^2
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    (∀ j, n ≤ j → j ≤ 3*n → u n ≤ u j + δ) → u (3*n) ≤ u n + ε

theorem main : H1 → H2 → OMA.R_oeis_a390642_R1_H1_R1_H2_R1.H1 := by
  intro h2 h3
  let u := fun n : ℕ => (a n : ℝ) / (n : ℝ)^2
  have real_bounds (n : ℕ) (hn : 1 ≤ n) : 1/4 ≤ u n ∧ u n ≤ 1 := by
    obtain ⟨hl,hu⟩ := rosen_bounds n
    have hl' : (n : ℝ)^2 ≤ 4 * (a n : ℝ) := by exact_mod_cast hl
    have hu' : (a n : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hu
    have hp : 0 < (n : ℝ)^2 := by positivity
    exact ⟨(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (by linarith)⟩
  obtain ⟨c,hc,hc',hlow,hfreq⟩ := lower_limit u real_bounds
  refine ⟨c,hc,?_,?_⟩
  · intro ε he
    filter_upwards [hlow ε he, eventually_ge_atTop 1] with n hn hn'
    exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp hn
  intro ε he
  let η : ℝ := min 1 (ε/2)
  have ht : 0 < η := by dsimp [η]; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (12/ε)
  have hk : 0 < K := by
    have hpos : (0:ℝ) < K := lt_trans (by positivity) hK
    exact_mod_cast hpos
  have hk' : (12:ℝ) ≤ K*ε := ((div_lt_iff₀ he).mp hK).le
  obtain ⟨u₁,v₁,u₂,v₂,hlt,hclose⟩ := close_powers K hk
  obtain ⟨M,g,hend,hpow,hcover⟩ :=
    power_grid K (2^u₁ * 3^v₁) (2^u₂ * 3^v₂) hk (by positivity) hlt hclose
      ⟨u₁,v₁,rfl⟩ ⟨u₂,v₂,rfl⟩
  have hgood := joint_low u c hlow hfreq h2 h3 g M hpow ht
  apply frequently_atTop.mpr
  intro T
  obtain ⟨n,hT,hn⟩ := frequently_atTop.mp hgood (max T 1)
  let N := g M * n
  have hn1 : 1 ≤ n := by omega
  refine ⟨N, (le_trans (by omega : T ≤ n) (Nat.le_mul_of_pos_left n hend)), ?_⟩
  -- Use the next grid point x. At the first point K*x ≤ N. Elsewhere
  -- K*x ≤ (K+1)*i. Either case gives K*(x-i) ≤ N.
  have upper (i : ℕ) (hi : i ∈ range N) :
      (a i : ℝ) - c*(i:ℝ)^2 ≤ ε*(N:ℝ)^2 := by
    have hiN := mem_range.mp hi
    obtain ⟨s,hs,hix,hnear⟩ := hcover n i hiN
    let x := g s * n
    have hx : 0 < x := by
      obtain ⟨j,k,hg⟩ := hpow s hs
      unfold x
      rw [hg]
      positivity
    have hgap : (K:ℝ)*((x:ℝ)-i) ≤ N := by
      have hki : K*x ≤ N + K*i := by
        change K*x ≤ N ∨ K*x ≤ (K+1)*i at hnear
        rw [Nat.add_mul, Nat.one_mul] at hnear
        omega
      have hki' : (K:ℝ)*x ≤ N + (K:ℝ)*i := by exact_mod_cast hki
      linarith
    have hx' : (a x:ℝ) ≤ (c+η)*(x:ℝ)^2 :=
      (div_le_iff₀ (by positivity : 0 < (x:ℝ)^2)).mp (hn s hs)
    have ha := OMA.R_oeis_a390642_R1.greedy_invariants.1.monotone hix
    have hai : (a i:ℝ) ≤ a x := by exact_mod_cast ha
    have err := grid_error hc' he (min_le_left _ _) (min_le_right _ _)
      (by exact_mod_cast (show 1 ≤ K from hk)) hk' (Nat.cast_nonneg i)
      (by exact_mod_cast hiN.le : (i:ℝ) ≤ N) (by exact_mod_cast hix : (i:ℝ) ≤ x) hgap
    linarith [hai.trans hx']
  calc
    _ ≤ ∑ _ ∈ range N, ε*(N:ℝ)^2 := sum_le_sum upper
    _ = ε*(N:ℝ)^3 := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end OMA.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1
