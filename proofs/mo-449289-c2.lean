import OMAStatements.S_mo_449289_c2
namespace OMA.P_mo_449289_c2

def F (x : ℕ) : ℕ := (x ^ 2 + x + 4) / 2

lemma F_two (x : ℕ) : 2 * F x = x ^ 2 + x + 4 := by
  have h : 2 ∣ x ^ 2 + x + 4 := by
    have := Nat.even_mul_succ_self x
    obtain ⟨r, hr⟩ := this
    exact ⟨r + 2, by nlinarith⟩
  unfold F
  omega

lemma F_add (x d : ℕ) : F x + d * (x + 1) ≤ F (x + d) := by
  have h1 := F_two x
  have h2 := F_two (x + d)
  have : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
  nlinarith

lemma F_succ (x : ℕ) : F (x + 1) = F x + x + 1 := by
  have h1 := F_two x
  have h2 := F_two (x + 1)
  nlinarith

lemma F_mono : StrictMono F := strictMono_nat_of_lt_succ (fun n => by rw [F_succ]; omega)

lemma F_gt (x : ℕ) : x + 1 < F x := by
  induction x with
  | zero => decide
  | succ n ih => rw [F_succ]; rcases n with _ | n
                 · decide
                 · omega

lemma F_ge (x : ℕ) (hx : 3 ≤ x) : x + 5 ≤ F x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
  have := F_add 3 d
  have h3 : F 3 = 8 := by decide
  omega

/-- If `a + d ≤ b` then `F a + d ≤ F b`, with room `a`. -/
lemma F_le (a b d : ℕ) (h : a + d ≤ b) : F a + d * (a + 1) ≤ F b :=
  (F_add a d).trans (F_mono.monotone h)

def idx (k : ℕ) : ℕ := Nat.findGreatest (fun n => F n ≤ k) k

lemma idx_lt (k : ℕ) (hk : 0 < k) : idx k < k := by
  by_contra h
  have h0 : idx k ≠ 0 := by omega
  have : F (idx k) ≤ k := Nat.findGreatest_of_ne_zero (P := fun n => F n ≤ k) (n := k) (m := idx k) rfl h0
  have h2 := F_gt (idx k)
  omega

lemma idx_eq (n k : ℕ) (h1 : F n ≤ k) (h2 : k < F (n + 1)) : idx k = n := by
  have hg := F_gt n
  apply le_antisymm
  · by_contra h
    have h0 : idx k ≠ 0 := by omega
    have : F (idx k) ≤ k := Nat.findGreatest_of_ne_zero (P := fun n => F n ≤ k) (n := k) (m := idx k) rfl h0
    have h3 := F_mono.monotone (show n + 1 ≤ idx k by omega)
    omega
  · exact Nat.le_findGreatest (by omega) h1

lemma idx_spec (k : ℕ) (hk : 2 ≤ k) : F (idx k) ≤ k ∧ k < F (idx k + 1) := by
  constructor
  · exact Nat.findGreatest_spec (P := fun n => F n ≤ k) (m := 0) (Nat.zero_le _)
      (by simpa using (show F 0 ≤ k from hk))
  · by_contra h
    have h2 := F_gt (idx k + 1)
    have := Nat.le_findGreatest (P := fun n => F n ≤ k) (n := k) (m := idx k + 1) (by omega)
      (by omega)
    change idx k + 1 ≤ idx k at this
    omega

def G (M : ℕ) (A0 B0 c c' : ℕ → ℕ) (k : ℕ) : ℕ × ℕ :=
  if _h : k ≤ M then (A0 k, B0 k)
  else if F (idx k) = k then
    (F (G M A0 B0 c c' (idx k)).1, F (G M A0 B0 c c' (idx k)).2)
  else
    (max (F k + 2) (F (G M A0 B0 c c' (idx k)).2 + (k - F (idx k))) + c k,
     max (F k + 2) (F (G M A0 B0 c c' (idx k)).2 + (k - F (idx k))) + c' k)
termination_by k
decreasing_by all_goals exact idx_lt k (by omega)

structure Base (N : ℕ) (A0 B0 c c' : ℕ → ℕ) : Prop where
  le : ∀ k, 1 ≤ k → k ≤ F N → A0 k ≤ B0 k
  lo : ∀ k, 1 ≤ k → k ≤ F N → F k + 2 ≤ A0 k
  up : ∀ k, 1 ≤ k → k ≤ F N → B0 k + 2 ≤ F (F k)
  lt : ∀ k, 1 ≤ k → k + 1 ≤ F N → B0 k < A0 (k + 1)
  coA : ∀ n, 1 ≤ n → n ≤ N → A0 (F n) = F (A0 n)
  coB : ∀ n, 1 ≤ n → n ≤ N → B0 (F n) = F (B0 n)
  cc : ∀ k, c k ≤ c' k
  c1 : ∀ k, c' k ≤ 1
  cs : ∀ n i, 1 ≤ i → i + 1 ≤ n → c' (F n + i) ≤ c (F n + i + 1)

section
variable {N : ℕ} {A0 B0 c c' : ℕ → ℕ}

lemma G_base (k : ℕ) (hk : k ≤ F N) : G (F N) A0 B0 c c' k = (A0 k, B0 k) := by
  rw [G, dif_pos hk]

lemma G_val (H : Base N A0 B0 c c') (n : ℕ) (hn : 1 ≤ n) :
    G (F N) A0 B0 c c' (F n) =
      (F (G (F N) A0 B0 c c' n).1, F (G (F N) A0 B0 c c' n).2) := by
  by_cases h : n ≤ N
  · have h1 := F_mono.monotone h
    have h2 := F_gt n
    rw [G_base _ h1, G_base n (by omega), H.coA n hn h, H.coB n hn h]
  · have h1 := F_mono (show N < n by omega)
    have h2 : idx (F n) = n := idx_eq n _ le_rfl (F_mono (Nat.lt_succ_self n))
    rw [G, dif_neg (by omega), if_pos (by rw [h2]), h2]

lemma G_int (n i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (hN : N ≤ n) :
    G (F N) A0 B0 c c' (F n + i) =
      (max (F (F n + i) + 2) (F (G (F N) A0 B0 c c' n).2 + i) + c (F n + i),
       max (F (F n + i) + 2) (F (G (F N) A0 B0 c c' n).2 + i) + c' (F n + i)) := by
  have h1 := F_mono.monotone hN
  have h2 : idx (F n + i) = n := idx_eq n _ (by omega) (by rw [F_succ]; omega)
  rw [G, dif_neg (by omega), h2, if_neg (by omega), Nat.add_sub_cancel_left]

lemma inv (H : Base N A0 B0 c c') (k : ℕ) (hk : 1 ≤ k) :
    (G (F N) A0 B0 c c' k).1 ≤ (G (F N) A0 B0 c c' k).2 ∧
    F k + 2 ≤ (G (F N) A0 B0 c c' k).1 ∧
    (G (F N) A0 B0 c c' k).2 + 2 ≤ F (F k) ∧
    (2 ≤ k → (G (F N) A0 B0 c c' (k - 1)).2 < (G (F N) A0 B0 c c' k).1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  by_cases hkN : k ≤ F N
  · rw [G_base k hkN]
    refine ⟨H.le k hk hkN, H.lo k hk hkN, H.up k hk hkN, fun h2 => ?_⟩
    rw [G_base (k - 1) (by omega)]
    have := H.lt (k - 1) (by omega) (by omega)
    rwa [show k - 1 + 1 = k by omega] at this
  have hF0 : 2 ≤ F N := by have := F_mono.monotone (Nat.zero_le N); exact this
  obtain ⟨s1, s2⟩ := idx_spec k (by omega)
  obtain ⟨n, hn⟩ : ∃ n, n = idx k := ⟨_, rfl⟩
  rw [← hn] at s1 s2
  have hNn : N ≤ n := by
    by_contra h
    have := F_mono.monotone (show n + 1 ≤ N by omega)
    omega
  have hn1 : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    rw [h0] at s2
    have : F (0 + 1) = 3 := by decide
    have h00 : N = 0 := by omega
    rw [h00] at hF0 hkN
    have : F 0 = 2 := by decide
    omega
  have hgn := F_gt n
  obtain ⟨i1, i2, i3, i4⟩ := ih n (by omega) hn1
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le s1
  rw [F_succ] at s2
  have hin : i ≤ n := by omega
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · -- value of F
    subst h0
    rw [add_zero] at hi
    rw [hi, G_val H n hn1]
    simp only
    have e1 := F_le _ _ 2 i2
    have e2 := F_le _ _ 2 i3
    refine ⟨F_mono.monotone i1, by omega, by omega, fun _ => ?_⟩
    have hNn' : N < n := by
      clear hn
      rcases Nat.lt_or_ge N n with h | h
      · exact h
      · have := F_mono.monotone h; omega
    clear hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have i4' := i4
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have hN0 : N = 0 := by omega
      subst hN0
      have u := H.up 2 (by norm_num) (by decide)
      have e : F (0 + 1) - 1 = 2 := by decide
      rw [e, G_base 2 (by decide)]
      have q : F (F 2) = 17 := by decide
      have q1 : F (0 + 1) = 3 := by decide
      have q2 : F 5 = 17 := by decide
      have := F_mono.monotone (show 5 ≤ (G (F 0) A0 B0 c c' (0 + 1)).1 by omega)
      simp only
      omega
    · have i4 := i4 (by omega)
      rw [Nat.add_sub_cancel] at i4
      have e : F (m + 1) - 1 = F m + m := by rw [F_succ]; omega
      obtain ⟨j1, j2, j3, -⟩ := ih m (by omega) hm
      rw [e, G_int m m hm le_rfl (by omega)]
      simp only
      have c1 := H.c1 (F m + m)
      have t1 := F_le _ _ 1 i4
      have t2 := F_le (F m + m) (G (F N) A0 B0 c c' (m + 1)).1 3 (by omega)
      have := F_gt m
      have : max (F (F m + m) + 2) (F (G (F N) A0 B0 c c' m).2 + m) + 1
          < F (G (F N) A0 B0 c c' (m + 1)).1 := by
        rw [← lt_tsub_iff_right, max_lt_iff]
        constructor <;> omega
      omega
  · rw [hi, G_int n i hpos hin hNn]
    simp only
    have c0 := H.cc (F n + i)
    have c1 := H.c1 (F n + i)
    refine ⟨by omega, ?_, ?_, fun _ => ?_⟩
    · have := le_max_left (F (F n + i) + 2) (F (G (F N) A0 B0 c c' n).2 + i)
      omega
    · have r1 := F_ge (F (F n + i)) (by have := F_gt (F n + i); omega)
      have r2 := F_le (F n) (F n + i) i le_rfl
      have r3 : i ≤ i * (F n + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have r4 := F_le (G (F N) A0 B0 c c' n).2 (F (F n + i)) (i + 2) (by omega)
      have r5 : (i + 2) * 2 ≤ (i + 2) * ((G (F N) A0 B0 c c' n).2 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have : max (F (F n + i) + 2) (F (G (F N) A0 B0 c c' n).2 + i) ≤ F (F (F n + i)) - 3 := by
        rw [max_le_iff]
        constructor <;> omega
      omega
    · rcases Nat.lt_or_ge 1 i with h1 | h1
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have e : F n + (j + 1) - 1 = F n + j := by omega
        rw [e, G_int n j (by omega) (by omega) hNn]
        simp only
        have q := H.cs n j (by omega) (by omega)
        have q1 := F_mono (show F n + j < F n + (j + 1) by omega)
        rw [show F n + j + 1 = F n + (j + 1) by omega] at q
        have : max (F (F n + j) + 2) (F (G (F N) A0 B0 c c' n).2 + j)
            < max (F (F n + (j + 1)) + 2) (F (G (F N) A0 B0 c c' n).2 + (j + 1)) :=
          max_lt_max (by omega) (by omega)
        omega
      · have : i = 1 := by omega
        subst this
        rw [Nat.add_sub_cancel, G_val H n hn1]
        simp only
        have := le_max_right (F (F n + 1) + 2) (F (G (F N) A0 B0 c c' n).2 + 1)
        omega
end

open OMA.S_mo_449289_c2

lemma f_coe (n : ℕ+) : ((f n : ℕ+) : ℕ) = F n := rfl

def toP (u : ℕ → ℕ) (n : ℕ+) : ℕ+ := (u n).toPNat'

lemma toP_coe (u : ℕ → ℕ) (hu : ∀ k, 1 ≤ k → F k + 2 ≤ u k) (n : ℕ+) :
    ((toP u n : ℕ+) : ℕ) = u n := by
  have := hu n n.pos
  rw [toP, Nat.toPNat'_coe, if_pos (by omega)]

lemma superl (g : ℕ+ → ℕ+) (h : ∀ n, f n + 1 < g n) :
    Filter.Tendsto (fun n : ℕ+ => ((g n : ℕ) : ℝ) / ((n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * b)
  refine ⟨M.succPNat, fun n hn => ?_⟩
  have h1 : F n + 1 < g n := by have := h n; exact_mod_cast this
  have h2 := F_two n
  have h3 : M + 1 ≤ (n : ℕ) := by have := hn; exact_mod_cast this
  have hpos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  rw [le_div_iff₀ hpos]
  have h4 : (n : ℕ) * (n : ℕ) ≤ 2 * (g n : ℕ) := by nlinarith
  have h5 : ((n : ℕ) : ℝ) * ((n : ℕ) : ℝ) ≤ 2 * ((g n : ℕ) : ℝ) := by exact_mod_cast h4
  have h6 : (M : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast h3
  nlinarith

lemma toP_sol (u : ℕ → ℕ) (h1 : ∀ k, 1 ≤ k → F k + 2 ≤ u k)
    (h2 : ∀ k, 1 ≤ k → u k + 2 ≤ F (F k)) (h3 : ∀ k, 1 ≤ k → u k < u (k + 1))
    (h4 : ∀ k, 1 ≤ k → u (F k) = F (u k)) : IsSolution (toP u) := by
  have lo : ∀ n, f n + 1 < toP u n := fun n => by
    rw [← PNat.coe_lt_coe, toP_coe u h1, PNat.add_coe, f_coe]
    have := h1 n n.pos
    simp only [PNat.one_coe]; omega
  refine ⟨superl _ lo, fun n => ?_, fun n => ?_, lo, fun n => ?_, fun n hn => ?_⟩
  · rw [← PNat.coe_lt_coe, toP_coe u h1, toP_coe u h1]
    exact h3 n n.pos
  · apply PNat.coe_injective
    rw [f_coe, toP_coe u h1, toP_coe u h1, f_coe, h4 n n.pos]
  · rw [← PNat.coe_lt_coe, PNat.add_coe, toP_coe u h1, f_coe, f_coe]
    have := h2 n n.pos
    simp only [PNat.one_coe]; omega
  · have e := congrArg PNat.val hn
    have e' : ((toP u n : ℕ+) : ℕ) = n := e
    rw [toP_coe u h1] at e'
    have := h1 n n.pos
    have := F_gt n
    omega

section
variable {N : ℕ} {A0 B0 c c' : ℕ → ℕ}

lemma sol1 (H : Base N A0 B0 c c') : IsSolution (toP fun k => (G (F N) A0 B0 c c' k).1) := by
  apply toP_sol
  · exact fun k hk => (inv H k hk).2.1
  · intro k hk
    obtain ⟨a, -, b, -⟩ := inv H k hk
    omega
  · intro k hk
    obtain ⟨a, -, -, -⟩ := inv H k hk
    obtain ⟨-, -, -, b⟩ := inv H (k + 1) (by omega)
    have := b (by omega)
    rw [Nat.add_sub_cancel] at this
    omega
  · intro k hk
    simp only [G_val H k hk]

lemma sol2 (H : Base N A0 B0 c c') : IsSolution (toP fun k => (G (F N) A0 B0 c c' k).2) := by
  apply toP_sol
  · intro k hk
    obtain ⟨a, b, -, -⟩ := inv H k hk
    omega
  · exact fun k hk => (inv H k hk).2.2.1
  · intro k hk
    obtain ⟨a, -, -, -⟩ := inv H (k + 1) (by omega)
    obtain ⟨-, -, -, b⟩ := inv H (k + 1) (by omega)
    have := b (by omega)
    rw [Nat.add_sub_cancel] at this
    omega
  · intro k hk
    simp only [G_val H k hk]

lemma coe1 (H : Base N A0 B0 c c') (n : ℕ+) :
    ((toP (fun k => (G (F N) A0 B0 c c' k).1) n : ℕ+) : ℕ) = (G (F N) A0 B0 c c' n).1 :=
  toP_coe _ (fun k hk => (inv H k hk).2.1) n

lemma coe2 (H : Base N A0 B0 c c') (n : ℕ+) :
    ((toP (fun k => (G (F N) A0 B0 c c' k).2) n : ℕ+) : ℕ) = (G (F N) A0 B0 c c' n).2 :=
  toP_coe _ (fun k hk => (inv H k hk).2.1.trans (inv H k hk).1) n
end

lemma base0 (c c' : ℕ → ℕ) (cc : ∀ k, c k ≤ c' k) (c1 : ∀ k, c' k ≤ 1)
    (cs : ∀ n i, 1 ≤ i → i + 1 ≤ n → c' (F n + i) ≤ c (F n + i + 1)) :
    Base 0 (fun k => F k + 2 + c k) (fun k => F k + 2 + c' k) c c' := by
  have e0 : F 0 = 2 := by decide
  have e1 : F 1 = 3 := by decide
  have e2 : F 2 = 5 := by decide
  have e3 : F 3 = 8 := by decide
  have e5 : F 5 = 17 := by decide
  refine ⟨fun k _ _ => ?_, fun k _ _ => ?_, fun k h1 h2 => ?_, fun k h1 h2 => ?_,
    fun n h1 h2 => ?_, fun n h1 h2 => ?_, cc, c1, cs⟩
  · have := cc k
    omega
  · omega
  · have := c1 k
    rw [e0] at h2
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · simp only [e1, e3]; omega
    · simp only [e2, e5]; omega
  · have := c1 k
    rw [e0] at h2
    obtain rfl : k = 1 := by omega
    simp only [e1, e2]; omega
  · omega
  · omega

lemma free0 (c c' : ℕ → ℕ) (k : ℕ) (h : ∀ n, 1 ≤ n → F n ≠ k) :
    ∃ T, G (F 0) (fun k => F k + 2 + c k) (fun k => F k + 2 + c' k) c c' k
      = (T + c k, T + c' k) := by
  have e0 : F 0 = 2 := by decide
  by_cases hk : k ≤ F 0
  · exact ⟨F k + 2, by rw [G_base k hk]⟩
  · obtain ⟨s1, s2⟩ := idx_spec k (by omega)
    generalize idx k = n at s1 s2
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le s1
    rw [F_succ] at s2
    have hi : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        rcases Nat.eq_zero_or_pos n with h1 | h1
        · subst h1; omega
        · exact absurd rfl (h n h1)
      · exact h0
    exact ⟨_, G_int n i hi (by omega) (Nat.zero_le n)⟩

lemma part1 : Cardinal.mk {g : ℕ+ → ℕ+ // IsSolution g} = Cardinal.continuum := by
  classical
  apply le_antisymm
  · refine (Cardinal.mk_subtype_le _).trans ?_
    simp
  · let c : Set ℕ → ℕ → ℕ := fun b k => if idx k - 1 ∈ b then 1 else 0
    have H : ∀ b, Base 0 (fun k => F k + 2 + c b k) (fun k => F k + 2 + c b k) (c b) (c b) := by
      intro b
      apply base0
      · exact fun k => le_rfl
      · intro k; simp only [c]; split_ifs <;> omega
      · intro n i h1 h2
        have a1 : idx (F n + i) = n := idx_eq n _ (by omega) (by rw [F_succ]; omega)
        have a2 : idx (F n + i + 1) = n := idx_eq n _ (by omega) (by rw [F_succ]; omega)
        simp only [c, a1, a2]; exact le_rfl
    rw [← Cardinal.mk_set_nat]
    refine Cardinal.mk_le_of_injective (f := fun b => ⟨_, sol2 (H b)⟩) ?_
    intro b d hbd
    have h0 := congrArg Subtype.val hbd
    simp only at h0
    have key : ∀ k, 1 ≤ k →
        (G (F 0) (fun k => F k + 2 + c b k) (fun k => F k + 2 + c b k) (c b) (c b) k).2 =
        (G (F 0) (fun k => F k + 2 + c d k) (fun k => F k + 2 + c d k) (c d) (c d) k).2 := by
      intro k hk
      have := congrArg PNat.val (congrFun h0 ⟨k, hk⟩)
      exact ((coe2 (H b) ⟨k, hk⟩).symm.trans this).trans (coe2 (H d) ⟨k, hk⟩)
    ext n
    have k1 := key (n + 1) (by omega)
    have k2 := key (F (n + 1) + 1) (by omega)
    rw [G_int (n + 1) 1 le_rfl (by omega) (by omega),
      G_int (n + 1) 1 le_rfl (by omega) (by omega)] at k2
    simp only at k2
    rw [k1] at k2
    have k3 := Nat.add_left_cancel k2
    have a1 : idx (F (n + 1) + 1) = n + 1 :=
      idx_eq (n + 1) _ (by omega) (by rw [F_succ (n + 1)]; omega)
    simp only [c, a1, Nat.add_sub_cancel] at k3
    by_cases x : n ∈ b <;> by_cases y : n ∈ d <;> simp [x, y] at k3 ⊢

lemma part2 : freePlaces.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ+ => f n + 1) ?_ ?_
  · intro a b h
    have h1 : f a = f b := add_right_cancel h
    have h2 : F a = F b := congrArg PNat.val h1
    exact PNat.coe_injective (F_mono.injective h2)
  · intro n k h
    have h2 : F k = F n + 1 := congrArg PNat.val h
    have hn := n.pos
    rcases Nat.lt_or_ge (n : ℕ) k with h3 | h3
    · have := F_mono.monotone (show (n : ℕ) + 1 ≤ k from h3)
      rw [F_succ] at this
      omega
    · have := F_mono.monotone h3
      omega

lemma part3 (g h : ℕ+ → ℕ+) (hg : IsSolution g) (hh : IsSolution h)
    (e : ∀ m ∈ freePlaces, g m = h m) : g = h := by
  funext m
  induction m using PNat.strongInductionOn with
  | _ m ih =>
  by_cases hm : m ∈ freePlaces
  · exact e m hm
  · simp only [freePlaces, Set.mem_ofPred_eq, not_forall, not_not] at hm
    obtain ⟨n, rfl⟩ := hm
    have : n < f n := by
      rw [← PNat.coe_lt_coe, f_coe]
      have := F_gt n
      omega
    rw [← hg.commutes, ← hh.commutes, ih n this]

lemma free_nat (m : ℕ+) (hm : m ∈ freePlaces) (n : ℕ) (hn : 1 ≤ n) : F n ≠ m := by
  intro h
  exact hm ⟨n, hn⟩ (PNat.coe_injective h)

lemma part4 (m : ℕ+) (hm : m ∈ freePlaces) : ∃ g h : ℕ+ → ℕ+, IsSolution g ∧ IsSolution h ∧
    g m ≠ h m ∧ ∀ k ∈ freePlaces, k ≠ m → g k = h k := by
  let c : ℕ → ℕ := fun k => if (m : ℕ) < k then 1 else 0
  let c' : ℕ → ℕ := fun k => if (m : ℕ) ≤ k then 1 else 0
  have H := base0 c c' (by intro k; simp only [c, c']; split_ifs <;> omega)
    (by intro k; simp only [c']; split_ifs <;> omega)
    (by intro n i _ _; simp only [c, c']; split_ifs <;> omega)
  refine ⟨_, _, sol1 H, sol2 H, ?_, ?_⟩
  · intro h
    have h1 := congrArg PNat.val h
    have h2 := ((coe1 H m).symm.trans h1).trans (coe2 H m)
    obtain ⟨T, hT⟩ := free0 c c' m (free_nat m hm)
    rw [hT] at h2
    simp [c, c'] at h2
  · intro k hk hkm
    apply PNat.coe_injective
    refine (coe1 H k).trans (Eq.trans ?_ (coe2 H k).symm)
    obtain ⟨T, hT⟩ := free0 c c' k (free_nat k hk)
    rw [hT]
    have : (k : ℕ) ≠ m := fun h => hkm (PNat.coe_injective h)
    simp only [c, c']
    split_ifs <;> omega

lemma part5 (N : ℕ+) (a : ℕ+ → ℕ+)
    (h1 : ∀ n, n < f N → a n < a (n + 1))
    (h2 : ∀ n, n ≤ N → f (a n) = a (f n))
    (h3 : ∀ n, n ≤ f N → f n + 1 < a n ∧ a n + 1 < f (f n) ∧ a n ≠ n) :
    ∃ g : ℕ+ → ℕ+, IsSolution g ∧ ∀ n, n ≤ f N → g n = a n := by
  let A : ℕ → ℕ := fun k => (a k.toPNat' : ℕ+)
  have hA : ∀ k : ℕ+, A k = a k := fun k => by simp only [A, PNat.coe_toPNat']
  have hco : ∀ n, 1 ≤ n → n ≤ (N : ℕ) → A (F n) = F (A n) := by
    intro n hn hnN
    lift n to ℕ+ using hn
    have := congrArg PNat.val (h2 n hnN)
    rw [hA, ← f_coe n, hA]
    exact this.symm
  have H : Base (N : ℕ) A A (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun _ _ _ => le_rfl, fun k hk hkN => ?_, fun k hk hkN => ?_, fun k hk hkN => ?_,
      hco, hco, fun _ => le_rfl, fun _ => Nat.zero_le _, fun _ _ _ _ => le_rfl⟩
    · lift k to ℕ+ using hk
      have := (h3 k hkN).1
      rw [← PNat.coe_lt_coe] at this
      rw [hA]
      exact this
    · lift k to ℕ+ using hk
      have := (h3 k hkN).2.1
      rw [← PNat.coe_lt_coe] at this
      rw [hA]
      exact this
    · lift k to ℕ+ using hk
      have := h1 k hkN
      rw [← PNat.coe_lt_coe] at this
      rw [hA, show (k : ℕ) + 1 = ((k + 1 : ℕ+) : ℕ) from rfl, hA]
      exact this
  refine ⟨_, sol1 H, fun n hn => ?_⟩
  apply PNat.coe_injective
  refine (coe1 H n).trans ?_
  rw [G_base (n : ℕ) hn]
  exact hA n

end OMA.P_mo_449289_c2

theorem OMA.solution : type_of% @OMA.S_mo_449289_c2.main := by
  open OMA.P_mo_449289_c2 in
  exact ⟨part1, part2, part3, part4, part5⟩
