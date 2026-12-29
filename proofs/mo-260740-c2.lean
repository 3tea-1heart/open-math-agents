import OMAStatements.S_mo_260740_c2
import Mathlib


namespace OMA.P_mo_260740_c2

def g (A Q d : ℤ) : ℤ := d * A / Q
def T (A Q l : ℤ) : ℤ := Q * (1 + g A Q l) - l * A

theorem ediv_eq {y Q x : ℤ} (h1 : Q * x ≤ y) (h2 : y < Q * x + Q) : y / Q = x := by
  have hQ : 0 < Q := by linarith
  apply le_antisymm
  · have := (Int.ediv_lt_iff_lt_mul hQ).2 (show y < (x + 1) * Q by linarith [mul_comm Q x])
    omega
  · exact (Int.le_ediv_iff_mul_le hQ).2 (by linarith [mul_comm Q x])

theorem g_spec {A Q : ℤ} (hQ : 0 < Q) (d : ℤ) :
    Q * g A Q d ≤ d * A ∧ d * A < Q * g A Q d + Q := by
  unfold g
  have h1 := Int.emod_add_mul_ediv (d * A) Q
  have h2 := Int.emod_nonneg (d * A) hQ.ne'
  have h3 := Int.emod_lt_of_pos (d * A) hQ
  constructor <;> linarith

/-- numerical data -/
structure Dat (N r e B : ℤ) (M : ℕ) : Prop where
  hN : 1 ≤ N
  hM : 1 ≤ M
  hB : (M : ℤ) < B
  he : e = 1 ∨ e = -1

variable {N r e B : ℤ} {M : ℕ}

theorem Dat.B0 (h : Dat N r e B M) : 0 < B := by have := h.hB; omega
theorem Dat.Q0 (h : Dat N r e B M) : 0 < N * B := mul_pos (by have := h.hN; omega) h.B0

theorem not_dvd (h : Dat N r e B M) {d w : ℤ} (hd : d ≠ 0) (h1 : d < B) (h2 : -B < d)
    (hw : d * (r * B + e) = N * B * w) : False := by
  have h3 : B ∣ d := by
    rcases h.he with he | he <;> subst he
    · exact ⟨N * w - d * r, by linarith⟩
    · exact ⟨d * r - N * w, by linarith⟩
  obtain ⟨c, rfl⟩ := h3
  have hB := h.B0
  have : c < 1 := by by_contra hc; push Not at hc; nlinarith
  have : -1 < c := by by_contra hc; push Not at hc; nlinarith
  have : c = 0 := by omega
  subst this; simp at hd

theorem T_range (h : Dat N r e B M) {l : ℤ} (h1 : 1 ≤ l) (h2 : l ≤ M) :
    0 < T (r * B + e) (N * B) l ∧ T (r * B + e) (N * B) l < N * B := by
  have hs := g_spec (A := r * B + e) h.Q0 l
  have hB := h.hB
  unfold T
  refine ⟨by linarith, lt_of_le_of_ne (by linarith) fun hh => ?_⟩
  exact not_dvd h (d := l) (w := g (r * B + e) (N * B) l) (by omega) (by omega) (by omega) (by linarith)

theorem T_inj (h : Dat N r e B M) {l u : ℤ} (h1 : 1 ≤ l) (h2 : l ≤ M) (h3 : 1 ≤ u) (h4 : u ≤ M)
    (hlu : T (r * B + e) (N * B) l = T (r * B + e) (N * B) u) : l = u := by
  by_contra hne
  have hB := h.hB
  unfold T at hlu
  exact not_dvd h (d := l - u) (w := g (r * B + e) (N * B) l - g (r * B + e) (N * B) u)
    (by omega) (by omega) (by omega) (by linarith)

theorem g_sub (h : Dat N r e B M) {l u : ℤ} (h1 : 1 ≤ l) (h2 : l ≤ M) (h3 : 1 ≤ u) (h4 : u ≤ M) :
    g (r * B + e) (N * B) (u - l) = g (r * B + e) (N * B) u - g (r * B + e) (N * B) l +
      (if T (r * B + e) (N * B) u ≤ T (r * B + e) (N * B) l then 0 else -1) := by
  have hl := T_range h h1 h2
  have hu := T_range h h3 h4
  have e1 : (u - l) * (r * B + e) = N * B * (g (r * B + e) (N * B) u - g (r * B + e) (N * B) l) +
    (T (r * B + e) (N * B) l - T (r * B + e) (N * B) u) := by unfold T; ring
  conv_lhs => unfold g
  apply ediv_eq <;> split_ifs <;> linarith

theorem g_neg (h : Dat N r e B M) {l : ℤ} (h1 : 1 ≤ l) (h2 : l ≤ M) :
    g (r * B + e) (N * B) (-l) = -1 - g (r * B + e) (N * B) l := by
  have hl := T_range h h1 h2
  unfold T at hl
  conv_lhs => unfold g
  apply ediv_eq <;> linarith

theorem g_zero (A Q : ℤ) : g A Q 0 = 0 := by simp [g]

/-- number of cyclic points up to `t_l` -/
def c (N r e B l : ℤ) : ℤ := N * (1 + g (r * B + e) (N * B) l) - l * r

theorem T_c (N r e B l : ℤ) : T (r * B + e) (N * B) l = B * c N r e B l - l * e := by
  unfold T c; ring

theorem c_mono (h : Dat N r e B M) {l u : ℤ} (h1 : 1 ≤ l) (h2 : l ≤ M) (h3 : 1 ≤ u) (h4 : u ≤ M)
    (hlu : T (r * B + e) (N * B) l ≤ T (r * B + e) (N * B) u) : c N r e B l ≤ c N r e B u := by
  rw [T_c, T_c] at hlu
  have hB := h.hB
  by_contra hc
  push Not at hc
  have : B * (c N r e B u + 1) ≤ B * c N r e B l := mul_le_mul_of_nonneg_left (by omega) h.B0.le
  rcases h.he with he | he <;> subst he <;> linarith

theorem c_range_pos (h : Dat N r 1 B M) {l : ℤ} (h1 : 1 ≤ l) (h2 : l ≤ M) :
    1 ≤ c N r 1 B l ∧ c N r 1 B l ≤ N := by
  have := T_range h h1 h2
  rw [T_c] at this
  have hB := h.hB
  have hB0 := h.B0
  constructor
  · by_contra hc; push Not at hc
    have : B * c N r 1 B l ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB0.le (by omega)
    linarith
  · by_contra hc; push Not at hc
    have : B * (N + 1) ≤ B * c N r 1 B l := mul_le_mul_of_nonneg_left (by omega) hB0.le
    linarith

theorem c_range_neg (h : Dat N r (-1) B M) {l : ℤ} (h1 : 1 ≤ l) (h2 : l ≤ M) :
    0 ≤ c N r (-1) B l ∧ c N r (-1) B l ≤ N - 1 := by
  have := T_range h h1 h2
  rw [T_c] at this
  have hB := h.hB
  have hB0 := h.B0
  constructor
  · by_contra hc; push Not at hc
    have : B * c N r (-1) B l ≤ B * (-1) := mul_le_mul_of_nonneg_left (by omega) hB0.le
    linarith
  · by_contra hc; push Not at hc
    have : B * N ≤ B * c N r (-1) B l := mul_le_mul_of_nonneg_left (by omega) hB0.le
    linarith

/-- number of tail points up to `t_l`, without `t_0` -/
def tau (A Q : ℤ) (M : ℕ) (l : ℤ) : ℤ :=
  ∑ x ∈ Finset.range M, if x ≠ 0 ∧ T A Q x ≤ T A Q l then 1 else 0

/-- lifted position of `t_l` -/
def X (r A Q : ℤ) (M : ℕ) (l : ℤ) : ℤ :=
  -l * r + ∑ x ∈ Finset.range M, (g A Q (x - l) - g A Q x)

theorem X_zero (r A Q : ℤ) (M : ℕ) : X r A Q M 0 = 0 := by simp [X]

theorem X_step (r A Q : ℤ) (M : ℕ) (l : ℤ) :
    X r A Q M (l - 1) = X r A Q M l + r + g A Q (M - l) - g A Q (-l) := by
  have := Finset.sum_range_sub (fun t : ℕ => g A Q ((t : ℤ) - l)) M
  simp only [Finset.sum_sub_distrib, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_sub] at this
  unfold X
  simp only [Finset.sum_sub_distrib]
  have e1 : ∀ x : ℕ, (x : ℤ) - (l - 1) = x + 1 - l := fun x => by ring
  simp only [e1]
  linarith

theorem X_eq (h : Dat N r e B M) {l : ℤ} (h1 : 1 ≤ l) (h2 : l ≤ M) :
    X r (r * B + e) (N * B) M l + (M + N) * (1 + g (r * B + e) (N * B) l) =
      c N r e B l + tau (r * B + e) (N * B) M l := by
  have key : ∀ x ∈ Finset.range M,
      g (r * B + e) (N * B) ((x : ℤ) - l) - g (r * B + e) (N * B) x =
      (if x ≠ 0 ∧ T (r * B + e) (N * B) x ≤ T (r * B + e) (N * B) l then 1 else 0) -
        (1 + g (r * B + e) (N * B) l) := by
    intro x hx
    rw [Finset.mem_range] at hx
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, zero_sub, g_neg h h1 h2, g_zero]
      simp
      ring
    · rw [g_sub h h1 h2 (by omega) (by omega)]
      by_cases hc : T (r * B + e) (N * B) x ≤ T (r * B + e) (N * B) l
      · rw [if_pos hc, if_pos ⟨h0.ne', hc⟩]; ring
      · rw [if_neg hc, if_neg (fun hh => hc hh.2)]; ring
  unfold X tau c
  rw [Finset.sum_congr rfl key]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem tau_mono (A Q : ℤ) (M : ℕ) {l u : ℤ} (h : T A Q l ≤ T A Q u) :
    tau A Q M l ≤ tau A Q M u := by
  unfold tau
  apply Finset.sum_le_sum
  intro x _
  split_ifs with h1 h2 h2 <;> omega

theorem tau_lt (A Q : ℤ) (M : ℕ) {l : ℕ} {u : ℤ} (h1 : 1 ≤ l) (h2 : l < M)
    (h : T A Q u < T A Q l) : tau A Q M u + 1 ≤ tau A Q M l := by
  rw [Int.add_one_le_iff]
  unfold tau
  apply Finset.sum_lt_sum
  · intro x _
    split_ifs with h1 h2 h2 <;> omega
  · refine ⟨l, Finset.mem_range.2 h2, ?_⟩
    rw [if_neg (by intro hh; exact absurd hh.2 (not_le.2 h)), if_pos ⟨by omega, le_refl _⟩]
    norm_num

theorem tau_range (A Q : ℤ) (l : ℤ) (hM : 1 ≤ M) : 0 ≤ tau A Q M l ∧ tau A Q M l ≤ M - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  unfold tau
  rw [Finset.sum_range_succ']
  constructor
  · apply add_nonneg
    · exact Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
    · simp
  · have : ∑ x ∈ Finset.range m, (if (x + 1 ≠ 0 ∧ T A Q ((x + 1 : ℕ) : ℤ) ≤ T A Q l) then (1:ℤ) else 0)
        ≤ ∑ x ∈ Finset.range m, (1 : ℤ) := Finset.sum_le_sum fun x _ => by split_ifs <;> norm_num
    simp at this ⊢
    linarith

theorem tau_pos (A Q : ℤ) {l : ℕ} (h1 : 1 ≤ l) (h2 : l < M) : 1 ≤ tau A Q M l := by
  unfold tau
  have := Finset.single_le_sum (f := fun x : ℕ => if x ≠ 0 ∧ T A Q x ≤ T A Q l then (1:ℤ) else 0)
    (fun x _ => by split_ifs <;> norm_num) (Finset.mem_range.2 h2)
  simpa [show l ≠ 0 by omega] using this

end OMA.P_mo_260740_c2

namespace OMA.P_mo_260740_c2
open OMA.S_mo_260740_c2

section dyn
variable {n a i : ℕ}

def f (n a i : ℕ) (x : ZMod n) : ZMod n := x + (entry n a i x : ZMod n)

theorem syz_even (j : ℕ) : ∀ m : ZMod n × ℤ,
    ((syzygy n a i)^[2 * j] m).1 = (f n a i)^[j] m.1 := by
  induction j with
  | zero => intro m; rfl
  | succ j ih =>
    intro m
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Function.iterate_succ_apply,
      Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
    congr 1
    simp only [syzygy, f]
    push_cast
    ring

theorem syz_odd (j : ℕ) (m : ZMod n × ℤ) :
    ((syzygy n a i)^[2 * j + 1] m).1 = (f n a i)^[j] (m.1 + (m.2 : ZMod n)) := by
  rw [Function.iterate_succ_apply, syz_even]; rfl

theorem domDim_eq {d : ℕ} (h0 : ((syzygy n a i)^[d] ((i : ZMod n), (a : ℤ))).1 = 0)
    (h1 : ∀ k < d, ((syzygy n a i)^[k] ((i : ZMod n), (a : ℤ))).1 ≠ 0) :
    domDim n a i = (d : ℕ∞) := by
  unfold domDim moduleDomDim
  apply le_antisymm
  · exact iInf₂_le d h0
  · refine le_iInf₂ fun k hk => ?_
    by_contra hc
    push Not at hc
    exact h1 k (by exact_mod_cast hc) hk

theorem f_succ [NeZero n] (x : ZMod n) (h1 : x ≠ -1) (h2 : x.val + 1 ≠ i) :
    f n a i (x + 1) = f n a i x + 1 := by
  have hv : (x + 1).val = x.val + 1 := by
    have hlt := ZMod.val_lt x
    rcases Nat.lt_or_ge (x.val + 1) n with hc | hc
    · have : Fact (1 < n) := ⟨by omega⟩
      rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; exact hc), ZMod.val_one]
    exfalso
    apply h1
    have h3 : x.val + 1 = n := by omega
    have h4 : ((x.val + 1 : ℕ) : ZMod n) = 0 := by rw [h3]; simp
    push_cast at h4
    rw [ZMod.natCast_zmod_val] at h4
    exact eq_neg_of_add_eq_zero_left h4
  unfold f entry
  rw [hv]
  by_cases h3 : x.val < i
  · rw [if_pos h3, if_pos (by omega)]; ring
  · rw [if_neg h3, if_neg (by omega)]; ring

theorem f_i (hi : i < n) : f n a i (i : ZMod n) = (i : ZMod n) + a + 1 := by
  unfold f entry
  rw [ZMod.val_natCast_of_lt hi, if_neg (lt_irrefl _)]
  push_cast; ring

/-- the orbit of the leaf -/
theorem dyn [NeZero n] (hi0 : 1 ≤ i) (hi : i < n) (z : ℕ → ZMod n) (m : ℕ)
    (hz0 : z 0 = (i : ZMod n) + a) (hs : ∀ j < m, z (j + 1) = f n a i (z j))
    (hne : ∀ j < m, z j ≠ 0 ∧ z j ≠ -1) :
    (z m = 0 → domDim n a i = ((2 * m + 1 : ℕ) : ℕ∞)) ∧
    (z m = -1 → z m ≠ 0 → (∀ j < m, (z j).val + 1 ≠ i) → domDim n a i = ((2 * m + 2 : ℕ) : ℕ∞)) := by
  have hit : ∀ j ≤ m, (f n a i)^[j] ((i : ZMod n) + a) = z j := by
    intro j
    induction j with
    | zero => intro _; exact hz0.symm
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega), hs j (by omega)]
  have hodd : ∀ j ≤ m, ((syzygy n a i)^[2 * j + 1] ((i : ZMod n), (a : ℤ))).1 = z j := by
    intro j hj
    rw [syz_odd]
    simpa using hit j hj
  have hi1 : f n a i (i : ZMod n) = z 0 + 1 := by rw [f_i hi, hz0]
  have hi00 : (i : ZMod n) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_zero] at this
    omega
  constructor
  · intro hm
    apply domDim_eq
    · rw [hodd m le_rfl, hm]
    · intro k hk
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · rw [syz_even]
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; exact hi00
        · have key : ∀ j, 1 ≤ j → j ≤ m → ∃ s < j, (f n a i)^[j] (i : ZMod n) = z s + 1 := by
            intro j hj
            induction j, hj using Nat.le_induction with
            | base => intro _; exact ⟨0, by omega, hi1⟩
            | succ j hj ih =>
              intro hjm
              obtain ⟨s, hs1, hs2⟩ := ih (by omega)
              rw [Function.iterate_succ_apply', hs2]
              by_cases hc : (z s).val + 1 = i
              · refine ⟨0, by omega, ?_⟩
                have : z s + 1 = (i : ZMod n) := by
                  rw [← hc]; push_cast; rw [ZMod.natCast_zmod_val]
                rw [this, hi1]
              · refine ⟨s + 1, by omega, ?_⟩
                rw [f_succ _ (hne s (by omega)).2 hc, hs s (by omega)]
          obtain ⟨s, hs1, hs2⟩ := key j h0 (by omega)
          show (f n a i)^[j] (i : ZMod n) ≠ 0
          rw [hs2]
          intro hh
          exact (hne s (by omega)).2 (eq_neg_of_add_eq_zero_left hh)
      · rw [hodd j (by omega)]
        exact (hne j (by omega)).1
  · intro hm hm0 hni
    have key : ∀ j, j ≤ m → (f n a i)^[j + 1] (i : ZMod n) = z j + 1 := by
      intro j
      induction j with
      | zero => intro _; exact hi1
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', ih (by omega),
          f_succ _ (hne j (by omega)).2 (hni j (by omega)), hs j (by omega)]
    apply domDim_eq
    · rw [show 2 * m + 2 = 2 * (m + 1) by ring, syz_even]
      show (f n a i)^[m + 1] (i : ZMod n) = 0
      rw [key m le_rfl, hm]; ring
    · intro k hk
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · rw [syz_even]
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; exact hi00
        · obtain ⟨j, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
          show (f n a i)^[j + 1] (i : ZMod n) ≠ 0
          rw [key j (by omega)]
          intro hh
          exact (hne j (by omega)).2 (eq_neg_of_add_eq_zero_left hh)
      · rw [hodd j (by omega)]
        rcases Nat.lt_or_ge j m with h | h
        · exact (hne j h).1
        · have : j = m := by omega
          rw [this]; exact hm0

end dyn

theorem val_cast {n : ℕ} [NeZero n] {v : ℤ} (h0 : 0 ≤ v) (h1 : v < n) :
    (((v : ℤ) : ZMod n).val : ℤ) = v := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

theorem cast_shift (n : ℕ) (x y : ℤ) : ((x : ℤ) : ZMod n) = ((x + n * y : ℤ) : ZMod n) := by
  push_cast; simp

/-- representative of the position of `t_l` in `[0, n)` -/
def Y (N r e B : ℤ) (M : ℕ) (l : ℤ) : ℤ := c N r e B l + tau (r * B + e) (N * B) M l

variable {N r e B : ℤ} {M : ℕ}

theorem core (h : Dat N r e B M) (s : ℤ) (hs : (e = 1 ∧ s = -1) ∨ (e = -1 ∧ s = 0))
    (n a i : ℕ) (hn : (n : ℤ) = M + N) (hi0 : 1 ≤ i) (hi1 : i < n)
    (hi : (i : ℤ) = Y N r e B M M + 1 + s) (ha : (a : ℤ) = r + g (r * B + e) (N * B) M) :
    (e = -1 → domDim n a i = ((2 * M - 1 : ℕ) : ℕ∞)) ∧
    (e = 1 → domDim n a i = ((2 * M : ℕ) : ℕ∞)) := by
  have : NeZero n := ⟨by omega⟩
  have hM := h.hM
  have hN := h.hN
  set A := r * B + e with hA
  set Q := N * B with hQ
  have hYd : ∀ l, Y N r e B M l = c N r e B l + tau A Q M l := fun _ => rfl
  have hrange : ∀ l : ℕ, 1 ≤ l → l < M → 1 ≤ Y N r e B M l + s ∧ Y N r e B M l + s ≤ n - 2 := by
    intro l h1 h2
    have t1 := tau_pos (M := M) A Q h1 h2
    have t2 := tau_range (M := M) A Q l hM
    rw [hYd]
    rcases hs with ⟨he, hs⟩ | ⟨he, hs⟩
    · subst he
      have := c_range_pos h (l := l) (by omega) (by omega)
      constructor <;> omega
    · subst he
      have := c_range_neg h (l := l) (by omega) (by omega)
      constructor <;> omega
  have hcast : ∀ l : ℕ, 1 ≤ l → l ≤ M → ((X r A Q M l + s : ℤ) : ZMod n) =
      ((Y N r e B M l + s : ℤ) : ZMod n) := by
    intro l h1 h2
    rw [cast_shift n (X r A Q M l + s) (1 + g A Q l)]
    congr 1
    have := X_eq h (l := l) (by omega) (by omega)
    rw [hYd]
    rw [hn]
    linarith
  have hval : ∀ l : ℕ, 1 ≤ l → l < M → ((((X r A Q M l + s : ℤ) : ZMod n)).val : ℤ) =
      Y N r e B M l + s := by
    intro l h1 h2
    rw [hcast l h1 h2.le]
    have := hrange l h1 h2
    exact val_cast (by omega) (by omega)
  have hTne : ∀ l : ℕ, 1 ≤ l → l < M → T A Q l ≠ T A Q M := by
    intro l h1 h2 hh
    have := T_inj h (l := l) (u := M) (by omega) (by omega) (by omega) (by omega) hh
    omega
  have hlow : ∀ l : ℕ, 1 ≤ l → l < M → T A Q l < T A Q M → Y N r e B M l ≤ Y N r e B M M := by
    intro l h1 h2 hh
    have := c_mono h (l := l) (u := M) (by omega) (by omega) (by omega) (by omega) hh.le
    have := tau_mono A Q M hh.le
    rw [hYd, hYd]; omega
  have hhigh : ∀ l : ℕ, 1 ≤ l → l < M → T A Q M < T A Q l → Y N r e B M M + 1 ≤ Y N r e B M l := by
    intro l h1 h2 hh
    have := c_mono h (l := M) (u := l) (by omega) (by omega) (by omega) (by omega) hh.le
    have := tau_lt A Q M h1 h2 hh
    rw [hYd, hYd]; omega
  have hstep : ∀ l : ℕ, 1 ≤ l → l < M → ((X r A Q M ((l : ℤ) - 1) + s : ℤ) : ZMod n) =
      f n a i ((X r A Q M l + s : ℤ) : ZMod n) := by
    intro l h1 h2
    have hv := hval l h1 h2
    have e1 := X_step r A Q M l
    rw [g_neg h (l := l) (by omega) (by omega), g_sub h (l := l) (u := M) (by omega) (by omega)
      (by omega) (by omega)] at e1
    unfold f entry
    rcases lt_or_gt_of_ne (hTne l h1 h2) with hh | hh
    · have := hlow l h1 h2 hh
      rw [if_pos (by omega)]
      rw [if_neg (by exact not_le.2 hh)] at e1
      have e2 : X r A Q M ((l : ℤ) - 1) + s = X r A Q M l + s + (a : ℤ) := by rw [ha]; linarith
      rw [e2]; push_cast; ring
    · have := hhigh l h1 h2 hh
      rw [if_neg (by omega)]
      rw [if_pos (by exact hh.le)] at e1
      have e2 : X r A Q M ((l : ℤ) - 1) + s = X r A Q M l + s + ((a : ℤ) + 1) := by rw [ha]; linarith
      rw [e2]; push_cast; ring
  have hstart : ((X r A Q M ((M : ℤ) - 1) + s : ℤ) : ZMod n) = (i : ZMod n) + a := by
    have e1 := X_step r A Q M M
    rw [g_neg h (l := M) (by omega) (by omega), sub_self, g_zero] at e1
    have e2 : X r A Q M ((M : ℤ) - 1) + s = (X r A Q M M + s) + (a + 1 : ℤ) := by rw [ha]; linarith
    rw [e2, Int.cast_add, hcast M hM le_rfl, ← Int.cast_add,
      show Y N r e B M M + s + ((a : ℤ) + 1) = (i : ℤ) + a by linarith]
    push_cast; ring
  obtain ⟨m, hm⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hd := dyn (n := n) (a := a) (i := i) hi0 hi1
    (fun j => ((X r A Q M (((m - j : ℕ)) : ℤ) + s : ℤ) : ZMod n)) m
    (by
      show ((X r A Q M (((m - 0 : ℕ)) : ℤ) + s : ℤ) : ZMod n) = _
      rw [← hstart]
      congr 3
      omega)
    (by
      intro j hj
      show ((X r A Q M (((m - (j + 1) : ℕ)) : ℤ) + s : ℤ) : ZMod n) = _
      rw [← hstep (m - j) (by omega) (by omega)]
      congr 3
      omega)
    (by
      intro j hj
      have hv := hval (m - j) (by omega) (by omega)
      have hr := hrange (m - j) (by omega) (by omega)
      constructor
      · intro h0
        rw [h0] at hv
        simp at hv
        omega
      · intro h0
        rw [h0, show (-1 : ZMod n) = (((n : ℤ) - 1 : ℤ) : ZMod n) by simp,
          val_cast (by omega) (by omega)] at hv
        omega)
  simp only [Nat.sub_self, Nat.cast_zero, X_zero, zero_add] at hd
  constructor
  · intro he
    have hs0 : s = 0 := by omega
    have := hd.1 (by rw [hs0]; simp)
    rw [this]; congr 1; omega
  · intro he
    have hs0 : s = -1 := by omega
    have hn1 : 1 < n := by omega
    have : Fact (1 < n) := ⟨hn1⟩
    have := hd.2 (by rw [hs0]; simp) (by rw [hs0]; simp) (by
      intro j hj hh
      have hv := hval (m - j) (by omega) (by omega)
      have h1 : 1 ≤ m - j := by omega
      have h2 : m - j < M := by omega
      have hY : Y N r e B M ((m - j : ℕ) : ℤ) = Y N r e B M M := by omega
      rcases lt_or_gt_of_ne (hTne _ h1 h2) with hl | hl
      · have c1 := c_mono h (l := ((m - j : ℕ) : ℤ)) (u := M) (by omega) (by omega) (by omega) (by omega) hl.le
        have c2 := tau_mono A Q M hl.le
        have c3 : c N r e B ((m - j : ℕ) : ℤ) = c N r e B M := by rw [hYd, hYd] at hY; omega
        rw [hA, hQ, T_c, T_c, c3, he] at hl
        have : ((m - j : ℕ) : ℤ) < M := by omega
        linarith
      · have := hhigh _ h1 h2 hl
        omega)
    rw [this]; congr 1; omega

end OMA.P_mo_260740_c2

namespace OMA.P_mo_260740_c2
open OMA.S_mo_260740_c2

variable {N r e B : ℤ} {M : ℕ}

theorem Y_formula (h : Dat N r e B M) :
    Y N r e B M M = -(M * r) - M - 2 * ∑ x ∈ Finset.range M, g (r * B + e) (N * B) x -
      g (r * B + e) (N * B) M + (M + N) * (1 + g (r * B + e) (N * B) M) := by
  have hM := h.hM
  have e1 := X_eq h (l := M) (by omega) (by omega)
  have e2 : ∑ x ∈ Finset.range M, g (r * B + e) (N * B) ((x : ℤ) - M) =
      ∑ x ∈ Finset.range M, (-1 - g (r * B + e) (N * B) ((x + 1 : ℕ) : ℤ)) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    rw [← g_neg h (by omega) (by omega)]
    congr 1
    omega
  have e3 := Finset.sum_range_succ' (fun x : ℕ => g (r * B + e) (N * B) (x : ℤ)) M
  rw [Finset.sum_range_succ] at e3
  simp only [Nat.cast_zero, g_zero, add_zero] at e3
  unfold X at e1
  rw [Finset.sum_sub_distrib, e2, Finset.sum_sub_distrib, ← e3] at e1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e1
  unfold Y
  linarith

theorem Y_range_pos (h : Dat N r 1 B M) : 1 ≤ Y N r 1 B M M ∧ Y N r 1 B M M ≤ M + N - 1 := by
  have hM := h.hM
  have h1 := c_range_pos h (l := M) (by omega) (by omega)
  have h2 := tau_range (M := M) (r * B + 1) (N * B) M hM
  unfold Y; constructor <;> omega

theorem Y_range_neg (h : Dat N r (-1) B M) :
    0 ≤ Y N r (-1) B M M ∧ Y N r (-1) B M M ≤ M + N - 2 := by
  have hM := h.hM
  have h1 := c_range_neg h (l := M) (by omega) (by omega)
  have h2 := tau_range (M := M) (r * B + -1) (N * B) M hM
  unfold Y; constructor <;> omega

theorem sum_block0 (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ)) :
    2 * ∑ x ∈ Finset.range q, p * (x : ℤ) / q = p * (q - 1) - q + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have h1 : ∑ x ∈ Finset.range m, p * ((x + 1 : ℕ) : ℤ) / ((m + 1 : ℕ) : ℤ) =
      ∑ x ∈ Finset.range m, (p - 1 - p * ((x + 1 : ℕ) : ℤ) / ((m + 1 : ℕ) : ℤ)) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    have hQ : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by positivity
    have h2 := Int.emod_add_mul_ediv (p * ((x + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ)
    have h3 := Int.emod_nonneg (p * ((x + 1 : ℕ) : ℤ)) hQ.ne'
    have h4 := Int.emod_lt_of_pos (p * ((x + 1 : ℕ) : ℤ)) hQ
    have h5 : (p * ((x + 1 : ℕ) : ℤ)) % ((m + 1 : ℕ) : ℤ) ≠ 0 := by
      intro h0
      have h6 := hpq.symm.dvd_of_dvd_mul_left (Int.dvd_of_emod_eq_zero h0)
      have h7 := Int.natCast_dvd_natCast.1 h6
      have := Nat.le_of_dvd (by omega) h7
      omega
    have h8 : ((m - 1 - x + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - ((x + 1 : ℕ) : ℤ) := by omega
    rw [h8]
    have h9 : 0 < (p * ((x + 1 : ℕ) : ℤ)) % ((m + 1 : ℕ) : ℤ) := lt_of_le_of_ne h3 (Ne.symm h5)
    apply ediv_eq <;> linarith
  rw [Finset.sum_sub_distrib] at h1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  simp only [Nat.cast_zero, mul_zero, Int.zero_ediv, add_zero]
  push_cast at h1 ⊢
  linarith

theorem sum_block1 (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ)) (M : ℕ) :
    2 * ∑ x ∈ Finset.range (M + q), p * (x : ℤ) / q =
      2 * ∑ x ∈ Finset.range M, p * (x : ℤ) / q + p * (2 * M + q - 1) - q + 1 := by
  induction M with
  | zero => have := sum_block0 p q hq hpq; simp; linarith
  | succ M ih =>
    rw [show M + 1 + q = (M + q) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have : p * ((M + q : ℕ) : ℤ) / q = p * M / q + p := by
      push_cast
      rw [mul_add, Int.add_mul_ediv_right _ _ (by omega)]
    rw [this]; push_cast; linarith

theorem sum_block (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ)) (M k : ℕ) :
    2 * ∑ x ∈ Finset.range (M + k * q), p * (x : ℤ) / q =
      2 * ∑ x ∈ Finset.range M, p * (x : ℤ) / q + k * p * (2 * M + k * q - 1) - k * q + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M + (k + 1) * q = (M + k * q) + q by ring, sum_block1 p q hq hpq, ih]
    push_cast; ring

theorem g_pos_eq {p : ℤ} {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) {B : ℤ} {x : ℕ} (hx : (x : ℤ) < B) :
    g (k * p * B + 1) (k * q * B) x = p * x / q := by
  have hQ : (0 : ℤ) < q := by omega
  have hB : 0 < B := by omega
  have h2 := Int.emod_add_mul_ediv (p * x) q
  have h3 := Int.emod_nonneg (p * x) hQ.ne'
  have h4 := Int.emod_lt_of_pos (p * x) hQ
  set w := p * (x : ℤ) / q
  set u := p * (x : ℤ) % q
  have hkB : (0 : ℤ) < k * B := by positivity
  have h5 : (k * B : ℤ) * u ≤ k * B * (q - 1) := mul_le_mul_of_nonneg_left (by omega) hkB.le
  have h6 : 0 ≤ (k * B : ℤ) * u := by positivity
  have h7 : B ≤ k * B := by nlinarith
  have e1 : (x : ℤ) * (k * p * B + 1) = k * B * (u + q * w) + x := by rw [h2]; ring
  unfold g
  apply ediv_eq <;> rw [e1] <;> linarith

theorem g_neg_eq {p : ℤ} {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hpq : IsCoprime p (q : ℤ))
    {B : ℤ} {x : ℕ} (hx0 : 1 ≤ x) (hx : (x : ℤ) < B) :
    g (k * p * B + -1) (k * q * B) x = p * x / q - (if q ∣ x then 1 else 0) := by
  have hQ : (0 : ℤ) < q := by omega
  have hB : 0 < B := by omega
  have h2 := Int.emod_add_mul_ediv (p * x) q
  have h3 := Int.emod_nonneg (p * x) hQ.ne'
  have h4 := Int.emod_lt_of_pos (p * x) hQ
  have h0 : p * (x : ℤ) % q = 0 ↔ q ∣ x := by
    rw [← Int.natCast_dvd_natCast]
    constructor
    · intro h; exact hpq.symm.dvd_of_dvd_mul_left (Int.dvd_of_emod_eq_zero h)
    · intro h; exact Int.emod_eq_zero_of_dvd (h.mul_left p)
  set w := p * (x : ℤ) / q
  set u := p * (x : ℤ) % q
  have hkB : (0 : ℤ) < k * B := by positivity
  have h7 : B ≤ k * B := by nlinarith
  have e1 : (x : ℤ) * (k * p * B + -1) = k * B * (u + q * w) - x := by rw [h2]; ring
  unfold g
  split_ifs with hd
  · rw [h0.2 hd] at e1
    have h8 : (k * B : ℤ) * 1 ≤ k * B * q := mul_le_mul_of_nonneg_left (by omega) hkB.le
    apply ediv_eq <;> rw [e1] <;> linarith
  · have hu : 1 ≤ u := by
      have : u ≠ 0 := fun h => hd (h0.1 h)
      omega
    have h5 : (k * B : ℤ) * u ≤ k * B * (q - 1) := mul_le_mul_of_nonneg_left (by omega) hkB.le
    have h6 : (k * B : ℤ) * 1 ≤ (k * B : ℤ) * u := mul_le_mul_of_nonneg_left (by omega) hkB.le
    apply ediv_eq <;> rw [e1] <;> linarith

theorem sum_dvd (q : ℕ) (m : ℕ) :
    ∑ x ∈ Finset.range m, (if q ∣ x + 1 then (1 : ℤ) else 0) = ((m / q : ℕ) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.succ_div]; split_ifs <;> simp

theorem small_zero {w u t : ℤ} (hw : 0 < w) (h : w * t = u) (hu : u < w) (hl : -w < u) : t = 0 := by
  subst h
  have a1 : t < 1 := by by_contra hc; push Not at hc; nlinarith
  have a2 : -1 < t := by by_contra hc; push Not at hc; nlinarith
  omega

/-- even dominant dimension -/
theorem even_case (n a i : ℕ) (p : ℤ) (q k : ℕ) (hq : 1 ≤ q) (hk : 1 ≤ k) (hkn : k * q ≤ n - 1)
    (hpq : IsCoprime p (q : ℤ)) (hi0 : 1 ≤ i) (hi1 : i ≤ n - 1)
    (hS : 2 * ∑ x ∈ Finset.range n, p * (x : ℤ) / q = ((n : ℤ) - 1) * a + 1 - i + (k - 1)) :
    domDim n a i = ((2 * (n - k * q) : ℕ) : ℕ∞) := by
  have hkq : 1 ≤ k * q := Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨M, hM⟩ : ∃ M, n = M + k * q := ⟨n - k * q, by omega⟩
  have hM1 : n - k * q = M := by omega
  rw [hM1]
  have hD : Dat ((k : ℤ) * q) (k * p) 1 ((n : ℤ) + 1) M := ⟨by exact_mod_cast hkq, by omega, by omega, Or.inl rfl⟩
  have hY := Y_formula hD
  have hR := Y_range_pos hD
  have hG : ∑ x ∈ Finset.range M, g (k * p * ((n : ℤ) + 1) + 1) (k * q * ((n : ℤ) + 1)) x =
      ∑ x ∈ Finset.range M, p * (x : ℤ) / q := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    exact g_pos_eq hq hk (by omega)
  rw [hG] at hY
  have hB := sum_block p q hq hpq M k
  rw [← hM, hS] at hB
  have hn : (n : ℤ) = M + k * q := by rw [hM]; push_cast; ring
  set gM := g (k * p * ((n : ℤ) + 1) + 1) (k * q * ((n : ℤ) + 1)) M
  set y := Y ((k : ℤ) * q) (k * p) 1 ((n : ℤ) + 1) M M
  have key : ((n : ℤ) - 1) * (a - k * p - gM) = i - y := by
    rw [hY]
    have : (k : ℤ) * q = n - M := by linarith
    rw [this] at hB ⊢
    linear_combination hB
  have h0 : (a : ℤ) - k * p - gM = 0 := by
    have hn1 : (0 : ℤ) < n - 1 := by omega
    have hu : (i : ℤ) - y < n - 1 := by omega
    have hl : -((n : ℤ) - 1) < i - y := by omega
    exact small_zero hn1 key hu hl
  rw [h0, mul_zero] at key
  exact (core hD (-1) (Or.inl ⟨rfl, rfl⟩) n a i (by rw [hn]) hi0 (by omega)
    (by show (i : ℤ) = y + 1 + -1; omega) (by show (a : ℤ) = k * p + gM; omega)).2 rfl

/-- odd dominant dimension -/
theorem odd_case (n a i : ℕ) (p : ℤ) (q k : ℕ) (hq : 1 ≤ q) (hk : 1 ≤ k) (hkn : k * q ≤ n - 1)
    (hpq : IsCoprime p (q : ℤ)) (hi0 : 1 ≤ i) (hi1 : i ≤ n - 1)
    (hS : 2 * ∑ x ∈ Finset.range n, p * (x : ℤ) / q =
      ((n : ℤ) - 1) * a + 1 - i + (2 * ((n - 1) / q : ℕ) - k)) :
    domDim n a i = ((2 * (n - k * q) - 1 : ℕ) : ℕ∞) := by
  have hkq : 1 ≤ k * q := Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨m, hM⟩ : ∃ m, n = m + 1 + k * q := ⟨n - k * q - 1, by omega⟩
  have hM1 : n - k * q = m + 1 := by omega
  rw [hM1]
  have hdiv : (((n - 1) / q : ℕ) : ℤ) = ((m / q : ℕ) : ℤ) + k := by
    rw [show n - 1 = m + k * q by omega, Nat.add_mul_div_right _ _ (by omega)]; push_cast; ring
  rw [hdiv] at hS
  have hD : Dat ((k : ℤ) * q) (k * p) (-1) ((n : ℤ) + 1) (m + 1) :=
    ⟨by exact_mod_cast hkq, by omega, by push_cast; omega, Or.inr rfl⟩
  have hY := Y_formula hD
  have hR := Y_range_neg hD
  have hG : ∑ x ∈ Finset.range (m + 1), g (k * p * ((n : ℤ) + 1) + -1) (k * q * ((n : ℤ) + 1)) x =
      ∑ x ∈ Finset.range (m + 1), p * (x : ℤ) / q - ((m / q : ℕ) : ℤ) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun x : ℕ => p * (x : ℤ) / q), ← sum_dvd]
    simp only [Nat.cast_zero, g_zero, mul_zero, Int.zero_ediv, add_zero]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    exact g_neg_eq hq hk hpq (by omega) (by omega)
  rw [hG] at hY
  have hB := sum_block p q hq hpq (m + 1) k
  rw [← hM, hS] at hB
  have hn : (n : ℤ) = ((m + 1 : ℕ) : ℤ) + k * q := by
    have := congrArg (Nat.cast (R := ℤ)) hM
    rw [this]; push_cast; ring
  set M : ℤ := ((m + 1 : ℕ) : ℤ)
  set gM := g (k * p * ((n : ℤ) + 1) + -1) (k * q * ((n : ℤ) + 1)) M
  set y := Y ((k : ℤ) * q) (k * p) (-1) ((n : ℤ) + 1) (m + 1) M
  have key : ((n : ℤ) - 1) * (a - k * p - gM) = i - 1 - y := by
    rw [hY]
    have : (k : ℤ) * q = n - M := by linarith
    rw [this] at hB ⊢
    linear_combination hB
  have h0 : (a : ℤ) - k * p - gM = 0 := by
    have hn1 : (0 : ℤ) < n - 1 := by omega
    have hu : (i : ℤ) - 1 - y < n - 1 := by omega
    have hl : -((n : ℤ) - 1) < i - 1 - y := by omega
    exact small_zero hn1 key hu hl
  rw [h0, mul_zero] at key
  exact (core hD 0 (Or.inr ⟨rfl, rfl⟩) n a i (by rw [hn]) hi0 (by omega)
    (by show (i : ℤ) = y + 1 + 0; omega) (by show (a : ℤ) = k * p + gM; omega)).1 rfl

end OMA.P_mo_260740_c2

namespace OMA.P_mo_260740_c2
open OMA.S_mo_260740_c2

theorem floorSum_range (n : ℕ) (hn : 1 ≤ n) (θ : ℚ) :
    floorSum n θ = ∑ x ∈ Finset.range n, θ.num * (x : ℤ) / (θ.den : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold floorSum
  have h1 : Finset.Icc 1 (m + 1 - 1) = Finset.Ico 1 (m + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h1, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < m + 1 by omega)]
  simp only [Nat.cast_zero, mul_zero, Int.zero_ediv, zero_add]
  apply Finset.sum_congr rfl
  intro x _
  have : θ * x = ((θ.num * (x : ℤ) : ℤ) : ℚ) / ((θ.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den θ]
    push_cast; ring
  rw [this, Rat.floor_intCast_div_natCast]

theorem floorSum_mono (n : ℕ) {s t : ℚ} (h : s ≤ t) : floorSum n s ≤ floorSum n t := by
  unfold floorSum
  apply Finset.sum_le_sum
  intro x _
  apply Int.floor_le_floor
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem sum_dvd' (q n : ℕ) :
    ∑ x ∈ Finset.Icc 1 (n - 1), (if q ∣ x then (1 : ℤ) else 0) = (((n - 1) / q : ℕ) : ℤ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have := Nat.Ioc_filter_dvd_card_eq_div (n - 1) q
  rw [← this]
  congr 1

theorem exists_least (n : ℕ) (a : ℕ) (hn : 2 ≤ n) (t : ℤ) (ht : 1 ≤ t) (hta : t ≤ (n - 1) * a) :
    ∃ θ : ℚ, IsLeast {s : ℚ | t ≤ 2 * floorSum n s} θ ∧ θ.den ≤ n - 1 ∧
      2 * floorSum n θ < t + 2 * (((n - 1) / θ.den : ℕ) : ℤ) := by
  classical
  let C : Finset ℚ := (((Finset.Icc 1 (n - 1)) ×ˢ (Finset.range (a * (n - 1) + 1))).image
    (fun z : ℕ × ℕ => (z.2 : ℚ) / (z.1 : ℚ))).filter (fun s => t ≤ 2 * floorSum n s)
  have haS : t ≤ 2 * floorSum n (a : ℚ) := by
    have h1 : ∑ x ∈ Finset.Icc 1 (n - 1), (a : ℤ) ≤ floorSum n (a : ℚ) := by
      unfold floorSum
      apply Finset.sum_le_sum
      intro x hx
      rw [Finset.mem_Icc] at hx
      rw [Int.le_floor]
      have : (1 : ℚ) ≤ x := by exact_mod_cast hx.1
      push_cast
      nlinarith [show (0 : ℚ) ≤ a by positivity]
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
    rw [show ((n - 1 + 1 - 1 : ℕ) : ℤ) = n - 1 by omega] at h1
    have h2 : (0 : ℤ) ≤ ((n : ℤ) - 1) * a := by linarith
    linarith
  have hCne : C.Nonempty := by
    refine ⟨(a : ℚ), ?_⟩
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨(1, a), ?_, by simp⟩, haS⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    refine ⟨⟨le_rfl, by simp; omega⟩, ?_⟩
    have : a * 1 ≤ a * (n - 1) := Nat.mul_le_mul_left a (by omega)
    simp only
    omega
  have hmem := C.min'_mem hCne
  set θ := C.min' hCne with hθ
  have hle : ∀ s : ℚ, t ≤ 2 * floorSum n s → θ ≤ s := by
    intro s0 hs0
    obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s : ℚ, s ≤ s0 ∧ s ≤ a ∧ t ≤ 2 * floorSum n s := by
      rcases le_total s0 (a : ℚ) with h | h
      · exact ⟨s0, le_rfl, h, hs0⟩
      · exact ⟨a, h, le_rfl, haS⟩
    refine le_trans ?_ hs1
    have hs4 : 0 ≤ s := by
      by_contra hc
      push Not at hc
      have : floorSum n s ≤ 0 := by
        unfold floorSum
        apply Finset.sum_nonpos
        intro x _
        rw [← Int.lt_add_one_iff, Int.floor_lt]
        have : s * (x : ℚ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le (by positivity)
        push_cast
        linarith
      omega
    obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 (n - 1))
      (fun x : ℕ => (⌊s * x⌋ : ℚ) / x) ⟨1, by rw [Finset.mem_Icc]; omega⟩
    have hx0' := Finset.mem_Icc.1 hx0
    have hx0p : (0 : ℚ) < x0 := by exact_mod_cast hx0'.1
    have h1 : (⌊s * x0⌋ : ℚ) / x0 ≤ s := by
      rw [div_le_iff₀ hx0p]; exact Int.floor_le _
    refine le_trans (Finset.min'_le C _ ?_) h1
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · have hf0 : 0 ≤ ⌊s * x0⌋ := Int.floor_nonneg.2 (by positivity)
      refine ⟨(x0, ⌊s * x0⌋.toNat), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range]
        refine ⟨hx0, ?_⟩
        have h2 : (⌊s * x0⌋ : ℚ) ≤ a * (n - 1 : ℕ) := by
          refine (Int.floor_le _).trans ?_
          have : (x0 : ℚ) ≤ (n - 1 : ℕ) := by exact_mod_cast hx0'.2
          gcongr
        have h3 : ⌊s * x0⌋ ≤ ((a * (n - 1) : ℕ) : ℤ) := by exact_mod_cast h2
        simp only
        omega
      · simp only
        congr 1
        have : ((⌊s * x0⌋.toNat : ℤ)) = ⌊s * x0⌋ := Int.toNat_of_nonneg hf0
        exact_mod_cast this
    · refine hs3.trans ?_
      have : floorSum n s ≤ floorSum n ((⌊s * x0⌋ : ℚ) / x0) := by
        unfold floorSum
        apply Finset.sum_le_sum
        intro x hx
        have hxp : (0 : ℚ) < x := by exact_mod_cast (Finset.mem_Icc.1 hx).1
        rw [Int.le_floor]
        have := hmax x hx
        rwa [div_le_iff₀ hxp] at this
      linarith
  rw [Finset.mem_filter, Finset.mem_image] at hmem
  obtain ⟨⟨⟨x, m⟩, hz, hzθ⟩, hSθ⟩ := hmem
  rw [Finset.mem_product, Finset.mem_Icc] at hz
  have hden : θ.den ≤ n - 1 := by
    have h1 : (θ.den : ℤ) ∣ (x : ℤ) := by
      have h2 := Rat.den_dvd (m : ℤ) (x : ℤ)
      have h3 : ((m : ℤ) : ℚ) / ((x : ℤ) : ℚ) = θ := by rw [← hzθ]; simp
      rwa [Rat.divInt_eq_div, h3] at h2
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 h1)
    exact this.trans hz.1.2
  refine ⟨θ, ⟨hSθ, fun s hs => hle s hs⟩, hden, ?_⟩
  have hq : 0 < θ.den := θ.den_pos
  have hqQ : (0 : ℚ) < θ.den := by exact_mod_cast hq
  have hnQ : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall : ¬ (t ≤ 2 * floorSum n (θ - 1 / (θ.den * n))) := by
    intro hc
    have h1 := hle _ hc
    have : (0 : ℚ) < 1 / (θ.den * n) := by positivity
    linarith
  have hlow : floorSum n θ - (((n - 1) / θ.den : ℕ) : ℤ) ≤ floorSum n (θ - 1 / (θ.den * n)) := by
    rw [← sum_dvd']
    unfold floorSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Int.le_floor]
    have hxn : (x : ℚ) ≤ n := by exact_mod_cast (show x ≤ n by omega)
    have e1 : (θ - 1 / (θ.den * n)) * x = θ * x - (x / n) / θ.den := by field_simp
    have h2 : (x : ℚ) / n ≤ 1 := by rw [div_le_one hnQ]; exact hxn
    have h3 : (x / n : ℚ) / θ.den ≤ 1 / θ.den := by gcongr
    rw [e1]
    split_ifs with hd
    · have h4 : (1 : ℚ) / θ.den ≤ 1 := by
        rw [div_le_one hqQ]; exact_mod_cast hq
      have := Int.floor_le (θ * x)
      push_cast
      linarith
    · have h5 : θ * x = ((θ.num * x : ℤ) : ℚ) / θ.den := by
        conv_lhs => rw [← Rat.num_div_den θ]
        push_cast; ring
      have h6 := Int.floor_le (θ * x)
      set w := ⌊θ * x⌋
      have h7 : w * (θ.den : ℤ) ≤ θ.num * x := by
        rw [h5, le_div_iff₀ hqQ] at h6; exact_mod_cast h6
      have h8 : w * (θ.den : ℤ) ≠ θ.num * x := by
        intro hh
        apply hd
        have hcop : IsCoprime (θ.den : ℤ) θ.num := by
          rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact θ.reduced
        exact Int.natCast_dvd_natCast.1 (hcop.dvd_of_dvd_mul_left ⟨w, by linarith⟩)
      have h9 : w * (θ.den : ℤ) + 1 ≤ θ.num * x := by omega
      have h10 : (w : ℚ) + 1 / θ.den ≤ θ * x := by
        rw [h5, le_div_iff₀ hqQ, add_mul, one_div, inv_mul_cancel₀ hqQ.ne']
        exact_mod_cast h9
      push_cast
      linarith
  omega

theorem part1 (n a i : ℕ) (ha : 2 ≤ a) (hi0 : 1 ≤ i) (hi1 : i ≤ n - 1) :
      ∃ (θ : ℚ) (D : ℕ),
        IsLeast {t : ℚ | ((n : ℤ) - 1) * a + 1 - i ≤ 2 * floorSum n t} θ ∧
        2 * floorSum n θ = ((n : ℤ) - 1) * a + 1 - i + D ∧
        D < 2 * ((n - 1) / θ.den) ∧
        (D < (n - 1) / θ.den →
          domDim n a i = ((2 * (n - (D + 1) * θ.den) : ℕ) : ℕ∞)) ∧
        ((n - 1) / θ.den ≤ D →
          domDim n a i = ((2 * (n - (2 * ((n - 1) / θ.den) - D) * θ.den) - 1 : ℕ) : ℕ∞)) ∧
        (∀ d : ℕ, domDim n a i = (d : ℕ∞) → (Even d ↔ D < (n - 1) / θ.den)) := by
  have hn : 2 ≤ n := by omega
  have hna : ((n : ℤ) - 1) * 1 ≤ ((n : ℤ) - 1) * a :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  obtain ⟨θ, h1, h2, h3⟩ := exists_least n a hn (((n : ℤ) - 1) * a + 1 - i) (by omega) (by omega)
  have h4 : ((n : ℤ) - 1) * a + 1 - i ≤ 2 * floorSum n θ := h1.1
  have hcop : IsCoprime θ.num (θ.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact θ.reduced
  obtain ⟨D, hD⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h4)
  have hD' : 2 * floorSum n θ = ((n : ℤ) - 1) * a + 1 - i + D := by linarith
  have hKq : (n - 1) / θ.den * θ.den ≤ n - 1 := Nat.div_mul_le_self _ _
  have hev : D < (n - 1) / θ.den →
      domDim n a i = ((2 * (n - (D + 1) * θ.den) : ℕ) : ℕ∞) := by
    intro hlt
    apply even_case n a i θ.num θ.den (D + 1) θ.den_pos (by omega)
      ((Nat.mul_le_mul_right _ (by omega)).trans hKq) hcop hi0 hi1
    rw [← floorSum_range n (by omega), hD']; push_cast; ring
  have hod : (n - 1) / θ.den ≤ D →
      domDim n a i = ((2 * (n - (2 * ((n - 1) / θ.den) - D) * θ.den) - 1 : ℕ) : ℕ∞) := by
    intro hge
    apply odd_case n a i θ.num θ.den (2 * ((n - 1) / θ.den) - D) θ.den_pos (by omega)
      ((Nat.mul_le_mul_right _ (by omega)).trans hKq) hcop hi0 hi1
    rw [← floorSum_range n (by omega), hD']
    have : ((2 * ((n - 1) / θ.den) - D : ℕ) : ℤ) = 2 * (((n - 1) / θ.den : ℕ) : ℤ) - D := by omega
    rw [this]; ring
  refine ⟨θ, D, h1, hD', by omega, hev, hod, ?_⟩
  intro d hd
  rcases Nat.lt_or_ge D ((n - 1) / θ.den) with h | h
  · have h5 := hev h
    rw [hd, Nat.cast_inj] at h5
    exact ⟨fun _ => h, fun _ => ⟨_, h5.trans (two_mul _)⟩⟩
  · have h5 := hod h
    have h6 := (Nat.mul_le_mul_right θ.den
      (show 2 * ((n - 1) / θ.den) - D ≤ (n - 1) / θ.den by omega)).trans hKq
    rw [hd, Nat.cast_inj] at h5
    refine ⟨fun h7 => ?_, fun h7 => absurd h (by omega)⟩
    obtain ⟨u, hu⟩ := h7
    omega

end OMA.P_mo_260740_c2

namespace OMA.P_mo_260740_c2
open OMA.S_mo_260740_c2

def al (N e B : ℤ) (M : ℕ) (r : ℤ) : ℤ := r + g (r * B + e) (N * B) M

theorem al_mono {N e B : ℤ} {M : ℕ} (hN : 1 ≤ N) (hB : 0 < B) (r : ℤ) :
    al N e B M r + 1 ≤ al N e B M (r + 1) := by
  have : g (r * B + e) (N * B) M ≤ g ((r + 1) * B + e) (N * B) M := by
    unfold g
    apply Int.ediv_le_ediv (by positivity)
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold al; linarith

theorem al_lt {N e B : ℤ} {M : ℕ} (hN : 1 ≤ N) (hB : 0 < B) : StrictMono (al N e B M) :=
  strictMono_int_of_lt_succ fun r => by have := al_mono (e := e) (M := M) hN hB r; omega

theorem al_per {N e B : ℤ} {M : ℕ} (hN : 1 ≤ N) (hB : 0 < B) (r : ℤ) :
    al N e B M (r + N) = al N e B M r + (M + N) := by
  have : g ((r + N) * B + e) (N * B) M = g (r * B + e) (N * B) M + M := by
    unfold g
    rw [show (M : ℤ) * ((r + N) * B + e) = M * (r * B + e) + M * (N * B) by ring,
      Int.add_mul_ediv_right _ _ (by positivity)]
  unfold al; rw [this]; ring

theorem exists_r0 {N e B : ℤ} {M : ℕ} (hN : 1 ≤ N) (hB : 0 < B) :
    ∃ r0, 2 ≤ al N e B M r0 ∧ al N e B M (r0 - 1) < 2 := by
  have hm := al_lt (e := e) (M := M) hN hB
  have h1 : ∀ k : ℕ, al N e B M 0 + k ≤ al N e B M k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => have := al_mono (e := e) (M := M) hN hB k; push_cast at *; linarith
  have h2 : ∀ k : ℕ, al N e B M (-k) ≤ al N e B M 0 - k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := al_mono (e := e) (M := M) hN hB (-((k + 1 : ℕ) : ℤ))
      rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at this
      push_cast at *; linarith
  obtain ⟨r0, h3, h4⟩ := Int.exists_least_of_bdd (P := fun r => 2 ≤ al N e B M r)
    ⟨-((al N e B M 0).natAbs : ℤ), fun z hz => by
      by_contra hc
      push Not at hc
      have := hm hc
      have := h2 (al N e B M 0).natAbs
      omega⟩
    ⟨(((al N e B M 0).natAbs + 2 : ℕ) : ℤ), by
      have := h1 ((al N e B M 0).natAbs + 2)
      show 2 ≤ _
      omega⟩
  refine ⟨r0, h3, ?_⟩
  by_contra hc
  push Not at hc
  have := h4 (r0 - 1) hc
  omega

/-- the pairs `(a, i)` with prescribed dominant dimension -/
noncomputable def U (n k : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.Icc 2 (n + 1) ×ˢ Finset.Icc 1 (n - 1)).filter
    fun p => domDim n p.1 p.2 = (k : ℕ∞)

theorem lower_aux (n M k : ℕ) (hM : 1 ≤ M) (hMn : M < n) (e s : ℤ)
    (hs : (e = 1 ∧ s = -1 ∧ k = 2 * M) ∨ (e = -1 ∧ s = 0 ∧ k = 2 * M - 1)) :
    n - M ≤ (U n k).card := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, n = M + N := ⟨n - M, by omega⟩
  have hN1 : (1 : ℤ) ≤ N := by omega
  have hB : (0 : ℤ) < (n : ℤ) + 1 := by omega
  obtain ⟨r0, h0, h1⟩ := exists_r0 (N := N) (e := e) (B := (n : ℤ) + 1) (M := M) hN1 hB
  have hm := al_lt (e := e) (M := M) hN1 hB
  have hper := al_per (e := e) (M := M) hN1 hB (r0 - 1)
  have hD : ∀ r, Dat (N : ℤ) r e ((n : ℤ) + 1) M := fun r =>
    ⟨hN1, hM, by omega, by omega⟩
  have hY : ∀ r, 1 ≤ Y N r e ((n : ℤ) + 1) M M + 1 + s ∧
      Y N r e ((n : ℤ) + 1) M M + 1 + s ≤ n - 1 := by
    intro r
    rcases hs with ⟨he, hs, -⟩ | ⟨he, hs, -⟩
    · subst he; have := Y_range_pos (hD r); omega
    · subst he; have := Y_range_neg (hD r); omega
  have hwin : ∀ t : ℕ, t < N → 2 ≤ al N e ((n : ℤ) + 1) M (r0 + t) ∧
      al N e ((n : ℤ) + 1) M (r0 + t) ≤ n + 1 := by
    intro t ht
    have h2 := hm.monotone (show r0 ≤ r0 + t by omega)
    have h3 := hm.monotone (show r0 + t ≤ r0 - 1 + N by omega)
    omega
  have hcard : n - M = (Finset.range N).card := by simp; omega
  rw [hcard]
  apply Finset.card_le_card_of_injOn (fun t : ℕ =>
    ((al N e ((n : ℤ) + 1) M (r0 + t)).toNat,
      (Y N (r0 + t) e ((n : ℤ) + 1) M M + 1 + s).toNat))
  · intro t ht
    have ht' : t < N := by simpa using ht
    have h2 := hwin t ht'
    have h3 := hY (r0 + t)
    simp only [U, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hc := core (hD (r0 + t)) s (by omega) n (al N e ((n : ℤ) + 1) M (r0 + t)).toNat
      (Y N (r0 + t) e ((n : ℤ) + 1) M M + 1 + s).toNat (by omega) (by omega) (by omega)
      (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; rfl)
    rcases hs with ⟨he, hs, hk⟩ | ⟨he, hs, hk⟩
    · rw [hc.2 he, hk]
    · rw [hc.1 he, hk]
  · intro t ht u hu htu
    have ht' : t < N := by simpa using ht
    have hu' : u < N := by simpa using hu
    have h2 := hwin t ht'
    have h3 := hwin u hu'
    have h4 := congrArg Prod.fst htu
    simp only at h4
    have h5 := hm.injective (show al N e ((n : ℤ) + 1) M (r0 + t) = al N e ((n : ℤ) + 1) M (r0 + u) by omega)
    omega

theorem lower (n k : ℕ) (hk : 1 ≤ k) : n - (k + 1) / 2 ≤ (U n k).card := by
  rcases Nat.lt_or_ge ((k + 1) / 2) n with h | h
  · rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
    · exact lower_aux n ((k + 1) / 2) k (by omega) h 1 (-1) (Or.inl ⟨rfl, rfl, by omega⟩)
    · exact lower_aux n ((k + 1) / 2) k (by omega) h (-1) 0 (Or.inr ⟨rfl, rfl, by omega⟩)
  · omega

theorem total (n : ℕ) (hn : 2 ≤ n) (L : ℕ) :
    ∑ k ∈ Finset.Icc 1 (2 * (n - 1) + L), (n - (k + 1) / 2) = n * (n - 1) := by
  have h1 : ∀ m, m ≤ n → 2 * ∑ k ∈ Finset.Icc 1 (2 * m), ((n : ℤ) - (((k + 1) / 2 : ℕ) : ℤ)) =
      2 * (m * (2 * n - m - 1)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), mul_add, mul_add, ih (by omega),
        show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega]
      push_cast; ring
  induction L with
  | zero =>
    have h2 := h1 (n - 1) (by omega)
    zify [show 1 ≤ n by omega]
    rw [add_zero]
    have h3 : ∑ k ∈ Finset.Icc 1 (2 * (n - 1)), ((n - (k + 1) / 2 : ℕ) : ℤ) =
        ∑ k ∈ Finset.Icc 1 (2 * (n - 1)), ((n : ℤ) - (((k + 1) / 2 : ℕ) : ℤ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Icc] at hk
      omega
    rw [h3]
    have h4 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
    rw [h4] at h2
    linarith
  | succ L ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), ih]
    omega

theorem part2 (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    {p : ℕ × ℕ | 2 ≤ p.1 ∧ p.1 ≤ n + 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ n - 1 ∧
        domDim n p.1 p.2 = (k : ℕ∞)}.ncard = n - (k + 1) / 2 := by
  classical
  have hset : {p : ℕ × ℕ | 2 ≤ p.1 ∧ p.1 ≤ n + 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ n - 1 ∧
        domDim n p.1 p.2 = (k : ℕ∞)} = ((U n k : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    ext p
    simp only [U, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_Icc]
    tauto
  rw [hset, Set.ncard_coe_finset]
  set J := Finset.Icc 1 (2 * (n - 1) + k)
  have h1 : ∑ x ∈ J, (U n x).card ≤ n * (n - 1) := by
    rw [← Finset.card_biUnion]
    · refine (Finset.card_le_card (t := Finset.Icc 2 (n + 1) ×ˢ Finset.Icc 1 (n - 1)) ?_).trans ?_
      · intro p hp
        rw [Finset.mem_biUnion] at hp
        obtain ⟨x, -, hx⟩ := hp
        exact (Finset.mem_filter.1 hx).1
      · rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
        apply le_of_eq
        congr 1
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hp'
      have e1 := (Finset.mem_filter.1 hp).2
      have e2 := (Finset.mem_filter.1 hp').2
      rw [e1] at e2
      exact hxy (by exact_mod_cast e2)
  have h2 : ∀ x ∈ J, n - (x + 1) / 2 ≤ (U n x).card := fun x hx =>
    lower n x (Finset.mem_Icc.1 hx).1
  have h3 := total n hn k
  have h4 := (Finset.sum_eq_sum_iff_of_le h2).1 (le_antisymm (Finset.sum_le_sum h2) (by rw [h3]; exact h1))
  exact (h4 k (Finset.mem_Icc.2 ⟨hk, by omega⟩)).symm

end OMA.P_mo_260740_c2

open OMA.P_mo_260740_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_260740_c2.main :=
  ⟨fun n a i ha _ hi0 hi1 => part1 n a i ha hi0 hi1, fun n k hn hk => part2 n k hn hk⟩
