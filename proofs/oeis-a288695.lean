import OMAStatements.S_oeis_a288695

namespace OMA.S_oeis_a288695

open Filter Topology List





/-! ### One pass -/

/-- Induction along the cases of `step`. -/
theorem step_rec {P : List ℕ → Prop} (h0 : P []) (h00 : ∀ l, P l → P (0 :: 0 :: l))
    (h10 : ∀ l, P l → P (1 :: 0 :: l)) (hz : P [0]) (ho : P [1])
    (hzy : ∀ y l, P ((y + 1) :: l) → P (0 :: (y + 1) :: l))
    (hoy : ∀ y l, P ((y + 1) :: l) → P (1 :: (y + 1) :: l))
    (hx : ∀ x l, P l → P ((x + 2) :: l)) : ∀ u, P u := by
  let rec go : ∀ u, P u
    | [] => h0
    | 0::0::l => h00 l (go l)
    | 1::0::l => h10 l (go l)
    | [1] => ho
    | 1::(y+1)::l => hoy y l (go ((y+1)::l))
    | [0] => hz
    | 0::(y+1)::l => hzy y l (go ((y+1)::l))
    | (x+2)::l => hx x l (go l)
  exact go

lemma step_cut (u : List ℕ) : ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w) := by
  intro w
  induction u using step_rec <;> simp_all [step]

/-! ### Tokens -/

/-- The token k is the word 1 0^k. -/
def tok (k : ℕ) : List ℕ := 1 :: replicate k 0

/-- The word of a list of tokens. -/
def flat (s : List ℕ) : List ℕ := s.flatMap tok

/-- The images of the tokens: 1 -> 1, 10 -> 100, 100 -> 1000, 1000 -> 1000.1.10. -/
def tauT : ℕ → List ℕ
  | 0 => [0]
  | 1 => [2]
  | 2 => [3]
  | _ => [3, 0, 1]

/-- The token morphism. -/
def tau (s : List ℕ) : List ℕ := s.flatMap tauT

/-- All tokens are 0, 1, 2 or 3. -/
def Valid (s : List ℕ) : Prop := ∀ k ∈ s, k ≤ 3

lemma flat_cons (k : ℕ) (s : List ℕ) : flat (k :: s) = tok k ++ flat s := by
  simp [flat]

lemma flat_append (u v : List ℕ) : flat (u ++ v) = flat u ++ flat v := by
  simp [flat]

lemma tau_cons (k : ℕ) (s : List ℕ) : tau (k :: s) = tauT k ++ tau s := by
  simp [tau]

lemma tau_append (u v : List ℕ) : tau (u ++ v) = tau u ++ tau v := by
  simp [tau]

lemma tau_single (k : ℕ) : tau [k] = tauT k := by
  simp [tau]

lemma tauT_valid (k : ℕ) : Valid (tauT k) := by
  intro x hx
  rcases k with _ | _ | _ | k <;> simp [tauT] at hx <;> omega

lemma tau_valid (s : List ℕ) : Valid (tau s) := by
  intro x hx
  simp only [tau, mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact tauT_valid k x hk

lemma valid_cons {k : ℕ} {s : List ℕ} (h : Valid (k :: s)) : k ≤ 3 ∧ Valid s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma step_append_flat (u s : List ℕ) : step (u ++ flat s) = step u ++ step (flat s) := by
  rcases s with _ | ⟨j, s⟩
  · rw [show flat [] = [] from rfl, append_nil, show step [] = [] from rfl,
      append_nil]
  · rw [flat_cons, show tok j ++ flat s = 1 :: (replicate j 0 ++ flat s) from rfl,
      step_cut]

lemma step_tok (k : ℕ) (hk : k ≤ 3) : step (tok k) = flat (tauT k) := by
  interval_cases k <;> rfl

lemma step_flat (s : List ℕ) (hs : Valid s) : step (flat s) = flat (tau s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := valid_cons hs
    rw [flat_cons, tau_cons, flat_append, step_append_flat, step_tok k hk, ih hs']

lemma tauIter_append (n : ℕ) (u v : List ℕ) : tau^[n] (u ++ v) = tau^[n] u ++ tau^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, tau_append, ih]

lemma tauIter_valid (n : ℕ) (s : List ℕ) (hs : Valid s) : Valid (tau^[n] s) := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact tau_valid _

lemma valid_start : Valid [0, 1] := by
  intro x hx
  simp at hx
  omega

lemma valid_three : Valid [3] := by
  intro x hx
  simp at hx
  omega

lemma flat_length_pos (s : List ℕ) (hs : s ≠ []) : 1 ≤ (flat s).length := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [flat_cons, length_append]
    simp [tok]
    omega

lemma tauT_ne_nil (k : ℕ) : tauT k ≠ [] := by
  rcases k with _ | _ | _ | k <;> simp [tauT]

lemma tau_ne_nil (s : List ℕ) (hs : s ≠ []) : tau s ≠ [] := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [tau_cons]
    intro h
    exact tauT_ne_nil k (append_eq_nil_iff.mp h).1

lemma tauIter_ne_nil (n : ℕ) (s : List ℕ) (hs : s ≠ []) : tau^[n] s ≠ [] := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (tau_ne_nil s hs)

lemma tauIter_nil (n : ℕ) : tau^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-! ### The fixed point -/

/-- Iterate n + 1 is 0 followed by the tokens tau^n(0 1). -/
lemma iter_eq (n : ℕ) : iter (n + 1) = 0 :: flat (tau^[n] [0, 1]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1 + 1) = step (iter (n + 1)) from rfl, ih,
      show 0 :: flat (tau^[n] [0, 1]) = [0] ++ flat (tau^[n] [0, 1]) from rfl, step_append_flat,
      step_flat _ (tauIter_valid n _ valid_start), Function.iterate_succ_apply']
    rfl

/-- Y n: the word of the tokens tau^n(1). -/
def Y (n : ℕ) : List ℕ := flat (tau^[n] [1])

lemma tauIter_zero (n : ℕ) : tau^[n] [0] = [0] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, tau_single]; exact ih

lemma tauIter_one_two (n : ℕ) : tau^[n + 2] [1] = tau^[n] [3] := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, tau_single]
  rfl

lemma tauIter_three_succ (n : ℕ) : tau^[n + 1] [3] = tau^[n] [3] ++ tau^[n] [0, 1] := by
  rw [Function.iterate_succ_apply, tau_single, show tauT 3 = [3] ++ [0, 1] from rfl,
    tauIter_append]

/-- The prefix 0 1 followed by Y n; it is iterate n + 1. -/
def P (n : ℕ) : List ℕ := 0 :: 1 :: Y n

lemma P_length (n : ℕ) : (P n).length = (Y n).length + 2 := by
  simp [P]

/-- Iterate n + 1 is 0 1 Y_n. -/
lemma iter_P (n : ℕ) : iter (n + 1) = P n := by
  rw [iter_eq, show ([0, 1] : List ℕ) = [0] ++ [1] from rfl, tauIter_append, flat_append,
    tauIter_zero]
  rfl

lemma Y_prefix_succ (n : ℕ) : Y n <+: Y (n + 1) := by
  rcases n with _ | _ | n
  · exact ⟨[0], rfl⟩
  · exact ⟨[0], rfl⟩
  · unfold Y
    rw [tauIter_one_two n, show n + 2 + 1 = n + 1 + 2 from rfl, tauIter_one_two (n + 1),
      tauIter_three_succ, flat_append]
    exact prefix_append _ _

lemma Y_prefix {m n : ℕ} (h : m ≤ n) : Y m <+: Y n := by
  induction n, h using Nat.le_induction with
  | base => exact prefix_refl _
  | succ n _ ih => exact ih.trans (Y_prefix_succ n)

lemma Y_length_succ_ge (n : ℕ) : (Y n).length + 1 ≤ (Y (n + 1)).length := by
  rcases n with _ | _ | n
  · decide
  · decide
  · have h : (Y (n + 2 + 1)).length = (Y (n + 2)).length + (flat (tau^[n] [0, 1])).length := by
      unfold Y
      rw [show n + 2 + 1 = n + 1 + 2 from rfl, tauIter_one_two (n + 1), tauIter_three_succ,
        flat_append, length_append, tauIter_one_two n]
    have := flat_length_pos (tau^[n] [0, 1]) (tauIter_ne_nil n _ (by simp))
    show (Y (n + 2)).length + 1 ≤ (Y (n + 2 + 1)).length
    omega

lemma Y_length (n : ℕ) : n + 2 ≤ (Y n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    have := Y_length_succ_ge n
    omega

lemma getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [getD_append _ _ _ _ hi]

lemma P_prefix {m n : ℕ} (h : m ≤ n) : P m <+: P n := by
  obtain ⟨t, ht⟩ := Y_prefix h
  exact ⟨t, by rw [P, P, ← ht]; rfl⟩

/-- P n is a prefix of every iterate from iterate n + 1 on. -/
lemma stable (n m : ℕ) (h : n ≤ m) : P n <+: iter (m + 1) := by
  rw [iter_P]
  exact P_prefix h

lemma W_eq (n i : ℕ) (hi : i < (P n).length) : W i = (P n).getD i 0 := by
  unfold W
  have hi' : i < (P i).length := by have := Y_length i; rw [P_length]; omega
  rw [← getD_prefix (stable i i le_rfl) hi']
  rcases le_total i n with h | h
  · exact getD_prefix (P_prefix h) hi'
  · exact (getD_prefix (P_prefix h) hi).symm

/-! ### The Perron root -/

lemma lam_exists : ∃ x : ℝ, 1.4655 ≤ x ∧ x ≤ 1.4656 ∧ x ^ 3 - x ^ 2 - 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - 1) (Set.Icc 1.4655 1.4656) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.4655 : ℝ) ≤ 1.4656 by norm_num) hc
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := @h 0 (by constructor <;> norm_num)
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root of the token morphism, the root 1.46557... of x^3 - x^2 - 1. -/
noncomputable def lam : ℝ := Classical.choose lam_exists

lemma lam_spec : 1.4655 ≤ lam ∧ lam ≤ 1.4656 ∧ lam ^ 3 - lam ^ 2 - 1 = 0 :=
  Classical.choose_spec lam_exists

/-- The limiting number of letters 0 per letter 1. -/
noncomputable def cc : ℝ := lam ^ 2 / 2

lemma cc_bounds : 1.07384 ≤ cc ∧ cc ≤ 1.074 := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  unfold cc
  constructor <;> nlinarith

lemma lam_sq_sub_bounds : 0.682 ≤ lam ^ 2 - lam ∧ lam ^ 2 - lam ≤ 0.6825 := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  constructor <;> nlinarith

/-! ### Deviation and weight of token lists -/

/-- For a list of tokens, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def g (s : List ℕ) : ℝ := (s.sum : ℝ) - cc * (s.length : ℝ)

/-- For a list of tokens, the number of tokens 0 minus the number of other tokens. -/
noncomputable def ell (s : List ℕ) : ℝ := 2 * (s.count 0 : ℝ) - (s.length : ℝ)

/-- The deviation without its part along ell. -/
noncomputable def gp (s : List ℕ) : ℝ := g s + cc * ell s

lemma g_append (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, sum_append, length_append]
  push_cast
  ring

lemma g_single (k : ℕ) : g [k] = k - cc := by
  simp [g]

lemma counts (s : List ℕ) (hs : Valid s) :
    s.sum = s.count 1 + 2 * s.count 2 + 3 * s.count 3 ∧
      s.length = s.count 0 + s.count 1 + s.count 2 + s.count 3 := by
  induction s with
  | nil => simp
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := valid_cons hs
    obtain ⟨h1, h2⟩ := ih hs'
    interval_cases k <;> simp <;> omega

lemma tau_counts (s : List ℕ) (hs : Valid s) :
    (tau s).count 0 = s.count 0 + s.count 3 ∧ (tau s).count 1 = s.count 3 ∧
      (tau s).count 2 = s.count 1 ∧ (tau s).count 3 = s.count 2 + s.count 3 := by
  induction s with
  | nil => simp [tau]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := valid_cons hs
    obtain ⟨h0, h1, h2, h3⟩ := ih hs'
    rw [tau_cons, count_append, count_append, count_append, count_append]
    interval_cases k <;> simp [tauT] <;> omega

lemma ell_tau (s : List ℕ) (hs : Valid s) : ell (tau s) = ell s := by
  obtain ⟨a0, a1, a2, a3⟩ := tau_counts s hs
  obtain ⟨-, l1⟩ := counts s hs
  obtain ⟨-, l2⟩ := counts (tau s) (tau_valid s)
  unfold ell
  rw [l1, l2, a0, a1, a2, a3]
  push_cast
  ring

lemma ell_iter (j : ℕ) (s : List ℕ) (hs : Valid s) : ell (tau^[j] s) = ell s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ell_tau _ (tauIter_valid j s hs), ih]

lemma ell_single (x : ℕ) : |ell [x]| = 1 := by
  rcases x with _ | x <;> simp [ell]
  norm_num

lemma gp_counts (s : List ℕ) (hs : Valid s) :
    gp s = (1 - 2 * cc) * (s.count 1 : ℝ) + (2 - 2 * cc) * (s.count 2 : ℝ) +
      (3 - 2 * cc) * (s.count 3 : ℝ) := by
  obtain ⟨h1, h2⟩ := counts s hs
  unfold gp g ell
  rw [h1, h2]
  push_cast
  ring

/-- The deviation without its part along ell satisfies the recurrence of the complex pair. -/
lemma gp_rec (s : List ℕ) (hs : Valid s) :
    gp (tau (tau s)) = (1 - lam) * gp (tau s) - (lam ^ 2 - lam) * gp s := by
  obtain ⟨-, -, hp⟩ := lam_spec
  have hv := tau_valid s
  obtain ⟨-, a1, a2, a3⟩ := tau_counts s hs
  obtain ⟨-, b1, b2, b3⟩ := tau_counts (tau s) hv
  rw [gp_counts _ (tau_valid _), gp_counts _ hv, gp_counts _ hs, b1, b2, b3, a1, a2, a3]
  unfold cc
  push_cast
  linear_combination ((s.count 1 : ℝ) * (-1 - lam) + (s.count 2 : ℝ) * (-1 - lam) +
    (s.count 3 : ℝ) * (-2 - lam)) * hp

lemma gp_base (x : ℕ) (hx : x ≤ 3) : |gp [x]| ≤ 1.15 ∧ |gp (tauT x)| ≤ 1.15 * 1.1 := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  have e0 : gp [0] = 0 := by simp [gp, g, ell]; ring
  have e1 : gp [1] = 1 - 2 * cc := by simp [gp, g, ell]; ring
  have e2 : gp [2] = 2 - 2 * cc := by simp [gp, g, ell]; ring
  have e3 : gp [3] = 3 - 2 * cc := by simp [gp, g, ell]; ring
  have e4 : gp [3, 0, 1] = 4 - 4 * cc := by simp [gp, g, ell]; ring
  interval_cases x
  · rw [show tauT 0 = [0] from rfl, e0, abs_zero]
    constructor <;> norm_num
  · rw [show tauT 1 = [2] from rfl, e1, e2, abs_le, abs_le]
    constructor <;> constructor <;> linarith
  · rw [show tauT 2 = [3] from rfl, e2, e3, abs_le, abs_le]
    constructor <;> constructor <;> linarith
  · rw [show tauT 3 = [3, 0, 1] from rfl, e3, e4, abs_le, abs_le]
    constructor <;> constructor <;> linarith

lemma gp_growth : ∀ j, ∀ x, x ≤ 3 →
    |gp (tau^[j] [x])| ≤ 1.15 * 1.1 ^ j ∧ |gp (tau^[j + 1] [x])| ≤ 1.15 * 1.1 ^ (j + 1) := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  obtain ⟨hq1, hq2⟩ := lam_sq_sub_bounds
  intro j
  induction j with
  | zero =>
    intro x hx
    have h := gp_base x hx
    simp only [Function.iterate_zero, id, pow_zero, mul_one, zero_add, pow_one,
      Function.iterate_one, tau_single]
    exact h
  | succ j ih =>
    intro x hx
    refine ⟨(ih x hx).2, ?_⟩
    have hv : Valid (tau^[j] [x]) := tauIter_valid j _ (by intro y hy; simp at hy; omega)
    have e : tau^[j + 1 + 1] [x] = tau (tau (tau^[j] [x])) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have e1 : tau^[j + 1] [x] = tau (tau^[j] [x]) := Function.iterate_succ_apply' _ _ _
    rw [e, gp_rec _ hv, ← e1]
    obtain ⟨h0, h1⟩ := ih x hx
    have hp : 0 ≤ (1.1 : ℝ) ^ j := by positivity
    have hA : (lam - 1) * |gp (tau^[j + 1] [x])| ≤ (lam - 1) * (1.15 * 1.1 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hB : (lam ^ 2 - lam) * |gp (tau^[j] [x])| ≤ (lam ^ 2 - lam) * (1.15 * 1.1 ^ j) :=
      mul_le_mul_of_nonneg_left h0 (by linarith)
    have hB' : (lam ^ 2 - lam) * (1.15 * 1.1 ^ j) ≤ 0.6825 * (1.15 * 1.1 ^ j) :=
      mul_le_mul_of_nonneg_right hq2 (by positivity)
    have e1' : (1.1 : ℝ) ^ (j + 1) = 1.1 ^ j * 1.1 := pow_succ _ _
    have e2' : (1.1 : ℝ) ^ (j + 1 + 1) = 1.1 ^ j * 1.1 * 1.1 := by rw [pow_succ, pow_succ]
    have hC : (lam - 1) * (1.15 * 1.1 ^ (j + 1)) ≤ 0.4656 * (1.15 * 1.1 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc |(1 - lam) * gp (tau^[j + 1] [x]) - (lam ^ 2 - lam) * gp (tau^[j] [x])|
        ≤ |(1 - lam) * gp (tau^[j + 1] [x])| + |(lam ^ 2 - lam) * gp (tau^[j] [x])| := by
          have h := abs_add_le ((1 - lam) * gp (tau^[j + 1] [x]))
            (-((lam ^ 2 - lam) * gp (tau^[j] [x])))
          rwa [← sub_eq_add_neg, abs_neg] at h
      _ = (lam - 1) * |gp (tau^[j + 1] [x])| + (lam ^ 2 - lam) * |gp (tau^[j] [x])| := by
          rw [abs_mul, abs_mul, abs_of_neg (by linarith : 1 - lam < 0), neg_sub,
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ lam ^ 2 - lam)]
      _ ≤ 1.15 * 1.1 ^ (j + 1 + 1) := by
          linarith [hA, hB, hB', hC, e1', e2', hp]

lemma g_growth (j x : ℕ) (hx : x ≤ 3) : |g (tau^[j] [x])| ≤ 2.23 * 1.1 ^ j := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  have h1 := (gp_growth j x hx).1
  have hv : Valid [x] := by intro y hy; simp at hy; omega
  have he : ell (tau^[j] [x]) = ell [x] := ell_iter j [x] hv
  have hs := ell_single x
  have e : g (tau^[j] [x]) = gp (tau^[j] [x]) - cc * ell (tau^[j] [x]) := by
    unfold gp
    ring
  have h3 : (1 : ℝ) ≤ 1.1 ^ j := one_le_pow₀ (by norm_num)
  rw [e, he]
  have h4 := abs_sub (gp (tau^[j] [x])) (cc * ell [x])
  rw [abs_mul, hs, abs_of_pos (by linarith : (0 : ℝ) < cc)] at h4
  linarith

/-! ### Prefixes of token lists -/

noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - cc * (L.count 1 : ℝ)

lemma gL_append (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL, count_append]
  push_cast
  ring

lemma gL_tok (k : ℕ) : gL (tok k) = g [k] := by
  simp [gL, g, tok, count_replicate]

lemma gL_flat (s : List ℕ) : gL (flat s) = g s := by
  induction s with
  | nil => simp [gL, g, flat]
  | cons k s ih =>
    rw [flat_cons, gL_append, gL_tok, ih, show k :: s = [k] ++ s from rfl, g_append]

lemma gL_tok_take (k : ℕ) (hk : k ≤ 3) (r : ℕ) : |gL ((tok k).take r)| ≤ 3 := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  rcases r with _ | r
  · simp [gL]
  · obtain ⟨m, hm, e⟩ : ∃ m, m ≤ 3 ∧ (tok k).take (r + 1) = 1 :: replicate m 0 :=
      ⟨min r k, by omega, by simp [tok, take_replicate]⟩
    have hg : gL (1 :: replicate m 0) = m - cc := by
      simp [gL, count_replicate]
    rw [e, hg, abs_le]
    have h2 : (m : ℝ) ≤ 3 := by exact_mod_cast hm
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    constructor <;> linarith

-- A prefix of a concatenation ends in the first or the second block.
def Bnd (s : List ℕ) (b : ℝ) := ∀ i, |gL (s.take i)| ≤ b

lemma joinB {s t : List ℕ} {a b c : ℝ} (h : Bnd s a) (k : Bnd t b)
    (ha : a ≤ c) (hb : |gL s|+b ≤ c) : Bnd (s++t) c := by
  intro i
  rcases le_total i s.length with hi|hi
  · rw [take_append_of_le_length hi]
    exact (h i).trans ha
  rw [take_append,take_of_length_le hi,gL_append]
  exact (abs_add_le _ _).trans ((add_le_add le_rfl (k _)).trans hb)

-- D bounds a full block and B a prefix. The image of a token contains
-- at most three tokens, so an allowance of 3D suffices for completed blocks.
lemma liftB (j : ℕ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h : ∀ x, x ≤ 3 → Bnd (flat (tau^[j] [x])) B)
    (gD : ∀ x, x ≤ 3 → |g (tau^[j] [x])| ≤ D)
    (x : ℕ) (hx : x ≤ 3) :
    Bnd (flat (tau^[j+1] [x])) (B + 3*D) := by
  have e (s : List ℕ) (hv : Valid s) :
      Bnd (flat (tau^[j] s)) (B+s.length*D) := by
    induction s with
    | nil => intro i;simpa [tauIter_nil,flat,gL] using hB
    | cons k s hs =>
      obtain ⟨hk,hv⟩ := valid_cons hv
      rw [show k::s=[k]++s from rfl,tauIter_append,flat_append,length_append]
      refine joinB (h k hk) (hs hv) ?_ ?_
      · exact le_add_of_nonneg_right (by positivity)
      · rw [gL_flat]
        simp only [length_singleton]
        push_cast
        linarith [gD k hk]
  rw [Function.iterate_succ_apply,tau_single]
  have hlen : ((tauT x).length : ℝ) ≤ 3 := by interval_cases x <;> norm_num [tauT]
  intro i
  exact (e _ (tauT_valid x) i).trans (by gcongr)


lemma block (j x : ℕ) (hx : x ≤ 3) : Bnd (flat (tau^[j] [x])) (67*1.1^j) := by
  induction j generalizing x with
  | zero =>
    intro i
    simp only [Function.iterate_zero_apply,flat,flatMap_singleton]
    linarith [gL_tok_take x hx i]
  | succ j ih =>
    intro i
    have hp : (0:ℝ) ≤ 1.1^j := by positivity
    rw [pow_succ]
    linarith [liftB j (67*1.1^j) (2.23*1.1^j) (by positivity) (by positivity)
      ih (g_growth j) x hx i]

lemma Y_two_eq (J : ℕ) : Y (J + 2) = flat (tau^[J] [3]) := by
  unfold Y
  rw [tauIter_one_two]

lemma word_prefix_bound (J N : ℕ) (_hN : N ≤ (P (J + 2)).length) :
    |gL ((P (J + 2)).take N)| ≤ 67 * 1.1 ^ J + 4 := by
  obtain ⟨h1,h2⟩ := cc_bounds
  rw [P,Y_two_eq]
  have h0 : Bnd [0,1] 1 := by
    rintro (_|_|n) <;> norm_num [gL,abs_le]
    constructor <;> linarith
  have hp : (0:ℝ) ≤ 1.1^J := by positivity
  exact joinB h0 (block J 3 (by decide)) (by linarith)
    (by simp [gL];rw [abs_of_neg (by linarith : 1-cc<0)];linarith) N

/-! ### The length of the words Y -/

/-- The weight of a token: 0 for the token 0 and lam^(k-1) for the token k >= 1. -/
noncomputable def wt (k : ℕ) : ℝ := if k = 0 then 0 else lam ^ (k - 1)

/-- The weight of a token list; tau multiplies it by lam. -/
noncomputable def Phi (s : List ℕ) : ℝ := (s.map wt).sum

lemma Phi_append (u v : List ℕ) : Phi (u ++ v) = Phi u + Phi v := by
  simp [Phi]

lemma Phi_tau (s : List ℕ) (hs : Valid s) : Phi (tau s) = lam * Phi s := by
  obtain ⟨-, -, hp⟩ := lam_spec
  induction s with
  | nil => simp [Phi, tau]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := valid_cons hs
    rw [tau_cons, Phi_append, ih hs', show k :: s = [k] ++ s from rfl, Phi_append, mul_add]
    congr 1
    interval_cases k <;> simp [Phi, tauT, wt] <;>
      first | ring1 | linear_combination (-1 : ℝ) * hp

lemma Phi_iter (J : ℕ) : Phi (tau^[J] [3]) = lam ^ (J + 2) := by
  induction J with
  | zero => simp [Phi, wt]
  | succ J ih =>
    rw [Function.iterate_succ_apply', Phi_tau _ (tauIter_valid J _ valid_three), ih, pow_succ]
    ring

lemma length_ge_Phi (s : List ℕ) (hs : Valid s) : 1.86 * Phi s ≤ ((flat s).length : ℝ) := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  induction s with
  | nil => simp [Phi, flat]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := valid_cons hs
    rw [flat_cons, length_append, show k :: s = [k] ++ s from rfl, Phi_append]
    push_cast
    have := ih hs'
    have hk' : 1.86 * Phi [k] ≤ ((tok k).length : ℝ) := by
      interval_cases k <;> norm_num [Phi,wt,tok] <;> nlinarith
    linarith

lemma Y_length_ge (J : ℕ) : 1.86 * lam ^ (J + 2) ≤ ((Y (J + 2)).length : ℝ) := by
  rw [Y_two_eq, ← Phi_iter J]
  exact length_ge_Phi _ (tauIter_valid J _ valid_three)

lemma P_length_mono {m n : ℕ} (h : m ≤ n) : (P m).length ≤ (P n).length :=
  (P_prefix h).length_le

/-! ### Counting along the fixed point -/

lemma P_letters (n : ℕ) : ∀ x ∈ P n, x ≤ 1 := by
  intro x hx
  simp only [P, Y, mem_cons] at hx
  rcases hx with hx | hx | hx
  · omega
  · omega
  · simp only [flat, mem_flatMap, tok, mem_cons, mem_replicate] at hx
    obtain ⟨k, -, hk⟩ := hx
    omega

lemma W_le (i : ℕ) : W i ≤ 1 := by
  have hi : i < (P i).length := by have := Y_length i; rw [P_length]; omega
  rw [W_eq i i hi, getD_eq_getElem _ _ hi]
  exact P_letters _ _ (getElem_mem hi)

/-- Z(N): the number of letters 0 among the first N letters of W. -/
noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma Z_succ (N : ℕ) : Z (N + 1) = Z N + if W N = 0 then 1 else 0 := Nat.count_succ _ _

lemma O_succ (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma counts_eq (n N : ℕ) (hN : N ≤ (P n).length) :
    Z N = ((P n).take N).count 0 ∧ O N = ((P n).take N).count 1 := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    have hN' : N < (P n).length := by omega
    have hW : W N = (P n)[N] := by rw [W_eq n N hN', getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Z_succ, O_succ, h1, h2, take_add_one, getElem?_eq_getElem hN',
      count_append, count_append, hW]
    simp [count_singleton]

/-- D(N) = Z(N) - c O(N) is the deviation over the first N letters of W. -/
noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - cc * (O N : ℝ)

lemma D_eq (n N : ℕ) (hN : N ≤ (P n).length) : D N = gL ((P n).take N) := by
  obtain ⟨h1, h2⟩ := counts_eq n N hN
  simp [D, gL, h1, h2]

lemma O_add_Z (N : ℕ) : O N + Z N = N := by
  induction N with
  | zero => simp [O, Z]
  | succ N ih =>
    rw [O_succ, Z_succ]
    have := W_le N
    split_ifs <;> omega

lemma pow_bound (J : ℕ) (hJ : 17 ≤ J) : 123 * 1.1 ^ J + 8 < lam ^ J := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  induction J, hJ using Nat.le_induction with
  | base =>
    have : (1.4655 : ℝ) ^ 17 ≤ lam ^ 17 := pow_le_pow_left₀ (by norm_num) hl1 17
    norm_num at this ⊢
    linarith
  | succ J hJ ih =>
    rw [pow_succ, pow_succ]
    have hp : 0 ≤ lam ^ J := by positivity
    nlinarith

lemma P18_length : (P 18).length = 2469 := by decide +kernel

lemma lam_pow_succ_ge (J : ℕ) : 1.4655 * lam ^ J ≤ lam ^ (J + 1) := by
  obtain ⟨hl1, -, -⟩ := lam_spec
  have hp : 0 ≤ lam ^ J := by positivity
  rw [pow_succ]
  nlinarith

lemma level_real (J : ℕ) (L N : ℝ) (hL : 1.86 * lam ^ (J + 1) ≤ L) (hLN : L + 1 < N) :
    2.7258 * lam ^ J < N := by
  obtain ⟨hl1, -, -⟩ := lam_spec
  have h2 := lam_pow_succ_ge J
  have hp : 0 ≤ lam ^ J := by positivity
  linarith

/-- For N > 2469 there is a level J >= 17 with 2.7258 lam^J < N and |D(N)| <= 67 1.1^J + 4. -/
lemma level (N : ℕ) (hN : 2469 < N) :
    ∃ J, 17 ≤ J ∧ 2.7258 * lam ^ J < (N : ℝ) ∧ |D N| ≤ 67 * 1.1 ^ J + 4 := by
  have hex : ∃ J, N ≤ (P (J + 2)).length :=
    ⟨N, by have := Y_length (N + 2); rw [P_length]; omega⟩
  classical
  have hJN : N ≤ (P (Nat.find hex + 2)).length := Nat.find_spec hex
  have h18 := P18_length
  have hJ17 : 17 ≤ Nat.find hex := by
    by_contra h
    have := P_length_mono (show Nat.find hex + 2 ≤ 18 by omega)
    omega
  have hmin : (P (Nat.find hex + 1)).length < N := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 2 = Nat.find hex + 1 by omega] at this
    omega
  have hlen := Y_length_ge (Nat.find hex - 1)
  rw [show Nat.find hex - 1 + 2 = Nat.find hex + 1 by omega] at hlen
  rw [P_length] at hmin
  refine ⟨Nat.find hex, hJ17, ?_, ?_⟩
  · exact level_real _ _ _ hlen
      (by exact_mod_cast (show (Y (Nat.find hex + 1)).length + 1 < N by omega))
  · rw [D_eq (Nat.find hex + 2) N hJN]
    exact word_prefix_bound _ N hJN

/-- Over every prefix of W longer than 2469 letters, |D| < N / 5. -/
lemma D_small (N : ℕ) (hN : 2469 < N) : |D N| < (N : ℝ) / 5 := by
  obtain ⟨J, hJ, hNr, hD⟩ := level N hN
  have hp := pow_bound J hJ
  linarith

/-- |D(N)|^2 <= 100000 N for sufficiently large N. -/
lemma D_sq (N : ℕ) (h : 2470 ≤ N) : D N ^ 2 ≤ 100000 * N := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  obtain ⟨J, hJ, hNr, hD⟩ := level N h
  have hp : 0 ≤ (1.1 : ℝ) ^ J := by positivity
  have h1 : D N ^ 2 ≤ (67 * 1.1 ^ J + 4) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have h2 : ((1.1 : ℝ) ^ J) ^ 2 ≤ lam ^ J := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) J
  have h3 : (1 : ℝ) ≤ 1.1 ^ J := one_le_pow₀ (by norm_num)
  have h4 : (67 * 1.1 ^ J + 4) ^ 2 ≤ 5041 * ((1.1 : ℝ) ^ J) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by positivity : (0 : ℝ) ≤ 552 * 1.1 ^ J + 16)]
  have hlp : 0 ≤ lam ^ J := by positivity
  clear hD
  linarith

/-! ### The positions of 0 -/

/-- The limit, (1 + c)/c = 1 + 2/lam^2 = 2 lam - 1 = 1.93114... -/
noncomputable def m0 : ℝ := (1 + cc) / cc

lemma m0_bounds : 1.931 ≤ m0 ∧ m0 ≤ 1.9313 := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  have hc : 0 < cc := by linarith
  unfold m0
  constructor
  · rw [le_div_iff₀ hc]
    linarith
  · rw [div_le_iff₀ hc]
    linarith

lemma zeros_infinite : (Set.ofPred (fun i => W i = 0)).Infinite := by
  intro hf
  let N := 10 * hf.toFinset.card + 20000
  have hc : Z N ≤ hf.toFinset.card := Nat.count_le_card (p := fun i => W i = 0) hf N
  have hN : 10 * (Z N : ℝ) + 20000 ≤ N := by
    exact_mod_cast (show 10 * Z N + 20000 ≤ N by omega)
  have hs : (O N : ℝ) + Z N = N := by exact_mod_cast O_add_Z N
  have h := (abs_lt.mp (D_small N (by omega))).1
  unfold D at h
  linarith only [hs, hN, h, Nat.cast_nonneg (α := ℝ) (O N),
    mul_le_mul_of_nonneg_right cc_bounds.1 (Nat.cast_nonneg (O N))]

lemma a_spec (n : ℕ) (hn : 1 ≤ n) : Z (a n) = n ∧ O (a n) = a n - n := by
  have hx : Z (a n) = n := (Nat.count_nth_succ_of_infinite zeros_infinite (n - 1)).trans
    (Nat.sub_add_cancel hn)
  have := O_add_Z (a n)
  exact ⟨hx, by omega⟩

/-- At the n-th 0, m n - a(n) = D/c. -/
lemma a_dev (n : ℕ) (hn : 1 ≤ n) : m0 * n - a n = D (a n) / cc := by
  obtain ⟨hc1, -⟩ := cc_bounds
  have hc : cc ≠ 0 := by linarith
  obtain ⟨hZ, hO⟩ := a_spec n hn
  have hle : n ≤ a n := by have := O_add_Z (a n); omega
  unfold D m0
  rw [hZ, hO]
  push_cast [hle]
  field_simp
  ring

/-- A linear scan of a word, checking 10000 (t + 1) < 29310 Z(t + 1) at each letter 0. -/
def chk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, z =>
    if x = 0 then decide (10000 * (t + 1) < 29310 * (z + 1)) && chk l (t + 1) (z + 1)
    else chk l (t + 1) z

lemma chk_spec : ∀ (L : List ℕ) (t z : ℕ), chk L t z = true →
    ∀ i < L.length, L.getD i 0 = 0 →
      10000 * (t + i + 1) < 29310 * (z + (L.take (i + 1)).count 0) := by
  intro L
  induction L with
  | nil => simp
  | cons x l ih =>
    intro t z h i hi hx
    by_cases e : x = 0 <;> simp [chk,e] at h <;> rcases i with _|i <;>
      simp [e,take_succ_cons] at hi hx ⊢
    · exact h.1
    · have := ih (t+1) (z+1) h.2 i hi hx
      omega
    · have := ih (t+1) z h i hi hx
      omega

lemma chk_word : chk (P 18) 0 0 = true := by decide +kernel

lemma bound_small (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 2469) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := m0_bounds
  let t := Nat.nth (fun i => W i = 0) (n - 1)
  have ht : t+1=a n := rfl
  have hlen := P18_length
  have hc := chk_spec (P 18) 0 0 chk_word t (by omega)
    (by rw [← W_eq 18 t (by omega)];exact Nat.nth_mem_of_infinite zeros_infinite _)
  simp only [zero_add,← (counts_eq 18 (a n) (by omega)).1,ht,(a_spec n hn).1] at hc
  have hle : n ≤ a n := by have := O_add_Z (a n); have := (a_spec n hn).1;omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc' : (10000 : ℝ) * (a n) < 29310 * n := by
    exact_mod_cast hc
  have hle' : (n : ℝ) ≤ a n := by exact_mod_cast hle
  have h1 : (a n : ℝ) / n < 2.931 := by
    rw [div_lt_iff₀ hnpos]
    linarith
  have h2 : 1 ≤ (a n : ℝ) / n := by
    rw [le_div_iff₀ hnpos]
    linarith
  constructor <;> linarith

lemma bound_large (n : ℕ) (hn : 1 ≤ n) (ha : 2469 < a n) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right m0_bounds.2 hp.le
  have hc : 1 ≤ cc := by linarith [cc_bounds.1]
  have h : |m0 * n - a n| < (a n : ℝ) / 4 := by
    rw [a_dev n hn, abs_div, abs_of_pos (show 0 < cc by linarith), div_lt_iff₀ (by linarith)]
    linarith [D_small _ ha, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (a n) : (0 : ℝ) ≤ a n)]
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  rw [show m0 - (a n : ℝ) / n = (m0 * n - a n) / n by field_simp,
    lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

end OMA.S_oeis_a288695

open OMA.S_oeis_a288695 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288695.main := by
  obtain ⟨hm1, hm2⟩ := m0_bounds
  obtain ⟨hc1, hc2⟩ := cc_bounds
  have hc : 0 < cc := by linarith
  have hbound : ∀ n : ℕ, 1 ≤ n → -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
    intro n hn
    exact (le_or_gt (a n) 2469).elim (bound_small n hn) (bound_large n hn)
  refine ⟨m0, ⟨by linarith, by linarith⟩, ?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (100000 * 3 / cc ^ 2)).sqrt
  rw [Real.sqrt_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 2470] with n hnLarge
  have hn : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hZ, hO⟩ := a_spec n hn
  have hle : n ≤ a n := by have := O_add_Z (a n); omega
  have hsq := D_sq (a n) (le_trans hnLarge hle)
  have hb := hbound n hn
  have ha3 : (a n : ℝ) ≤ 3 * n := by
    have h1 : (a n : ℝ) / n < 2.9314 := by linarith [hb.1]
    rw [div_lt_iff₀ hnpos] at h1
    linarith
  have hdev := a_dev n hn
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have e : (a n : ℝ) / n - m0 = -(D (a n) / cc) / n := by
    rw [← hdev]
    field_simp
    ring
  have key : ((a n : ℝ) / n - m0) ^ 2 = D (a n) ^ 2 / (cc ^ 2 * n ^ 2) := by
    rw [e]
    field_simp
  rw [key, div_le_div_iff₀ (by positivity) hnpos]
  have hD3 := hsq.trans (mul_le_mul_of_nonneg_left ha3 (by norm_num))
  have e2 : 100000 * 3 / cc ^ 2 * (cc ^ 2 * (n : ℝ) ^ 2) = 100000 * 3 * n ^ 2 := by
    field_simp
  rw [e2]
  nlinarith [hD3, hnpos]
