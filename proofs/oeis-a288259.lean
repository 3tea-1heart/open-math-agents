import OMAStatements.S_oeis_a288259

namespace OMA.S_oeis_a288259

open Filter Topology List





/-! ### One pass -/

/-- Induction along the cases of `step`. -/
theorem step_rec {P : List ℕ → Prop} (h0 : P []) (h00 : ∀ l, P l → P (0 :: 0 :: l))
    (h1 : ∀ l, P l → P (1 :: l)) (hz : P [0])
    (hzy : ∀ y l, P ((y + 1) :: l) → P (0 :: (y + 1) :: l))
    (hx : ∀ x l, P l → P ((x + 2) :: l)) : ∀ u, P u := by
  let rec go : ∀ u, P u
    | [] => h0
    | 0::0::l => h00 l (go l)
    | 1::l => h1 l (go l)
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

/-- The images of the tokens: 10 -> 1000, 100 -> 10000.10, 1000 -> 10000.100,
10000 -> 10000.1000.10. -/
def tauT : ℕ → List ℕ
  | 1 => [3]
  | 2 => [4, 1]
  | 3 => [4, 2]
  | _ => [4, 3, 1]

/-- The token morphism. -/
def tau (s : List ℕ) : List ℕ := s.flatMap tauT

/-- All tokens are 1, 2, 3 or 4. -/
def Valid (s : List ℕ) : Prop := ∀ k ∈ s, 1 ≤ k ∧ k ≤ 4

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
  rcases k with _ | _ | _ | _ | k <;> simp [tauT] at hx <;> omega

lemma tau_valid (s : List ℕ) : Valid (tau s) := by
  intro x hx
  simp only [tau, mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact tauT_valid k x hk

lemma valid_cons {k : ℕ} {s : List ℕ} (h : Valid (k :: s)) : (1 ≤ k ∧ k ≤ 4) ∧ Valid s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma valid_single {x : ℕ} (hx : 1 ≤ x ∧ x ≤ 4) : Valid [x] := by
  intro y hy
  simp at hy
  subst hy
  exact hx

lemma step_append_flat (u s : List ℕ) : step (u ++ flat s) = step u ++ step (flat s) := by
  rcases s with _ | ⟨j, s⟩
  · rw [show flat [] = [] from rfl, append_nil, show step [] = [] from rfl,
      append_nil]
  · rw [flat_cons, show tok j ++ flat s = 1 :: (replicate j 0 ++ flat s) from rfl,
      step_cut]

lemma step_tok (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 4) : step (tok k) = flat (tauT k) := by
  obtain ⟨h1, h4⟩ := hk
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

lemma tauIter_nil (n : ℕ) : tau^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma flat_length_pos (s : List ℕ) (hs : s ≠ []) : 1 ≤ (flat s).length := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [flat_cons, length_append]
    simp [tok]
    omega

lemma tauT_ne_nil (k : ℕ) : tauT k ≠ [] := by
  rcases k with _ | _ | _ | _ | k <;> simp [tauT]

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

/-! ### The iterates -/

/-- T n: the tokens of iterate n after its first two letters. -/
def T : ℕ → List ℕ
  | 0 => []
  | n + 1 => 1 :: tau (T n)

lemma T_valid (n : ℕ) : Valid (T n) := by
  cases n with
  | zero => intro x hx; simp [T] at hx
  | succ n =>
    intro x hx
    simp only [T, mem_cons] at hx
    rcases hx with hx | hx
    · omega
    · exact tau_valid _ x hx

/-- Iterate n is 00 followed by the tokens T n. -/
lemma iter_eq (n : ℕ) : iter n = [0, 0] ++ flat (T n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1) = step (iter n) from rfl, ih, step_append_flat,
      step_flat _ (T_valid n)]
    rfl

lemma T_succ (n : ℕ) : T (n + 1) = T n ++ tau^[n] [1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : T (n + 1 + 1) = 1 :: tau (T (n + 1)) := rfl
    rw [h1]
    conv_lhs => rw [ih]
    rw [tau_append, Function.iterate_succ_apply']
    rfl

lemma iter_prefix_succ (n : ℕ) : iter n <+: iter (n + 1) := by
  rw [iter_eq, iter_eq, T_succ, flat_append, ← append_assoc]
  exact prefix_append _ _

lemma iter_prefix {m n : ℕ} (h : m ≤ n) : iter m <+: iter n := by
  induction n, h using Nat.le_induction with
  | base => exact prefix_refl _
  | succ n _ ih => exact ih.trans (iter_prefix_succ n)

lemma iter_length (n : ℕ) : n + 2 ≤ (iter n).length := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    have h : (iter (n + 1)).length = (iter n).length + (flat (tau^[n] [1])).length := by
      rw [iter_eq, iter_eq, T_succ, flat_append, length_append, length_append,
        length_append]
      ring
    have := flat_length_pos _ (tauIter_ne_nil n [1] (by simp))
    omega

lemma getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [getD_append _ _ _ _ hi]

lemma W_eq (m i : ℕ) (hi : i < (iter m).length) : W i = (iter m).getD i 0 := by
  unfold W
  rcases le_total (i + 1) m with h | h
  · exact getD_prefix (iter_prefix h) (by have := iter_length (i + 1); omega)
  · exact (getD_prefix (iter_prefix h) hi).symm

/-! ### The Perron root -/

lemma lam_exists : ∃ x : ℝ, 2.1303 ≤ x ∧ x ≤ 2.1304 ∧ x ^ 3 - x ^ 2 - x - 3 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - x - 3) (Set.Icc 2.1303 2.1304) := by
    fun_prop
  have h := intermediate_value_Icc (show (2.1303 : ℝ) ≤ 2.1304 by norm_num) hc
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := @h 0 (by constructor <;> norm_num)
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root of the token morphism, 2.13039... -/
noncomputable def lam : ℝ := Classical.choose lam_exists

lemma lam_spec : 2.1303 ≤ lam ∧ lam ≤ 2.1304 ∧ lam ^ 3 - lam ^ 2 - lam - 3 = 0 :=
  Classical.choose_spec lam_exists

/-- The limiting number of letters 0 per letter 1. -/
noncomputable def cc : ℝ := (lam ^ 2 + 1) / 2

lemma cc_bounds : 2.76908 ≤ cc ∧ cc ≤ 2.76931 := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  unfold cc
  constructor <;> nlinarith

/-- The coefficients of the quadratic form. -/
noncomputable def pp : ℝ := lam - 1

/-- The squared modulus of the two complex eigenvalues. -/
noncomputable def qq : ℝ := lam ^ 2 - lam - 1

lemma pq_bounds : 1.1303 ≤ pp ∧ pp ≤ 1.1304 ∧ 1.4077 ≤ qq ∧ qq ≤ 1.4084 := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  unfold pp qq
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

/-! ### Deviation of token lists -/

/-- For a list of tokens, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def g (s : List ℕ) : ℝ := (s.sum : ℝ) - cc * (s.length : ℝ)

lemma g_append (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, sum_append, length_append]
  push_cast
  ring

lemma g_single (k : ℕ) : g [k] = k - cc := by
  simp [g]

lemma g_rec (s : List ℕ) (hs : Valid s) :
    g (tau (tau (tau s))) = -pp * g (tau (tau s)) - qq * g (tau s) := by
  obtain ⟨-, -, hp⟩ := lam_spec
  induction s with
  | nil => simp [tau,g]
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := valid_cons hs
    have eq : g (tau (tau (tau [x]))) = -pp * g (tau (tau [x])) - qq * g (tau [x]) := by
      obtain ⟨a,b⟩ := hx
      interval_cases x <;> norm_num [g,tau,tauT,cc ,pp,qq]
      · linear_combination (-1-lam/2)*hp
      · linear_combination (-2-lam)*hp
      · linear_combination (-5/2-lam)*hp
      · linear_combination (-3-3*lam/2)*hp
    rw [show x::s=[x]++s from rfl]
    simp only [tau_append,g_append]
    linear_combination eq + ih hs

/-! ### The quadratic form -/

/-- u x j: the deviation of tau^(j+1)(x). -/
noncomputable def u (x j : ℕ) : ℝ := g (tau^[j + 1] [x])

/-- The quadratic form along the deviations. -/
noncomputable def E (x j : ℕ) : ℝ := u x (j + 1) ^ 2 + pp * u x (j + 1) * u x j + qq * u x j ^ 2

lemma u_rec (x j : ℕ) (hx : 1 ≤ x ∧ x ≤ 4) :
    u x (j + 2) = -pp * u x (j + 1) - qq * u x j := by
  have hv : Valid (tau^[j] [x]) := tauIter_valid j _ (valid_single hx)
  have e3 : tau^[j + 2 + 1] [x] = tau (tau (tau (tau^[j] [x]))) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply']
  have e2 : tau^[j + 1 + 1] [x] = tau (tau (tau^[j] [x])) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  have e1 : tau^[j + 1] [x] = tau (tau^[j] [x]) := Function.iterate_succ_apply' _ _ _
  unfold u
  rw [e3, e2, e1, g_rec _ hv]

lemma E_succ (x j : ℕ) (hx : 1 ≤ x ∧ x ≤ 4) : E x (j + 1) = qq * E x j := by
  unfold E
  rw [show j + 1 + 1 = j + 2 from rfl, u_rec x j hx]
  ring

/-- The form is positive definite: it bounds the square of its second argument. -/
lemma E_ge (x j : ℕ) : 1.088 * u x j ^ 2 ≤ E x j := by
  obtain ⟨hp1, hp2, hq1, hq2⟩ := pq_bounds
  unfold E
  have h : u x (j + 1) ^ 2 + pp * u x (j + 1) * u x j + qq * u x j ^ 2 =
      (u x (j + 1) + pp / 2 * u x j) ^ 2 + (qq - pp ^ 2 / 4) * u x j ^ 2 := by ring
  rw [h]
  have h2 : 1.088 ≤ qq - pp ^ 2 / 4 := by nlinarith
  have h3 : 0 ≤ u x j ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg (u x (j + 1) + pp / 2 * u x j)]

lemma E_nonneg (x j : ℕ) : 0 ≤ E x j := by
  have := E_ge x j
  have h3 : 0 ≤ u x j ^ 2 := sq_nonneg _
  linarith

lemma E_zero (x : ℕ) (hx : 1 ≤ x ∧ x ≤ 4) : E x 0 ≤ 1.66 := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  obtain ⟨hp1, hp2, hq1, hq2⟩ := pq_bounds
  obtain ⟨h1, h4⟩ := hx
  have hab : |u x 0| ≤ 0.54 ∧ |u x 1| ≤ 0.85 := by
    unfold u
    have e10 : g [3] = 3 - cc := by simp [g]
    have e11 : g [4, 1] = 5 - 2 * cc := by simp [g]; ring
    have e20 : g [4, 2] = 6 - 2 * cc := by simp [g]; ring
    have e21 : g [4, 3, 1, 3] = 11 - 4 * cc := by simp [g]; ring
    have e30 : g [4, 3, 1, 4, 1] = 13 - 5 * cc := by simp [g]; ring
    have e31 : g [4, 3, 1, 4, 2, 3] = 17 - 6 * cc := by simp [g]; ring
    have e40 : g [4, 3, 1, 3] = 11 - 4 * cc := e21
    have e41 : g [4, 3, 1, 4, 2, 3] = 17 - 6 * cc := e31
    have e00 : g [6] = 6 - cc := by simp [g]
    interval_cases x
    · rw [show tau^[0 + 1] [1] = [3] from rfl, show tau^[1 + 1] [1] = [4, 2] from rfl, e10, e20,
        abs_le, abs_le]
      constructor <;> constructor <;> linarith
    · rw [show tau^[0 + 1] [2] = [4, 1] from rfl, show tau^[1 + 1] [2] = [4, 3, 1, 3] from rfl,
        e11, e21, abs_le, abs_le]
      constructor <;> constructor <;> linarith
    · rw [show tau^[0 + 1] [3] = [4, 2] from rfl, show tau^[1 + 1] [3] = [4, 3, 1, 4, 1] from rfl,
        e20, e30, abs_le, abs_le]
      constructor <;> constructor <;> linarith
    · rw [show tau^[0 + 1] [4] = [4, 3, 1] from rfl,
        show tau^[1 + 1] [4] = [4, 3, 1, 4, 2, 3] from rfl, abs_le, abs_le]
      have e4a : g [4, 3, 1] = 8 - 3 * cc := by simp [g]; ring
      rw [e4a, e31]
      constructor <;> constructor <;> linarith
  obtain ⟨ha, hb⟩ := hab
  unfold E
  have hsq0 : u x 0 ^ 2 ≤ 0.54 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hsq1 : u x (0 + 1) ^ 2 ≤ 0.85 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hprod : pp * u x (0 + 1) * u x 0 ≤ 1.1304 * (0.85 * 0.54) := by
    have h1' : |pp * u x (0 + 1) * u x 0| ≤ 1.1304 * (0.85 * 0.54) := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < pp)]
      have := mul_le_mul hb ha (abs_nonneg _) (by norm_num)
      nlinarith [abs_nonneg (u x (0 + 1)), abs_nonneg (u x 0)]
    exact le_trans (le_abs_self _) h1'
  have hqt : qq * u x 0 ^ 2 ≤ 1.4084 * 0.54 ^ 2 := by
    have := sq_nonneg (u x 0)
    nlinarith
  norm_num at hsq0 hsq1 hprod hqt ⊢
  linarith

lemma E_le (x j : ℕ) (hx : 1 ≤ x ∧ x ≤ 4) : E x j ≤ 1.66 * 1.69 ^ j := by
  obtain ⟨hp1, hp2, hq1, hq2⟩ := pq_bounds
  induction j with
  | zero => simpa using E_zero x hx
  | succ j ih =>
    rw [E_succ x j hx, pow_succ]
    have h0 := E_nonneg x j
    have hp : 0 ≤ (1.69 : ℝ) ^ j := by positivity
    nlinarith

lemma u_bound (x j : ℕ) (hx : 1 ≤ x ∧ x ≤ 4) : |u x j| ≤ 1.25 * 1.3 ^ j := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  have h1 := E_ge x j
  have h2 := E_le x j hx
  have e : (1.25 * (1.3 : ℝ) ^ j) ^ 2 = 1.5625 * 1.69 ^ j := by
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  rw [e]
  have hp : 0 ≤ (1.69 : ℝ) ^ j := by positivity
  nlinarith

/-- The deviation of tau^J(x) grows by at most 1.3 per level. -/
lemma g_growth (J x : ℕ) (hx : 1 ≤ x ∧ x ≤ 4) : |g (tau^[J] [x])| ≤ 1.8 * 1.3 ^ J := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  rcases J with _ | J
  · simp only [Function.iterate_zero, id, g_single, pow_zero, mul_one]
    obtain ⟨h1, h4⟩ := hx
    have : (x : ℝ) ≤ 4 := by exact_mod_cast h4
    have h1' : (1 : ℝ) ≤ x := by exact_mod_cast h1
    rw [abs_le]
    constructor <;> linarith
  · have h := u_bound x J hx
    unfold u at h
    have hp : 0 ≤ (1.3 : ℝ) ^ J := by positivity
    rw [pow_succ]
    nlinarith

/-! ### Prefixes of token lists -/

noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - cc * (L.count 1 : ℝ)

lemma gL_append (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL, count_append]
  push_cast
  ring

lemma gL_tok (k : ℕ) : gL (tok k) = g [k] := by
  simp [gL, g, tok, count_replicate]

lemma gL_tok_take (k : ℕ) (hk : k ≤ 4) (r : ℕ) : |gL ((tok k).take r)| ≤ 4 := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  rcases r with _ | r
  · simp [gL]
  · obtain ⟨m, hm, e⟩ : ∃ m, m ≤ 4 ∧ (tok k).take (r + 1) = 1 :: replicate m 0 :=
      ⟨min r k, by omega, by simp [tok, take_replicate]⟩
    have hg : gL (1 :: replicate m 0) = m - cc := by
      simp [gL, count_replicate]
    rw [e, hg, abs_le]
    have h2 : (m : ℝ) ≤ 4 := by exact_mod_cast hm
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    constructor <;> linarith

lemma gL_flat (s : List ℕ) : gL (flat s) = g s := by
  induction s with
  | nil => simp [gL,flat,g]
  | cons x s ih =>
    rw [show x::s=[x]++s from rfl,flat_append,gL_append,ih,g_append]
    simp [flat,gL_tok]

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
    (h : ∀ x, 1 ≤ x ∧ x ≤ 4 → Bnd (flat (tau^[j] [x])) B)
    (gD : ∀ x, 1 ≤ x ∧ x ≤ 4 → |g (tau^[j] [x])| ≤ D)
    (x : ℕ) (hx : 1 ≤ x ∧ x ≤ 4) :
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
  have hlen : ((tauT x).length : ℝ) ≤ 3 := by obtain ⟨h1,h2⟩ := hx; interval_cases x <;> norm_num [tauT]
  intro i
  exact (e _ (tauT_valid x) i).trans (by gcongr)


lemma block (j x : ℕ) (hx : 1 ≤ x ∧ x ≤ 4) : Bnd (flat (tau^[j] [x])) (18*1.3^j) := by
  induction j generalizing x with
  | zero =>
    intro i
    simp only [Function.iterate_zero_apply,flat,flatMap_singleton]
    linarith [gL_tok_take x hx.2 i]
  | succ j ih =>
    intro i
    have hp : (0:ℝ) ≤ 1.3^j := by positivity
    rw [pow_succ]
    linarith [liftB j (18*1.3^j) (1.8*1.3^j) (by positivity) (by positivity)
      ih (g_growth j) x hx i]

lemma g_T (J : ℕ) : |g (T J)| ≤ 6 * (1.3 ^ J - 1) := by
  induction J with
  | zero => simp [T, g]
  | succ J ih =>
    rw [T_succ, g_append]
    have h := g_growth J 1 (by norm_num)
    have := abs_add_le (g (T J)) (g (tau^[J] [1]))
    rw [pow_succ]
    linarith

lemma word_prefix_bound (J N : ℕ) (_hN : N ≤ (iter J).length) :
    |gL ((iter J).take N)| ≤ 24 * 1.3 ^ J + 6 := by
  have h (j : ℕ) : Bnd (flat (T j)) (24*1.3^j) := by
    induction j with
    | zero => norm_num [Bnd,T,flat,gL]
    | succ j ih =>
      have hp : (0:ℝ) ≤ 1.3^j := by positivity
      rw [T_succ,flat_append,pow_succ]
      refine joinB ih (block j 1 (by decide)) (by linarith) ?_
      rw [gL_flat]
      linarith [g_T j]
  rw [iter_eq]
  have h0 : Bnd [0,0] 2 := by rintro (_|_|n) <;> norm_num [gL]
  have hp : (0:ℝ) ≤ 1.3^J := by positivity
  exact joinB h0 (h J) (by linarith) (by norm_num [gL];linarith) N

/-! ### The length of the iterates -/

/-- The weight of a token: 1, (lam^2 - 1)/2, lam, (lam^2 + 1)/2 for the tokens 1, 2, 3, 4. -/
noncomputable def wt (k : ℕ) : ℝ :=
  if k = 1 then 1 else if k = 2 then (lam ^ 2 - 1) / 2 else if k = 3 then lam else (lam ^ 2 + 1) / 2

/-- The weight of a token list; tau multiplies it by lam. -/
noncomputable def Phi (s : List ℕ) : ℝ := (s.map wt).sum

lemma Phi_append (u v : List ℕ) : Phi (u ++ v) = Phi u + Phi v := by
  simp [Phi]

lemma Phi_tau (s : List ℕ) (hs : Valid s) : Phi (tau s) = lam * Phi s := by
  obtain ⟨-, -, hp⟩ := lam_spec
  induction s with
  | nil => simp [Phi, tau]
  | cons k s ih =>
    obtain ⟨⟨hk1, hk4⟩, hs'⟩ := valid_cons hs
    rw [tau_cons, Phi_append, ih hs', show k :: s = [k] ++ s from rfl, Phi_append, mul_add]
    congr 1
    interval_cases k <;> simp [Phi, tauT, wt] <;>
      first | ring1 | linear_combination (-1 / 2 : ℝ) * hp

lemma Phi_iter (J : ℕ) : Phi (tau^[J] [1]) = lam ^ J := by
  induction J with
  | zero => simp [Phi, wt]
  | succ J ih =>
    rw [Function.iterate_succ_apply', Phi_tau _ (tauIter_valid J _ (valid_single (by norm_num))),
      ih, pow_succ]
    ring

lemma length_ge_Phi (s : List ℕ) (hs : Valid s) : 1.69 * Phi s ≤ ((flat s).length : ℝ) := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  induction s with
  | nil => simp [Phi, flat]
  | cons k s ih =>
    obtain ⟨⟨hk1, hk4⟩, hs'⟩ := valid_cons hs
    rw [flat_cons, length_append, show k :: s = [k] ++ s from rfl, Phi_append]
    push_cast
    have := ih hs'
    have hk' : 1.69 * Phi [k] ≤ ((tok k).length : ℝ) := by
      interval_cases k <;> norm_num [Phi,wt,tok] <;> nlinarith
    linarith

lemma iter_length_ge (J : ℕ) : 1.69 * lam ^ J ≤ ((iter (J + 1)).length : ℝ) := by
  have h := length_ge_Phi _ (tauIter_valid J _ (valid_single (show 1 ≤ 1 ∧ 1 ≤ 4 by norm_num)))
  rw [Phi_iter] at h
  have e : (iter (J + 1)).length = 2 + (flat (T J)).length + (flat (tau^[J] [1])).length := by
    rw [iter_eq, T_succ, flat_append, length_append, length_append]
    simp
    ring
  rw [e]
  push_cast
  have : (0 : ℝ) ≤ (flat (T J)).length := Nat.cast_nonneg _
  linarith

lemma iter_length_mono {m n : ℕ} (h : m ≤ n) : (iter m).length ≤ (iter n).length :=
  (iter_prefix h).length_le

/-! ### Counting along the fixed point -/

lemma iter_letters (n : ℕ) : ∀ x ∈ iter n, x ≤ 1 := by
  intro x hx
  rw [iter_eq] at hx
  simp only [mem_append, flat, mem_flatMap, tok] at hx
  rcases hx with hx | ⟨k, -, hk⟩
  · simp at hx; omega
  · simp at hk; omega

lemma W_le (i : ℕ) : W i ≤ 1 := by
  have hi : i < (iter (i + 1)).length := by have := iter_length (i + 1); omega
  rw [W_eq (i + 1) i hi, getD_eq_getElem _ _ hi]
  exact iter_letters _ _ (getElem_mem hi)

/-- Z(N): the number of letters 0 among the first N letters of W. -/
noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma Z_succ (N : ℕ) : Z (N + 1) = Z N + if W N = 0 then 1 else 0 := Nat.count_succ _ _

lemma O_succ (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma counts_eq (m N : ℕ) (hN : N ≤ (iter m).length) :
    Z N = ((iter m).take N).count 0 ∧ O N = ((iter m).take N).count 1 := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    have hN' : N < (iter m).length := by omega
    have hW : W N = (iter m)[N] := by rw [W_eq m N hN', getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Z_succ, O_succ, h1, h2, take_add_one, getElem?_eq_getElem hN',
      count_append, count_append, hW]
    simp [count_singleton]

/-- D(N) = Z(N) - c O(N) is the deviation over the first N letters of W. -/
noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - cc * (O N : ℝ)

lemma D_eq (m N : ℕ) (hN : N ≤ (iter m).length) : D N = gL ((iter m).take N) := by
  obtain ⟨h1, h2⟩ := counts_eq m N hN
  simp [D, gL, h1, h2]

lemma O_add_Z (N : ℕ) : O N + Z N = N := by
  induction N with
  | zero => simp [O, Z]
  | succ N ih =>
    rw [O_succ, Z_succ]
    have := W_le N
    split_ifs <;> omega

lemma pow_bound (J : ℕ) (hJ : 11 ≤ J) : 197 * 1.3 ^ J + 38 < lam ^ J := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  induction J, hJ using Nat.le_induction with
  | base =>
    have : (2.1303 : ℝ) ^ 11 ≤ lam ^ 11 := pow_le_pow_left₀ (by norm_num) hl1 11
    norm_num at this ⊢
    linarith
  | succ J hJ ih =>
    rw [pow_succ, pow_succ]
    have hp : 0 ≤ lam ^ J := by positivity
    nlinarith

lemma iter11_length : (iter 11).length = 6664 := by decide +kernel

lemma level_real (J : ℕ) (L N : ℝ) (hL : 1.69 * lam ^ (J - 1) ≤ L) (hLN : L < N)
    (hJ : 1 ≤ J) : 0.7932 * lam ^ J < N := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  have hp : 0 ≤ lam ^ (J - 1) := by positivity
  have e : lam ^ J = lam ^ (J - 1) * lam := by
    rw [← pow_succ]
    congr 1
    omega
  rw [e]
  nlinarith

/-- For N > 6664 there is a level J >= 11 with 0.7932 lam^J < N and |D(N)| <= 31.2 1.3^J + 6. -/
lemma level (N : ℕ) (hN : 6664 < N) :
    ∃ J, 11 ≤ J ∧ 0.7932 * lam ^ J < (N : ℝ) ∧ |D N| ≤ 31.2 * 1.3 ^ J + 6 := by
  have hex : ∃ J, N ≤ (iter (J + 1)).length := ⟨N, by have := iter_length (N + 1); omega⟩
  classical
  have hJN : N ≤ (iter (Nat.find hex + 1)).length := Nat.find_spec hex
  have h11 := iter11_length
  have hJ11 : 11 ≤ Nat.find hex := by
    by_contra h
    have := iter_length_mono (show Nat.find hex + 1 ≤ 11 by omega)
    omega
  have hmin : (iter (Nat.find hex)).length < N := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    omega
  have hlen := iter_length_ge (Nat.find hex - 1)
  rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hlen
  refine ⟨Nat.find hex, hJ11, ?_, ?_⟩
  · exact level_real _ _ _ hlen (by exact_mod_cast hmin) (by omega)
  · rw [D_eq (Nat.find hex + 1) N hJN]
    have h := word_prefix_bound _ N hJN
    have e : (24 : ℝ) * 1.3 ^ (Nat.find hex + 1) + 6 = 31.2 * 1.3 ^ Nat.find hex + 6 := by
      rw [pow_succ]
      ring
    linarith

/-- Over every prefix of W longer than 6664 letters, |D| < N / 5. -/
lemma D_small (N : ℕ) (hN : 6664 < N) : |D N| < (N : ℝ) / 5 := by
  obtain ⟨J, hJ, hNr, hD⟩ := level N hN
  have hp := pow_bound J hJ
  have hq : 0 ≤ (1.3 : ℝ) ^ J := by positivity
  linarith

/-- |D(N)|^2 <= 200000 N for sufficiently large N. -/
lemma D_sq (N : ℕ) (h : 6665 ≤ N) : D N ^ 2 ≤ 200000 * N := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  obtain ⟨J, hJ, hNr, hD⟩ := level N h
  have hp : 0 ≤ (1.3 : ℝ) ^ J := by positivity
  have h1 : D N ^ 2 ≤ (31.2 * 1.3 ^ J + 6) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have h2 : ((1.3 : ℝ) ^ J) ^ 2 ≤ lam ^ J := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) J
  have h3 : (1 : ℝ) ≤ 1.3 ^ J := one_le_pow₀ (by norm_num)
  have h4 : (31.2 * 1.3 ^ J + 6) ^ 2 ≤ 1384 * ((1.3 : ℝ) ^ J) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by positivity : (0 : ℝ) ≤ 410 * 1.3 ^ J + 36)]
  have hlp : 0 ≤ lam ^ J := by positivity
  clear hD
  linarith

/-! ### The positions of 1 -/

/-- The limit, 1 + c = (lam^2 + 3)/2 = 3.76929... -/
noncomputable def m1 : ℝ := 1 + cc

lemma m1_bounds : 3.76908 ≤ m1 ∧ m1 ≤ 3.76931 := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  unfold m1
  constructor <;> linarith

lemma ones_infinite : (Set.ofPred (fun i => W i = 1)).Infinite := by
  intro hf
  let N := 10 * hf.toFinset.card + 20000
  have hc : O N ≤ hf.toFinset.card := Nat.count_le_card (p := fun i => W i = 1) hf N
  have hN : 10 * (O N : ℝ) + 20000 ≤ N := by
    exact_mod_cast (show 10 * O N + 20000 ≤ N by omega)
  have hs : (O N : ℝ) + Z N = N := by exact_mod_cast O_add_Z N
  have h := (abs_lt.mp (D_small N (by omega))).2
  unfold D at h
  linarith only [hs, hN, h, Nat.cast_nonneg (α := ℝ) (O N),
    mul_le_mul_of_nonneg_right cc_bounds.2 (Nat.cast_nonneg (O N))]

lemma a_spec (n : ℕ) (hn : 1 ≤ n) : O (a n) = n ∧ Z (a n) = a n - n := by
  have hx : O (a n) = n := (Nat.count_nth_succ_of_infinite ones_infinite (n - 1)).trans
    (Nat.sub_add_cancel hn)
  have := O_add_Z (a n)
  exact ⟨hx, by omega⟩

/-- At the n-th 1, m n - a(n) = -D. -/
lemma a_dev (n : ℕ) (hn : 1 ≤ n) : m1 * n - a n = -D (a n) := by
  obtain ⟨hO, hZ⟩ := a_spec n hn
  have hle : n ≤ a n := by have := O_add_Z (a n); omega
  unfold D m1
  rw [hZ, hO]
  push_cast [hle]
  ring

/-- A linear scan of a word, checking 176931 n < 100000 (t + 1) < 476908 n at the n-th letter 1,
with t + 1 its position. -/
def chk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, o =>
    if x = 1 then decide (176931 * (o + 1) < 100000 * (t + 1) ∧
      100000 * (t + 1) < 476908 * (o + 1)) && chk l (t + 1) (o + 1)
    else chk l (t + 1) o

lemma chk_spec : ∀ (L : List ℕ) (t o : ℕ), chk L t o = true →
    ∀ i < L.length, L.getD i 0 = 1 →
      176931 * (o + (L.take (i + 1)).count 1) < 100000 * (t + i + 1) ∧
        100000 * (t + i + 1) < 476908 * (o + (L.take (i + 1)).count 1) := by
  intro L
  induction L with
  | nil => simp
  | cons x l ih =>
    intro t z h i hi hx
    by_cases e : x = 1 <;> simp [chk,e] at h <;> rcases i with _|i <;>
      simp [e,take_succ_cons] at hi hx ⊢
    · exact h.1
    · have := ih (t+1) (z+1) h.2 i hi hx
      omega
    · have := ih (t+1) z h i hi hx
      omega

lemma chk_word : chk (iter 11) 0 0 = true := by decide +kernel

lemma bound_small (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 6664) :
    -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 2 := by
  obtain ⟨hm1, hm2⟩ := m1_bounds
  let t := Nat.nth (fun i => W i = 1) (n - 1)
  have ht : t+1=a n := rfl
  have hlen := iter11_length
  have hc := chk_spec (iter 11) 0 0 chk_word t (by omega)
    (by rw [← W_eq 11 t (by omega)];exact Nat.nth_mem_of_infinite ones_infinite _)
  simp only [zero_add,← (counts_eq 11 (a n) (by omega)).2,ht,(a_spec n hn).1] at hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1 : (176931 : ℝ) * n < 100000 * (a n) := by
    exact_mod_cast hc.1
  have hc2 : (100000 : ℝ) * (a n) < 476908 * n := by
    exact_mod_cast hc.2
  have h1 : (a n : ℝ) / n < 4.76908 := by
    rw [div_lt_iff₀ hnpos]
    linarith
  have h2 : 1.76931 < (a n : ℝ) / n := by
    rw [lt_div_iff₀ hnpos]
    linarith
  constructor <;> linarith

lemma bound_large (n : ℕ) (hn : 1 ≤ n) (ha : 6664 < a n) :
    -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 2 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right m1_bounds.2 hp.le
  have h : |m1 * n - a n| < (a n : ℝ) / 5 := by
    rw [a_dev n hn, abs_neg]
    exact D_small _ ha
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  rw [show m1 - (a n : ℝ) / n = (m1 * n - a n) / n by field_simp,
    lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

end OMA.S_oeis_a288259

open OMA.S_oeis_a288259 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288259.main := by
  obtain ⟨hm1, hm2⟩ := m1_bounds
  have hbound : ∀ n : ℕ, 1 ≤ n → -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 2 := by
    intro n hn
    exact (le_or_gt (a n) 6664).elim (bound_small n hn) (bound_large n hn)
  refine ⟨m1, ⟨by linarith, by linarith⟩, ?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (200000 * 5)).sqrt
  rw [Real.sqrt_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 6665] with n hnLarge
  have hn : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hO, hZ⟩ := a_spec n hn
  have hle : n ≤ a n := by have := O_add_Z (a n); omega
  have hsq := D_sq (a n) (le_trans hnLarge hle)
  have hb := hbound n hn
  have ha4 : (a n : ℝ) ≤ 5 * n := by
    have h1 : (a n : ℝ) / n < 4.7694 := by linarith [hb.1]
    rw [div_lt_iff₀ hnpos] at h1
    linarith
  have hdev := a_dev n hn
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have e : (a n : ℝ) / n - m1 = D (a n) / n := by
    field_simp
    linarith
  rw [e, div_pow, div_le_div_iff₀ (by positivity) hnpos]
  have hD3 := hsq.trans (mul_le_mul_of_nonneg_left ha4 (by norm_num))
  nlinarith [hD3, hnpos]
