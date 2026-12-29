import OMAStatements.S_oeis_a288378

namespace OMA.S_oeis_a288378

open Filter Topology List





-- Induction following the four rules for a single pass.
theorem step_rec {P : List ℕ → Prop} (h0 : P []) (h00 : ∀ l, P l → P (0 :: 0 :: l))
    (h1 : ∀ l, P l → P (1 :: l)) (hz : P [0])
    (hzy : ∀ y l, P ((y+1) :: l) → P (0 :: (y+1) :: l))
    (hx : ∀ x l, P l → P ((x+2) :: l)) : ∀ u, P u := by
  let rec go : ∀ u, P u
    | [] => h0
    | 0::0::l => h00 l (go l)
    | 1::l => h1 l (go l)
    | [0] => hz
    | 0::(y+1)::l => hzy y l (go ((y+1)::l))
    | (x+2)::l => hx x l (go l)
  exact go

lemma step_cut (u : List ℕ) : ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w) := by
  induction u using step_rec <;> intro w <;> simp_all [step]

lemma step_mono (u : List ℕ) : ∀ t, step u <+: step (u ++ t) := by
  induction u using step_rec <;> intro t <;> simp_all [step]
  rcases t with _ | ⟨_|y,t⟩ <;> simp [step]

/-! ### Tokens -/

/-- The token k is the word 1 0^k. -/
def tok (k : ℕ) : List ℕ := 1 :: replicate k 0

/-- The word of a list of tokens. -/
def flat (s : List ℕ) : List ℕ := s.flatMap tok

/-- The images of the tokens: 1 -> 10, 10 -> 100, 100 -> 10000.1, 1000 -> 10000.10,
10000 -> 10000.1000.1. -/
def tauT : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2]
  | 2 => [4, 0]
  | 3 => [4, 1]
  | _ => [4, 3, 0]

/-- The token morphism. -/
def tau (s : List ℕ) : List ℕ := s.flatMap tauT

/-- All tokens are 0, 1, 2, 3 or 4. -/
def Valid (s : List ℕ) : Prop := ∀ k ∈ s, k ≤ 4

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

lemma valid_cons {k : ℕ} {s : List ℕ} (h : Valid (k :: s)) : k ≤ 4 ∧ Valid s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma valid_single {x : ℕ} (hx : x ≤ 4) : Valid [x] := by
  intro y hy
  simp at hy
  omega

lemma valid_append {u v : List ℕ} (hu : Valid u) (hv : Valid v) : Valid (u ++ v) := by
  intro x hx
  rcases mem_append.mp hx with h | h
  · exact hu x h
  · exact hv x h

lemma step_append_flat (u s : List ℕ) : step (u ++ flat s) = step u ++ step (flat s) := by
  rcases s with _ | ⟨j, s⟩
  · rw [show flat [] = [] from rfl, append_nil, show step [] = [] from rfl,
      append_nil]
  · rw [flat_cons, show tok j ++ flat s = 1 :: (replicate j 0 ++ flat s) from rfl,
      step_cut]

lemma step_tok (k : ℕ) (hk : k ≤ 4) : step (tok k) = flat (tauT k) := by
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

lemma flat_length_ge (s : List ℕ) : s.length ≤ (flat s).length := by
  induction s with
  | nil => simp [flat]
  | cons k s ih =>
    rw [flat_cons, length_append, length_cons]
    simp [tok]
    omega

/-! ### The iterates -/

/-- S J: the tokens tau^0(1) ... tau^(J-1)(1). -/
def S : ℕ → List ℕ
  | 0 => []
  | J + 1 => S J ++ tau^[J] [1]

lemma S_valid (J : ℕ) : Valid (S J) := by
  induction J with
  | zero => intro x hx; simp [S] at hx
  | succ J ih =>
    intro x hx
    simp only [S, mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · exact tauIter_valid J _ (valid_single (by norm_num)) x hx

lemma S_succ' (J : ℕ) : S (J + 1) = 1 :: tau (S J) := by
  induction J with
  | zero => rfl
  | succ J ih =>
    show S (J + 1) ++ tau^[J + 1] [1] = 1 :: tau (S J ++ tau^[J] [1])
    rw [ih, Function.iterate_succ_apply', tau_append]
    rfl

lemma S_length (J : ℕ) : J ≤ (S J).length := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show S (J + 1) = S J ++ tau^[J] [1] from rfl, length_append]
    have := length_pos_of_ne_nil (tauIter_ne_nil J [1] (by simp))
    omega

/-- Iterate J + 1 is 000 followed by the tokens S J tau^J(0). -/
lemma iter_eq (J : ℕ) : iter (J + 1) = [0, 0, 0] ++ flat (S J ++ tau^[J] [0]) := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [show iter (J + 1 + 1) = step (iter (J + 1)) from rfl, ih, step_append_flat,
      step_flat _ (valid_append (S_valid J) (tauIter_valid J _ (valid_single (by norm_num)))),
      tau_append, S_succ', ← Function.iterate_succ_apply' tau J]
    rfl

lemma iter_prefix_succ (n : ℕ) : iter n <+: iter (n + 1) := by
  induction n with
  | zero => exact ⟨[0, 1], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    show step (iter n) <+: step (iter (n + 1))
    rw [← ht]
    exact step_mono _ t

lemma iter_prefix {m n : ℕ} (h : m ≤ n) : iter m <+: iter n := by
  induction n, h using Nat.le_induction with
  | base => exact prefix_refl _
  | succ n _ ih => exact ih.trans (iter_prefix_succ n)

lemma iter_length (n : ℕ) : n + 2 ≤ (iter n).length := by
  rcases n with _ | J
  · simp [iter]
  · rw [iter_eq, length_append, show ([0, 0, 0] : List ℕ).length = 3 from rfl]
    have h1 := flat_length_ge (S J ++ tau^[J] [0])
    have h2 := S_length J
    have h3 := length_pos_of_ne_nil (tauIter_ne_nil J [0] (by simp))
    rw [length_append] at h1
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

lemma lam_exists :
    ∃ x : ℝ, 1.8832 ≤ x ∧ x ≤ 1.88321 ∧ x ^ 4 - 2 * x ^ 3 + x ^ 2 - 2 * x + 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 4 - 2 * x ^ 3 + x ^ 2 - 2 * x + 1)
      (Set.Icc 1.8832 1.88321) := by fun_prop
  have h := intermediate_value_Icc (show (1.8832 : ℝ) ≤ 1.88321 by norm_num) hc
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := @h 0 (by constructor <;> norm_num)
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root of the token morphism, 1.88320... -/
noncomputable def lam : ℝ := Classical.choose lam_exists

lemma lam_spec :
    1.8832 ≤ lam ∧ lam ≤ 1.88321 ∧ lam ^ 4 - 2 * lam ^ 3 + lam ^ 2 - 2 * lam + 1 = 0 :=
  Classical.choose_spec lam_exists

lemma lam_pows : 3.546442 ≤ lam ^ 2 ∧ lam ^ 2 ≤ 3.54648 ∧ 6.67866 ≤ lam ^ 3 ∧
    lam ^ 3 ≤ 6.678767 := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  have a2 := pow_le_pow_left₀ (by norm_num) h1 2
  have b2 := pow_le_pow_left₀ (by linarith) h2 2
  have a3 := pow_le_pow_left₀ (by norm_num) h1 3
  have b3 := pow_le_pow_left₀ (by linarith) h2 3
  norm_num at a2 b2 a3 b3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The limiting number of letters 0 per letter 1, 2.13224... -/
noncomputable def cc : ℝ := lam ^ 3 - lam ^ 2 - 1

lemma cc_bounds : 2.1321 ≤ cc ∧ cc ≤ 2.1324 := by
  obtain ⟨p1, p2, p3, p4⟩ := lam_pows
  unfold cc
  constructor <;> linarith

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
    g (tau (tau (tau s))) + (lam - 2) * g (tau (tau s)) + (lam ^ 2 - 2 * lam + 1) * g (tau s) +
      (lam ^ 3 - 2 * lam ^ 2 + lam - 2) * g s = 0 := by
  obtain ⟨-, -, hf⟩ := lam_spec
  induction s with
  | nil => simp [tau,g]
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := valid_cons hs
    have eq : g (tau (tau (tau [x]))) + (lam-2)*g (tau (tau [x])) +
        (lam^2-2*lam+1)*g (tau [x]) + (lam^3-2*lam^2+lam-2)*g [x] = 0 := by
      interval_cases x <;> norm_num [g,tau,tauT,cc]
      · linear_combination (-lam^2)*hf
      · linear_combination (-1-lam^2)*hf
      · linear_combination (-2-lam-lam^2)*hf
      · linear_combination (-2-lam-lam^2)*hf
      · linear_combination (-3-2*lam-lam^2)*hf
    rw [show x::s=[x]++s from rfl]
    simp only [tau_append,g_append]
    linear_combination eq + ih hs

/-- The deviation of tau^j(x). -/
noncomputable def u (x j : ℕ) : ℝ := g (tau^[j] [x])

lemma u_rec (x j : ℕ) (hx : x ≤ 4) :
    u x (j + 3) + (lam - 2) * u x (j + 2) + (lam ^ 2 - 2 * lam + 1) * u x (j + 1) +
      (lam ^ 3 - 2 * lam ^ 2 + lam - 2) * u x j = 0 := by
  have hv : Valid (tau^[j] [x]) := tauIter_valid j _ (valid_single hx)
  unfold u
  rw [show j + 3 = j + 2 + 1 from rfl, Function.iterate_succ_apply',
      show j + 2 = j + 1 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
  exact g_rec _ hv

lemma coeff_bounds : |lam - 2| ≤ 0.1168 ∧ |lam ^ 2 - 2 * lam + 1| ≤ 0.7801 ∧
    |lam ^ 3 - 2 * lam ^ 2 + lam - 2| ≤ 0.5312 := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  obtain ⟨p1, p2, p3, p4⟩ := lam_pows
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

lemma u_start (x : ℕ) (hx : x ≤ 4) :
    |u x 0| ≤ 2.14 ∧ |u x 1| ≤ 2.14 * 1.2 ∧ |u x 2| ≤ 2.14 * 1.2 ^ 2 := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  have h (a : ℕ) : u a 2 = g (tau (tau [a])) := rfl
  interval_cases x <;> rw [h] <;>
    norm_num [u, g, tau, tauT, abs_le] <;> repeat' first | constructor | linarith

/-- The deviation of tau^J(x) grows by at most 1.2 per level. -/
lemma u_bound (x : ℕ) (hx : x ≤ 4) (j : ℕ) : |u x j| ≤ 2.14 * 1.2 ^ j ∧
    |u x (j + 1)| ≤ 2.14 * 1.2 ^ (j + 1) ∧ |u x (j + 2)| ≤ 2.14 * 1.2 ^ (j + 2) := by
  obtain ⟨q2, q1, q0⟩ := coeff_bounds
  induction j with
  | zero => simpa using u_start x hx
  | succ j ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨h1, h2, ?_⟩
    have hr := u_rec x j hx
    rw [add_assoc, add_assoc] at hr
    show |u x (j + 3)| ≤ 2.14 * 1.2 ^ (j + 3)
    rw [eq_neg_of_add_eq_zero_left hr, abs_neg]
    refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
    simp only [abs_mul]
    refine (add_le_add (mul_le_mul q2 h2 (abs_nonneg _) (by norm_num))
      (add_le_add (mul_le_mul q1 h1 (abs_nonneg _) (by norm_num))
        (mul_le_mul q0 h0 (abs_nonneg _) (by norm_num)))).trans ?_
    rw [pow_add, pow_add, pow_add]
    linarith [show (0 : ℝ) ≤ 1.2 ^ j by positivity]

lemma g_growth (J x : ℕ) (hx : x ≤ 4) : |g (tau^[J] [x])| ≤ 2.14 * 1.2 ^ J :=
  (u_bound x hx J).1

lemma g_S (J : ℕ) : |g (S J)| ≤ 10.7 * (1.2 ^ J - 1) := by
  induction J with
  | zero => simp [S, g]
  | succ J ih =>
    rw [show S (J + 1) = S J ++ tau^[J] [1] from rfl, g_append]
    have h := g_growth J 1 (by norm_num)
    have := abs_add_le (g (S J)) (g (tau^[J] [1]))
    rw [pow_succ]
    linarith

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

lemma block (j : ℕ) (x : ℕ) (hx : x ≤ 4) :
    Bnd (flat (tau^[j] [x])) (32.1 * 1.2^j) := by
  induction j generalizing x with
  | zero =>
    intro i
    simp only [Function.iterate_zero_apply,flat,flatMap_singleton]
    linarith [gL_tok_take x hx i]
  | succ j ih =>
    have hp : (0 : ℝ) ≤ 1.2^j := by positivity
    have e (s : List ℕ) (hv : Valid s) :
        Bnd (flat (tau^[j] s)) ((32.1+2.14*s.length)*1.2^j) := by
      induction s with
      | nil =>
        intro i
        simp [tauIter_nil,flat,gL]
        positivity
      | cons k s hs =>
        obtain ⟨hk,hv⟩ := valid_cons hv
        rw [show k::s=[k]++s from rfl,tauIter_append,flat_append,length_append]
        refine joinB (ih k hk) (hs hv) ?_ ?_
        · simp only [length_singleton]
          push_cast
          nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.length) hp]
        · rw [gL_flat]
          simp only [length_singleton]
          push_cast
          linarith [g_growth j k hk]
    rw [Function.iterate_succ_apply,tau_single]
    have hlen : ((tauT x).length : ℝ) ≤ 3 := by interval_cases x <;> norm_num [tauT]
    intro i
    rw [pow_succ]
    nlinarith [e _ (tauT_valid x) i]

lemma word_prefix_bound (J N : ℕ) (_hN : N ≤ (iter (J+1)).length) :
    |gL ((iter (J+1)).take N)| ≤ 42.9 * 1.2^J + 7 := by
  have hs (j : ℕ) : Bnd (flat (S j)) (42.9 * 1.2^j) := by
    induction j with
    | zero => norm_num [Bnd,flat,gL,S]
    | succ j ih =>
      rw [S,flat_append,pow_succ]
      have hp : (0 : ℝ) ≤ 1.2^j := by positivity
      refine joinB ih (block j 1 (by decide)) (by linarith) ?_
      rw [gL_flat]
      linarith [g_S j]
  have h0 : Bnd [0,0,0] 3 := by
    rintro (_|_|_|n) <;> norm_num [gL]
  rw [iter_eq,flat_append]
  have hp : (0 : ℝ) ≤ 1.2^J := by positivity
  have hp' : Bnd (flat (S J) ++ flat (tau^[J] [0])) (42.9 * 1.2^J) := by
    refine joinB (hs J) (block J 0 (by decide)) le_rfl ?_
    rw [gL_flat]
    linarith [g_S J]
  exact joinB h0 hp' (by linarith) (by norm_num [gL]; linarith) N

/-! ### The length of the iterates -/

/-- The weight of a token: 1, lam, lam^2, lam^3 - lam^2 + lam - 1, lam^3 - 1. -/
noncomputable def wt (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then lam else if k = 2 then lam ^ 2
  else if k = 3 then lam ^ 3 - lam ^ 2 + lam - 1 else lam ^ 3 - 1

/-- The weight of a token list; tau multiplies it by lam. -/
noncomputable def Phi (s : List ℕ) : ℝ := (s.map wt).sum

lemma Phi_append (u v : List ℕ) : Phi (u ++ v) = Phi u + Phi v := by
  simp [Phi]

lemma Phi_tau (s : List ℕ) (hs : Valid s) : Phi (tau s) = lam * Phi s := by
  obtain ⟨-, -, hf⟩ := lam_spec
  induction s with
  | nil => simp [Phi, tau]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := valid_cons hs
    rw [tau_cons, Phi_append, ih hs', show k :: s = [k] ++ s from rfl, Phi_append, mul_add]
    congr 1
    interval_cases k <;> simp [Phi, tauT, wt] <;>
      first | ring1 | linear_combination (-1 : ℝ) * hf

lemma Phi_iter (J : ℕ) : Phi (tau^[J] [0]) = lam ^ J := by
  induction J with
  | zero => simp [Phi, wt]
  | succ J ih =>
    rw [Function.iterate_succ_apply', Phi_tau _ (tauIter_valid J _ (valid_single (by norm_num))),
      ih, pow_succ]
    ring

lemma length_ge_Phi (s : List ℕ) (hs : Valid s) : 0.845 * Phi s ≤ ((flat s).length : ℝ) := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  obtain ⟨p1, p2, p3, p4⟩ := lam_pows
  induction s with
  | nil => simp [Phi, flat]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := valid_cons hs
    rw [flat_cons, length_append, show k :: s = [k] ++ s from rfl, Phi_append]
    push_cast
    have := ih hs'
    have hk' : 0.845 * Phi [k] ≤ ((tok k).length : ℝ) := by
      interval_cases k <;> simp [Phi, wt, tok] <;> norm_num <;> linarith
    linarith

lemma iter_length_ge (J : ℕ) : 0.845 * lam ^ J ≤ ((iter (J + 1)).length : ℝ) := by
  have h := length_ge_Phi _ (tauIter_valid J _ (valid_single (show 0 ≤ 4 by norm_num)))
  rw [Phi_iter] at h
  have e : (iter (J + 1)).length = 3 + (flat (S J)).length + (flat (tau^[J] [0])).length := by
    rw [iter_eq, flat_append, length_append, length_append]
    simp
    ring
  rw [e]
  push_cast
  have : (0 : ℝ) ≤ (flat (S J)).length := Nat.cast_nonneg _
  linarith

lemma iter_length_mono {m n : ℕ} (h : m ≤ n) : (iter m).length ≤ (iter n).length :=
  (iter_prefix h).length_le

/-! ### Counting along the fixed point -/

lemma iter_letters (n : ℕ) : ∀ x ∈ iter n, x ≤ 1 := by
  intro x hx
  rcases n with _ | J
  · simp [iter] at hx
    omega
  · rw [iter_eq] at hx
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

lemma level_real (J : ℕ) (L N : ℝ) (hL : 0.845 * lam ^ (J - 1) ≤ L) (hLN : L < N)
    (hJ : 1 ≤ J) : 0.4487 * lam ^ J < N := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  have hp : 0 ≤ lam ^ (J - 1) := by positivity
  have e : lam ^ J = lam ^ (J - 1) * lam := by
    rw [← pow_succ]
    congr 1
    omega
  rw [e]
  nlinarith

/-! ### Level of a prefix -/

lemma pow_bound (J : ℕ) (hJ : 12 ≤ J) : 192 * 1.2 ^ J + 32 < lam ^ J := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  induction J, hJ using Nat.le_induction with
  | base =>
    have : (1.8832 : ℝ) ^ 12 ≤ lam ^ 12 := pow_le_pow_left₀ (by norm_num) hl1 12
    norm_num at this ⊢
    linarith
  | succ J hJ ih =>
    rw [pow_succ lam J, pow_succ (1.2 : ℝ) J]
    have hp : 0 ≤ lam ^ J := by positivity
    have h := mul_le_mul_of_nonneg_left (show (1.2 : ℝ) ≤ lam by linarith) hp
    nlinarith

lemma iter12_length : (iter 12).length = 3070 := by decide +kernel

/-- For N > 3070 there is a level J >= 12 with 0.4487 lam^J < N and
|D(N)| <= 42.9 * 1.2^J + 7. -/
lemma level (N : ℕ) (hN : 3070 < N) :
    ∃ J, 12 ≤ J ∧ 0.4487 * lam ^ J < (N : ℝ) ∧ |D N| ≤ 42.9 * 1.2 ^ J + 7 := by
  have hex : ∃ J, N ≤ (iter (J + 1)).length := ⟨N, by have := iter_length (N + 1); omega⟩
  classical
  have hJN : N ≤ (iter (Nat.find hex + 1)).length := Nat.find_spec hex
  have h12 := iter12_length
  have hJ12 : 12 ≤ Nat.find hex := by
    by_contra h
    have := iter_length_mono (show Nat.find hex + 1 ≤ 12 by omega)
    omega
  have hmin : (iter (Nat.find hex)).length < N := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    omega
  have hlen := iter_length_ge (Nat.find hex - 1)
  rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hlen
  refine ⟨Nat.find hex, hJ12, ?_, ?_⟩
  · exact level_real _ _ _ hlen (by exact_mod_cast hmin) (by omega)
  · rw [D_eq (Nat.find hex + 1) N hJN]
    exact word_prefix_bound _ N hJN

/-- Over every prefix of W longer than 3070 letters, |D| < N / 2. -/
lemma D_small (N : ℕ) (hN : 3070 < N) : |D N| < (N : ℝ) / 2 := by
  obtain ⟨J, hJ, hNr, hD⟩ := level N hN
  have hp := pow_bound J hJ
  have hq : 0 ≤ (1.2 : ℝ) ^ J := by positivity
  linarith

/-- |D(N)|^2 <= 300000 N for sufficiently large N. -/
lemma D_sq (N : ℕ) (h : 3071 ≤ N) : D N ^ 2 ≤ 300000 * N := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  obtain ⟨J, hJ, hNr, hD⟩ := level N h
  have hp : 0 ≤ (1.2 : ℝ) ^ J := by positivity
  have h1 : D N ^ 2 ≤ (42.9 * 1.2 ^ J + 7) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have h2 : ((1.2 : ℝ) ^ J) ^ 2 ≤ lam ^ J := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) J
  have h3 : (1 : ℝ) ≤ 1.2 ^ J := one_le_pow₀ (by norm_num)
  have h4 : (42.9 * 1.2 ^ J + 7) ^ 2 ≤ 2500 * ((1.2 : ℝ) ^ J) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by positivity : (0 : ℝ) ≤ 430 * 1.2 ^ J + 50)]
  have hlp : 0 ≤ lam ^ J := by positivity
  clear hD
  nlinarith

/-! ### The positions of 0 -/

/-- The limit, 1 + 1/c = 1.46898... -/
noncomputable def m0 : ℝ := (1 + cc) / cc

lemma m0_bounds : 1.4689 ≤ m0 ∧ m0 ≤ 1.4691 := by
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

/-- A linear scan of a word, checking 100 (t + 1) < 246 Z(t + 1) at each letter 0. -/
def chk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, z =>
    if x = 0 then decide (100 * (t + 1) < 246 * (z + 1)) && chk l (t + 1) (z + 1)
    else chk l (t + 1) z

lemma chk_spec : ∀ (L : List ℕ) (t z : ℕ), chk L t z = true →
    ∀ i < L.length, L.getD i 0 = 0 →
      100 * (t + i + 1) < 246 * (z + (L.take (i + 1)).count 0) := by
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

lemma chk_iter : chk (iter 12) 0 0 = true := by decide +kernel

lemma bound_small (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 3070) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := m0_bounds
  let t := Nat.nth (fun i => W i = 0) (n - 1)
  have ht : t+1=a n := rfl
  have hlen := iter12_length
  have hc := chk_spec (iter 12) 0 0 chk_iter t (by omega)
    (by rw [← W_eq 12 t (by omega)];exact Nat.nth_mem_of_infinite zeros_infinite _)
  simp only [zero_add,← (counts_eq 12 (a n) (by omega)).1,ht,(a_spec n hn).1] at hc
  have hle : n ≤ a n := by have := O_add_Z (a n); have := (a_spec n hn).1;omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc' : (100 : ℝ) * (a n) < 246 * n := by
    exact_mod_cast hc
  have hle' : (n : ℝ) ≤ a n := by exact_mod_cast hle
  have h1 : (a n : ℝ) / n < 2.46 := by
    rw [div_lt_iff₀ hnpos]
    linarith
  have h2 : 1 ≤ (a n : ℝ) / n := by
    rw [le_div_iff₀ hnpos]
    linarith
  constructor <;> linarith

lemma bound_large (n : ℕ) (hn : 1 ≤ n) (ha : 3070 < a n) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right m0_bounds.2 hp.le
  have hc : 2 ≤ cc := by linarith [cc_bounds.1]
  have h : |m0 * n - a n| < (a n : ℝ) / 4 := by
    rw [a_dev n hn, abs_div, abs_of_pos (show 0 < cc by linarith), div_lt_iff₀ (by linarith)]
    linarith [D_small _ ha, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (a n) : (0 : ℝ) ≤ a n)]
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  rw [show m0 - (a n : ℝ) / n = (m0 * n - a n) / n by field_simp,
    lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

end OMA.S_oeis_a288378

open OMA.S_oeis_a288378 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288378.main := by
  obtain ⟨hm1, hm2⟩ := m0_bounds
  obtain ⟨hc1, hc2⟩ := cc_bounds
  have hc : 0 < cc := by linarith
  have hbound : ∀ n : ℕ, 1 ≤ n → -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
    intro n hn
    exact (le_or_gt (a n) 3070).elim (bound_small n hn) (bound_large n hn)
  refine ⟨m0, ⟨by linarith, by linarith⟩, ?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (300000 * 3 / cc ^ 2)).sqrt
  rw [Real.sqrt_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 3071] with n hnLarge
  have hn : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hZ, hO⟩ := a_spec n hn
  have hle : n ≤ a n := by have := O_add_Z (a n); omega
  have hsq := D_sq (a n) (le_trans hnLarge hle)
  have hb := hbound n hn
  have ha3 : (a n : ℝ) ≤ 3 * n := by
    have h1 : (a n : ℝ) / n < 2.4692 := by linarith [hb.1]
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
  have e2 : 300000 * 3 / cc ^ 2 * (cc ^ 2 * (n : ℝ) ^ 2) = 300000 * 3 * n ^ 2 := by
    field_simp
  rw [e2]
  nlinarith [hD3, hnpos]
