import OMAStatements.S_oeis_a288634

namespace OMA.S_oeis_a288634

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

/-- The images of the tokens: 1 -> 10, 10 -> 100, 100 -> 100.1.10. -/
def tauT : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2]
  | _ => [2, 0, 1]

/-- The token morphism. -/
def tau (s : List ℕ) : List ℕ := s.flatMap tauT

/-- All tokens are 0, 1 or 2. -/
def Valid (s : List ℕ) : Prop := ∀ k ∈ s, k ≤ 2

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
  rcases k with _ | _ | k <;> simp [tauT] at hx <;> omega

lemma tau_valid (s : List ℕ) : Valid (tau s) := by
  intro x hx
  simp only [tau, mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact tauT_valid k x hk

lemma valid_cons {k : ℕ} {s : List ℕ} (h : Valid (k :: s)) : k ≤ 2 ∧ Valid s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma step_append_flat (u s : List ℕ) : step (u ++ flat s) = step u ++ step (flat s) := by
  rcases s with _ | ⟨j, s⟩
  · rw [show flat [] = [] from rfl, append_nil, show step [] = [] from rfl,
      append_nil]
  · rw [flat_cons, show tok j ++ flat s = 1 :: (replicate j 0 ++ flat s) from rfl,
      step_cut]

lemma step_tok (k : ℕ) (hk : k ≤ 2) : step (tok k) = flat (tauT k) := by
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

lemma valid_zero_one : Valid [0, 1] := by
  intro x hx
  simp at hx
  omega

lemma valid_two : Valid [2] := by
  intro x hx
  simp at hx
  omega

/-- Iterate n + 1 is 0 followed by the tokens tau^n(0 1). -/
lemma iter_eq (n : ℕ) : iter (n + 1) = 0 :: flat (tau^[n] [0, 1]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1 + 1) = step (iter (n + 1)) from rfl, ih,
      show 0 :: flat (tau^[n] [0, 1]) = [0] ++ flat (tau^[n] [0, 1]) from rfl, step_append_flat,
      step_flat _ (tauIter_valid n _ valid_zero_one), Function.iterate_succ_apply']
    rfl

/-! ### The fixed point -/

/-- Y n: the word of the tokens tau^n(1). -/
def Y (n : ℕ) : List ℕ := flat (tau^[n] [1])

lemma tauIter_zero_succ (n : ℕ) : tau^[n + 1] [0] = tau^[n] [1] := by
  rw [Function.iterate_succ_apply, tau_single]
  rfl

lemma tauIter_one_succ (n : ℕ) : tau^[n + 1] [1] = tau^[n] [2] := by
  rw [Function.iterate_succ_apply, tau_single]
  rfl

lemma tauIter_two_succ (n : ℕ) : tau^[n + 1] [2] = tau^[n] [2] ++ tau^[n] [0, 1] := by
  rw [Function.iterate_succ_apply, tau_single, show tauT 2 = [2] ++ [0, 1] from rfl,
    tauIter_append]

/-- Iterate n + 2 is 0 followed by Y n and Y (n + 1). -/
lemma iter_Y (n : ℕ) : iter (n + 2) = 0 :: (Y n ++ Y (n + 1)) := by
  rw [show n + 2 = n + 1 + 1 from rfl, iter_eq (n + 1),
    show ([0, 1] : List ℕ) = [0] ++ [1] from rfl, tauIter_append, flat_append,
    tauIter_zero_succ]
  rfl

lemma Y_prefix_succ (n : ℕ) : Y n <+: Y (n + 1) := by
  cases n with
  | zero => exact ⟨[0], rfl⟩
  | succ n =>
    unfold Y
    rw [tauIter_one_succ n, tauIter_one_succ (n + 1), tauIter_two_succ, flat_append]
    exact prefix_append _ _

lemma Y_prefix {m n : ℕ} (h : m ≤ n) : Y m <+: Y n := by
  induction n, h using Nat.le_induction with
  | base => exact prefix_refl _
  | succ n _ ih => exact ih.trans (Y_prefix_succ n)

lemma flat_length_pos (s : List ℕ) (hs : s ≠ []) : 1 ≤ (flat s).length := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [flat_cons, length_append]
    simp [tok]
    omega

lemma tauT_ne_nil (k : ℕ) : tauT k ≠ [] := by
  rcases k with _ | _ | k <;> simp [tauT]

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

lemma Y_length (n : ℕ) : n + 2 ≤ (Y n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      have h : (Y (n + 1 + 1)).length = (Y (n + 1)).length + (flat (tau^[n] [0, 1])).length := by
        unfold Y
        rw [tauIter_one_succ (n + 1), tauIter_two_succ, flat_append, length_append,
          tauIter_one_succ n]
      have := flat_length_pos (tau^[n] [0, 1]) (tauIter_ne_nil n _ (by simp))
      omega

lemma getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [getD_append _ _ _ _ hi]

lemma cons_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) : (0 :: l₁) <+: (0 :: l₂) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, rfl⟩

/-- 0 followed by Y n is a prefix of every iterate from iterate n + 2 on. -/
lemma stable (n m : ℕ) (h : n ≤ m) : (0 :: Y n) <+: iter (m + 2) := by
  rw [iter_Y]
  exact cons_prefix ((Y_prefix h).trans (prefix_append _ _))

lemma W_eq (n i : ℕ) (hi : i < (Y n).length + 1) : W i = (0 :: Y n).getD i 0 := by
  unfold W
  have hi' : i < (0 :: Y i).length := by have := Y_length i; simp; omega
  rw [← getD_prefix (stable i i le_rfl) hi']
  rcases le_total i n with h | h
  · exact getD_prefix (cons_prefix (Y_prefix h)) hi'
  · exact (getD_prefix (cons_prefix (Y_prefix h)) (by simpa using hi)).symm

/-! ### The Perron root -/

lemma lam_exists : ∃ x : ℝ, 1.8392 ≤ x ∧ x ≤ 1.8393 ∧ x ^ 3 - x ^ 2 - x - 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - x - 1) (Set.Icc 1.8392 1.8393) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.8392 : ℝ) ≤ 1.8393 by norm_num) hc
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := @h 0 (by constructor <;> norm_num)
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root of the token morphism, the tribonacci constant 1.83928... -/
noncomputable def lam : ℝ := Classical.choose lam_exists

lemma lam_spec : 1.8392 ≤ lam ∧ lam ≤ 1.8393 ∧ lam ^ 3 - lam ^ 2 - lam - 1 = 0 :=
  Classical.choose_spec lam_exists

/-- The limiting number of letters 0 per letter 1. -/
noncomputable def cc : ℝ := (lam ^ 2 - 1) / 2

lemma cc_bounds : 1.19132 ≤ cc ∧ cc ≤ 1.19152 := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  unfold cc
  constructor <;> nlinarith

/-! ### Deviation and weight of token lists -/

/-- For a list of tokens, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def g (s : List ℕ) : ℝ := (s.sum : ℝ) - cc * (s.length : ℝ)

lemma g_append (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, sum_append, length_append]
  push_cast
  ring

lemma g_single (k : ℕ) : g [k] = k - cc := by
  simp [g]

lemma g_rec (s : List ℕ) (hs : Valid s) :
    g (tau (tau s)) = (1 - lam) * g (tau s) - g s / lam := by
  obtain ⟨hl1, -, hp⟩ := lam_spec
  have hl : 0 < lam := by linarith
  induction s with
  | nil => simp [tau,g]
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := valid_cons hs
    have eq : g (tau (tau [x])) * lam = (1-lam)*g (tau [x])*lam - g [x] := by
      interval_cases x <;> norm_num [g,tau,tauT,cc]
      · linear_combination (-1/2-lam/2)*hp
      · linear_combination (-3/2-lam/2)*hp
      · linear_combination (-5/2-3*lam/2)*hp
    have e : g (tau (tau [x])) = (1-lam)*g (tau [x]) - g [x]/lam := by
      field_simp
      linear_combination eq
    rw [show x::s=[x]++s from rfl]
    simp only [tau_append,g_append]
    linear_combination e + ih hs

lemma g_base (x : ℕ) (hx : x ≤ 2) : |g [x]| ≤ 1.2 ∧ |g (tauT x)| ≤ 1.2 * 1.3 := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  have e0 : g [0] = -cc := by simp [g]
  have e1 : g [1] = 1 - cc := by simp [g]
  have e2 : g [2] = 2 - cc := by simp [g]
  have e3 : g [2, 0, 1] = 3 - 3 * cc := by simp [g]; ring
  interval_cases x
  · rw [show tauT 0 = [1] from rfl, e0, e1, abs_le, abs_le]
    constructor <;> constructor <;> linarith
  · rw [show tauT 1 = [2] from rfl, e1, e2, abs_le, abs_le]
    constructor <;> constructor <;> linarith
  · rw [show tauT 2 = [2, 0, 1] from rfl, e2, e3, abs_le, abs_le]
    constructor <;> constructor <;> linarith

lemma g_growth : ∀ j, ∀ x, x ≤ 2 →
    |g (tau^[j] [x])| ≤ 1.2 * 1.3 ^ j ∧ |g (tau^[j + 1] [x])| ≤ 1.2 * 1.3 ^ (j + 1) := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  intro j
  induction j with
  | zero =>
    intro x hx
    have h := g_base x hx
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
    rw [e, g_rec _ hv, ← e1]
    obtain ⟨h0, h1⟩ := ih x hx
    have hl : 0 < lam := by linarith
    have hp : 0 ≤ (1.3 : ℝ) ^ j := by positivity
    have hA : (lam - 1) * |g (tau^[j + 1] [x])| ≤ (lam - 1) * (1.2 * 1.3 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hB : |g (tau^[j] [x])| / lam ≤ (1.2 * 1.3 ^ j) / lam :=
      div_le_div_of_nonneg_right h0 hl.le
    have hinv : (1.2 * 1.3 ^ j) / lam ≤ 0.5438 * (1.2 * 1.3 ^ j) := by
      rw [div_le_iff₀ hl]
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hl1)]
    have e1' : (1.3 : ℝ) ^ (j + 1) = 1.3 ^ j * 1.3 := pow_succ _ _
    have e2' : (1.3 : ℝ) ^ (j + 1 + 1) = 1.3 ^ j * 1.3 * 1.3 := by rw [pow_succ, pow_succ]
    have hC : (lam - 1) * (1.2 * 1.3 ^ (j + 1)) ≤ 0.8393 * (1.2 * 1.3 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc |(1 - lam) * g (tau^[j + 1] [x]) - g (tau^[j] [x]) / lam|
        ≤ |(1 - lam) * g (tau^[j + 1] [x])| + |g (tau^[j] [x]) / lam| := by
          have h := abs_add_le ((1 - lam) * g (tau^[j + 1] [x])) (-(g (tau^[j] [x]) / lam))
          rwa [← sub_eq_add_neg, abs_neg] at h
      _ = (lam - 1) * |g (tau^[j + 1] [x])| + |g (tau^[j] [x])| / lam := by
          rw [abs_mul, abs_div, abs_of_pos hl, abs_of_neg (by linarith : 1 - lam < 0), neg_sub]
      _ ≤ 1.2 * 1.3 ^ (j + 1 + 1) := by
          linarith [hA, hB, hinv, hC, e1', e2', hp]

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

lemma gL_tok_take (k : ℕ) (hk : k ≤ 2) (r : ℕ) : |gL ((tok k).take r)| ≤ 3 := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  rcases r with _ | r
  · simp [gL]
  · obtain ⟨m, hm, e⟩ : ∃ m, m ≤ 2 ∧ (tok k).take (r + 1) = 1 :: replicate m 0 :=
      ⟨min r k, by omega, by simp [tok, take_replicate]⟩
    have hg : gL (1 :: replicate m 0) = m - cc := by
      simp [gL, count_replicate]
    rw [e, hg, abs_le]
    have h2 : (m : ℝ) ≤ 2 := by exact_mod_cast hm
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
    (h : ∀ x, x ≤ 2 → Bnd (flat (tau^[j] [x])) B)
    (gD : ∀ x, x ≤ 2 → |g (tau^[j] [x])| ≤ D)
    (x : ℕ) (hx : x ≤ 2) :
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


lemma block (j x : ℕ) (hx : x ≤ 2) : Bnd (flat (tau^[j] [x])) (12*1.3^j) := by
  induction j generalizing x with
  | zero =>
    intro i
    simp only [Function.iterate_zero_apply,flat,flatMap_singleton]
    linarith [gL_tok_take x hx i]
  | succ j ih =>
    intro i
    have hp : (0:ℝ) ≤ 1.3^j := by positivity
    rw [pow_succ]
    linarith [liftB j (12*1.3^j) (1.2*1.3^j) (by positivity) (by positivity)
      ih (fun x h => (g_growth j x h).1) x hx i]

lemma Y_succ_eq (J : ℕ) : Y (J + 1) = flat (tau^[J] [2]) := by
  unfold Y
  rw [tauIter_one_succ]

lemma word_prefix_bound (J N : ℕ) (_hN : N ≤ (Y (J + 1)).length + 1) :
    |gL ((0 :: Y (J + 1)).take N)| ≤ 12 * 1.3 ^ J + 4 := by
  rw [Y_succ_eq]
  have h0 : Bnd [0] 1 := by rintro (_|n) <;> norm_num [gL]
  have hp : (0:ℝ) ≤ 1.3^J := by positivity
  exact joinB h0 (block J 2 (by decide)) (by linarith) (by norm_num [gL];linarith) N

/-! ### The length of the words Y -/

/-- The weight of a token: lam^k for the token k. -/
noncomputable def wt (k : ℕ) : ℝ := lam ^ k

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

lemma Phi_iter (J : ℕ) : Phi (tau^[J] [2]) = lam ^ (J + 2) := by
  induction J with
  | zero => simp [Phi, wt]
  | succ J ih =>
    rw [Function.iterate_succ_apply', Phi_tau _ (tauIter_valid J _ valid_two), ih, pow_succ]
    ring

lemma length_ge_Phi (s : List ℕ) (hs : Valid s) : 0.88 * Phi s ≤ ((flat s).length : ℝ) := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  induction s with
  | nil => simp [Phi, flat]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := valid_cons hs
    rw [flat_cons, length_append, show k :: s = [k] ++ s from rfl, Phi_append]
    push_cast
    have := ih hs'
    have hk' : 0.88 * Phi [k] ≤ ((tok k).length : ℝ) := by
      interval_cases k <;> norm_num [Phi,wt,tok] <;> nlinarith
    linarith

lemma Y_length_ge (J : ℕ) : 0.88 * lam ^ (J + 2) ≤ ((Y (J + 1)).length : ℝ) := by
  rw [Y_succ_eq, ← Phi_iter J]
  exact length_ge_Phi _ (tauIter_valid J _ valid_two)

lemma Y_length_mono {m n : ℕ} (h : m ≤ n) : (Y m).length ≤ (Y n).length :=
  (Y_prefix h).length_le

/-! ### Counting along the fixed point -/

lemma Y_letters (n : ℕ) : ∀ x ∈ Y n, x ≤ 1 := by
  intro x hx
  unfold Y at hx
  simp only [flat, mem_flatMap, tok, mem_cons, mem_replicate] at hx
  obtain ⟨k, -, hk⟩ := hx
  omega

lemma W_le (i : ℕ) : W i ≤ 1 := by
  have hi : i < (Y i).length + 1 := by have := Y_length i; omega
  rw [W_eq i i hi]
  rcases i with _ | j
  · simp
  · rw [getD_cons_succ]
    have hj : j < (Y (j + 1)).length := by omega
    rw [getD_eq_getElem _ _ hj]
    exact Y_letters _ _ (getElem_mem hj)

/-- Z(N): the number of letters 0 among the first N letters of W. -/
noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma Z_succ (N : ℕ) : Z (N + 1) = Z N + if W N = 0 then 1 else 0 := Nat.count_succ _ _

lemma O_succ (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma counts_eq (n N : ℕ) (hN : N ≤ (Y n).length + 1) :
    Z N = ((0 :: Y n).take N).count 0 ∧ O N = ((0 :: Y n).take N).count 1 := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    have hN' : N < (0 :: Y n).length := by simp; omega
    have hW : W N = (0 :: Y n)[N] := by
      rw [W_eq n N (by omega), getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Z_succ, O_succ, h1, h2, take_add_one, getElem?_eq_getElem hN',
      count_append, count_append, hW]
    constructor <;> simp [count_singleton]

/-- D(N) = Z(N) - c O(N) is the deviation over the first N letters of W. -/
noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - cc * (O N : ℝ)

lemma D_eq (n N : ℕ) (hN : N ≤ (Y n).length + 1) : D N = gL ((0 :: Y n).take N) := by
  obtain ⟨h1, h2⟩ := counts_eq n N hN
  simp [D, gL, h1, h2]

lemma O_add_Z (N : ℕ) : O N + Z N = N := by
  induction N with
  | zero => simp [O, Z]
  | succ N ih =>
    rw [O_succ, Z_succ]
    have := W_le N
    split_ifs <;> omega

lemma pow_bound (J : ℕ) (hJ : 11 ≤ J) : 38 * 1.3 ^ J + 13 < lam ^ J := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  induction J, hJ using Nat.le_induction with
  | base =>
    have : (1.8392 : ℝ) ^ 11 ≤ lam ^ 11 := pow_le_pow_left₀ (by norm_num) hl1 11
    norm_num at this ⊢
    linarith
  | succ J hJ ih =>
    rw [pow_succ, pow_succ]
    have hp : 0 ≤ lam ^ J := by positivity
    nlinarith

lemma Y11_length : (Y 11).length = 1431 := by decide +kernel

lemma lam_pow_succ_ge (J : ℕ) : 1.8392 * lam ^ J ≤ lam ^ (J + 1) := by
  obtain ⟨hl1, -, -⟩ := lam_spec
  have hp : 0 ≤ lam ^ J := by positivity
  rw [pow_succ]
  nlinarith

lemma level_real (J : ℕ) (L N : ℝ) (hL : 0.88 * lam ^ (J + 1) ≤ L) (hLN : L + 1 < N) :
    1.6184 * lam ^ J < N := by
  obtain ⟨hl1, -, -⟩ := lam_spec
  have h2 := lam_pow_succ_ge J
  have hp : 0 ≤ lam ^ J := by positivity
  linarith

/-- For N > 1432 there is a level J >= 11 with 1.6184 lam^J < N and |D(N)| <= 12 1.3^J + 4. -/
lemma level (N : ℕ) (hN : 1432 < N) :
    ∃ J, 11 ≤ J ∧ 1.6184 * lam ^ J < (N : ℝ) ∧ |D N| ≤ 12 * 1.3 ^ J + 4 := by
  have hex : ∃ J, N ≤ (Y (J + 1)).length + 1 := ⟨N, by have := Y_length (N + 1); omega⟩
  classical
  have hJN : N ≤ (Y (Nat.find hex + 1)).length + 1 := Nat.find_spec hex
  have h11 := Y11_length
  have hJ11 : 11 ≤ Nat.find hex := by
    by_contra h
    have := Y_length_mono (show Nat.find hex + 1 ≤ 11 by omega)
    omega
  have hmin : (Y (Nat.find hex)).length + 1 < N := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    omega
  have hlen := Y_length_ge (Nat.find hex - 1)
  rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega,
    show Nat.find hex - 1 + 2 = Nat.find hex + 1 by omega] at hlen
  refine ⟨Nat.find hex, hJ11, ?_, ?_⟩
  · exact level_real _ _ _ hlen (by exact_mod_cast hmin)
  · rw [D_eq (Nat.find hex + 1) N hJN]
    exact word_prefix_bound _ N hJN

/-- Over every prefix of W longer than 1432 letters, |D| < N / 5. -/
lemma D_small (N : ℕ) (hN : 1432 < N) : |D N| < (N : ℝ) / 5 := by
  obtain ⟨J, hJ, hNr, hD⟩ := level N hN
  have hp := pow_bound J hJ
  linarith

/-- |D(N)|^2 <= 28900 N for sufficiently large N. -/
lemma D_sq (N : ℕ) (h : 1433 ≤ N) : D N ^ 2 ≤ 28900 * N := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  obtain ⟨J, hJ, hNr, hD⟩ := level N h
  have hp : 0 ≤ (1.3 : ℝ) ^ J := by positivity
  have h1 : D N ^ 2 ≤ (12 * 1.3 ^ J + 4) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have h2 : ((1.3 : ℝ) ^ J) ^ 2 ≤ lam ^ J := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) J
  have h3 : (1 : ℝ) ≤ 1.3 ^ J := one_le_pow₀ (by norm_num)
  have h4 : (12 * 1.3 ^ J + 4) ^ 2 ≤ 256 * ((1.3 : ℝ) ^ J) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by positivity : (0 : ℝ) ≤ 7 * 1.3 ^ J + 1)]
  have hlp : 0 ≤ lam ^ J := by positivity
  clear hD
  linarith

/-! ### The positions of 0 -/

/-- The limit, (1 + c)/c = (lam^2 + 1)/(lam^2 - 1) = lam = 1.83928... -/
noncomputable def m0 : ℝ := (1 + cc) / cc

lemma m0_bounds : 1.8392 ≤ m0 ∧ m0 ≤ 1.8395 := by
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

/-- A linear scan of a word, checking 10000 (t + 1) < 28392 Z(t + 1) at each letter 0. -/
def chk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, z =>
    if x = 0 then decide (10000 * (t + 1) < 28392 * (z + 1)) && chk l (t + 1) (z + 1)
    else chk l (t + 1) z

lemma chk_spec : ∀ (L : List ℕ) (t z : ℕ), chk L t z = true →
    ∀ i < L.length, L.getD i 0 = 0 →
      10000 * (t + i + 1) < 28392 * (z + (L.take (i + 1)).count 0) := by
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

lemma chk_word : chk (0 :: Y 11) 0 0 = true := by decide +kernel

lemma check_small : ∀ t < 1432, (0 :: Y 11).getD t 0 = 0 →
    10000 * (t + 1) < 28392 * ((0 :: Y 11).take (t + 1)).count 0 := by
  intro t ht hW
  have h := chk_spec (0 :: Y 11) 0 0 chk_word t (by simp [Y11_length]; omega) hW
  simpa using h

lemma bound_small (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 1432) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := m0_bounds
  let t := Nat.nth (fun i => W i = 0) (n - 1)
  have ht : t+1=a n := rfl
  have hlen := Y11_length
  have hc := check_small t (by omega)
    (by rw [← W_eq 11 t (by omega)];exact Nat.nth_mem_of_infinite zeros_infinite _)
  simp only [← (counts_eq 11 (a n) (by omega)).1,ht,(a_spec n hn).1] at hc
  have hle : n ≤ a n := by have := O_add_Z (a n); have := (a_spec n hn).1;omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc' : (10000 : ℝ) * (a n) < 28392 * n := by
    exact_mod_cast hc
  have hle' : (n : ℝ) ≤ a n := by exact_mod_cast hle
  have h1 : (a n : ℝ) / n < 2.8392 := by
    rw [div_lt_iff₀ hnpos]
    linarith
  have h2 : 1 ≤ (a n : ℝ) / n := by
    rw [le_div_iff₀ hnpos]
    linarith
  constructor <;> linarith

lemma bound_large (n : ℕ) (hn : 1 ≤ n) (ha : 1432 < a n) :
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

end OMA.S_oeis_a288634

open OMA.S_oeis_a288634 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288634.main := by
  obtain ⟨hm1, hm2⟩ := m0_bounds
  obtain ⟨hc1, hc2⟩ := cc_bounds
  have hc : 0 < cc := by linarith
  have hbound : ∀ n : ℕ, 1 ≤ n → -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
    intro n hn
    exact (le_or_gt (a n) 1432).elim (bound_small n hn) (bound_large n hn)
  refine ⟨m0, ⟨by linarith, by linarith⟩, ?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (28900 * 3 / cc ^ 2)).sqrt
  rw [Real.sqrt_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1433] with n hnLarge
  have hn : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hZ, hO⟩ := a_spec n hn
  have hle : n ≤ a n := by have := O_add_Z (a n); omega
  have hsq := D_sq (a n) (le_trans hnLarge hle)
  have hb := hbound n hn
  have ha3 : (a n : ℝ) ≤ 3 * n := by
    have h1 : (a n : ℝ) / n < 2.8395 := by linarith [hb.1]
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
  have e2 : 28900 * 3 / cc ^ 2 * (cc ^ 2 * (n : ℝ) ^ 2) = 28900 * 3 * n ^ 2 := by
    field_simp
  rw [e2]
  nlinarith [hD3, hnpos]
