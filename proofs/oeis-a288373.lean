import OMAStatements.S_oeis_a288373

namespace OMA.S_oeis_a288373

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

lemma step_one (u : List ℕ) : ∀ w, step (u ++ 1 :: w) = step (u ++ [1]) ++ step w := by
  intro w
  induction u using step_rec <;> simp_all [step]

/-! ### Tokens -/

/-- The token k is the word 0^k 1. -/
def tok (k : ℕ) : List ℕ := replicate k 0 ++ [1]

/-- The word of a list of tokens. -/
def flat (s : List ℕ) : List ℕ := s.flatMap tok

/-- The images of the tokens: 01 -> 001, 001 -> 0001.01, 0001 -> 0001.001. -/
def tauT : ℕ → List ℕ
  | 1 => [2]
  | 2 => [3, 1]
  | _ => [3, 2]

/-- The token morphism. -/
def tau (s : List ℕ) : List ℕ := s.flatMap tauT

/-- All tokens are 1, 2 or 3. -/
def Valid (s : List ℕ) : Prop := ∀ k ∈ s, 1 ≤ k ∧ k ≤ 3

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

lemma valid_cons {k : ℕ} {s : List ℕ} (h : Valid (k :: s)) : (1 ≤ k ∧ k ≤ 3) ∧ Valid s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma step_tok (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 3) : step (tok k) = flat (tauT k) := by
  obtain ⟨h1, h3⟩ := hk
  interval_cases k <;> rfl

lemma step_flat (s : List ℕ) (hs : Valid s) : step (flat s) = flat (tau s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := valid_cons hs
    rw [flat_cons, tau_cons, flat_append, tok, append_assoc,
      show [1] ++ flat s = 1 :: flat s from rfl, step_one, ← tok, step_tok k hk, ih hs']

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

lemma valid_three : Valid [3] := by
  intro x hx
  simp at hx
  omega

lemma iter_eq (n : ℕ) : iter (n + 1) = flat (tau^[n] [3]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1 + 1) = step (iter (n + 1)) from rfl, ih,
      step_flat _ (tauIter_valid n _ valid_three), Function.iterate_succ_apply']

/-! ### The fixed point -/

lemma tauIter_succ_three (n : ℕ) : tau^[n + 1] [3] = tau^[n] [3] ++ tau^[n] [2] := by
  rw [Function.iterate_succ_apply, tau_single, show tauT 3 = [3] ++ [2] from rfl, tauIter_append]

lemma iter_prefix_succ (n : ℕ) : iter n <+: iter (n + 1) := by
  cases n with
  | zero => exact ⟨[0, 1], rfl⟩
  | succ n =>
    rw [iter_eq n, iter_eq (n + 1), tauIter_succ_three, flat_append]
    exact prefix_append _ _

lemma iter_prefix {m n : ℕ} (h : m ≤ n) : iter m <+: iter n := by
  induction n, h using Nat.le_induction with
  | base => exact prefix_refl _
  | succ n _ ih => exact ih.trans (iter_prefix_succ n)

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

lemma iter_length (n : ℕ) : n + 2 ≤ (iter n).length := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    cases n with
    | zero => simp [iter, step]
    | succ n =>
      rw [iter_eq (n + 1), tauIter_succ_three, flat_append, length_append, ← iter_eq n]
      have := flat_length_pos (tau^[n] [2]) (tauIter_ne_nil n [2] (by simp))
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

lemma lam_exists : ∃ x : ℝ, 1.8019 ≤ x ∧ x ≤ 1.802 ∧ x ^ 3 - x ^ 2 - 2 * x + 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - 2 * x + 1) (Set.Icc 1.8019 1.802) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.8019 : ℝ) ≤ 1.802 by norm_num) hc
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := @h 0 (by constructor <;> norm_num)
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root of the token morphism, 2 cos(pi/7) = 1.80193... -/
noncomputable def lam : ℝ := Classical.choose lam_exists

lemma lam_spec : 1.8019 ≤ lam ∧ lam ≤ 1.802 ∧ lam ^ 3 - lam ^ 2 - 2 * lam + 1 = 0 :=
  Classical.choose_spec lam_exists

/-- The limiting number of letters 0 per letter 1. -/
noncomputable def cc : ℝ := lam ^ 2 - 1

lemma cc_bounds : 2.24684 ≤ cc ∧ cc ≤ 2.24721 := by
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
    g (tau (tau s)) = (1 - lam) * g (tau s) + g s / lam := by
  obtain ⟨hl1, -, hp⟩ := lam_spec
  have hl : 0 < lam := by linarith
  induction s with
  | nil => simp [tau,g]
  | cons x s ih =>
    obtain ⟨⟨hx,hx'⟩,hs⟩ := valid_cons hs
    have eq : g (tau (tau [x])) = (1-lam)*g (tau [x])+g [x]/lam := by
      interval_cases x <;> norm_num [g,tau,tauT,cc] <;> field_simp
      · linear_combination (-lam-2)*hp
      · linear_combination (-2*lam-3)*hp
      · linear_combination (-2*lam-4)*hp
    rw [show x::s=[x]++s from rfl]
    simp only [tau_append,g_append]
    linear_combination eq + ih hs

lemma g_growth : ∀ j, ∀ x, 1 ≤ x → x ≤ 3 →
    |g (tau^[j] [x])| ≤ 1.25 * 1.25 ^ j ∧ |g (tau^[j + 1] [x])| ≤ 1.25 * 1.25 ^ (j + 1) := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  obtain ⟨hc1, hc2⟩ := cc_bounds
  intro j
  induction j with
  | zero =>
    intro x hx1 hx3
    interval_cases x <;> norm_num [g,tau,tauT,abs_le] <;> repeat' first | constructor | linarith
  | succ j ih =>
    intro x hx1 hx3
    refine ⟨(ih x hx1 hx3).2, ?_⟩
    have hv : Valid (tau^[j] [x]) := tauIter_valid j _ (by intro y hy; simp at hy; omega)
    have e : tau^[j + 1 + 1] [x] = tau (tau (tau^[j] [x])) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have e1 : tau^[j + 1] [x] = tau (tau^[j] [x]) := Function.iterate_succ_apply' _ _ _
    rw [e, g_rec _ hv, ← e1]
    obtain ⟨h0, h1⟩ := ih x hx1 hx3
    have hl : 0 < lam := by linarith
    have hp : 0 ≤ (1.25 : ℝ) ^ j := by positivity
    have ha : |1-lam| ≤ 0.802 := by rw [abs_le];constructor <;> linarith
    have hb : |1/lam| ≤ 0.555 := by rw [abs_of_pos (by positivity),div_le_iff₀ hl];linarith
    rw [div_eq_mul_one_div]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    refine (add_le_add (mul_le_mul ha h1 (abs_nonneg _) (by norm_num))
      (mul_le_mul h0 hb (abs_nonneg _) (by positivity))).trans ?_
    simp only [pow_succ]
    linarith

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

lemma gL_tok_take (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 3) (r : ℕ) : |gL ((tok k).take r)| ≤ 3 := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  rcases le_or_gt r k with h | h
  · have e : (tok k).take r = replicate r 0 := by
      rw [tok, take_append_of_le_length (by simp; omega), take_replicate,
        min_eq_left h]
    have hg : gL (replicate r 0) = r := by
      simp [gL, count_replicate]
    rw [e, hg, abs_le]
    have : (r : ℝ) ≤ 3 := by exact_mod_cast (show r ≤ 3 by omega)
    constructor <;> linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  · rw [take_of_length_le (by simp [tok]; omega), gL_tok, g_single]
    obtain ⟨h1, h3⟩ := hk
    have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have h3' : (k : ℝ) ≤ 3 := by exact_mod_cast h3
    rw [abs_le]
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

lemma block (j : ℕ) (x : ℕ) (hx : 1 ≤ x ∧ x ≤ 3) :
    Bnd (flat (tau^[j] [x])) (10 * 1.25^j) := by
  induction j generalizing x with
  | zero =>
    intro i
    simp only [Function.iterate_zero_apply,flat,flatMap_singleton]
    linarith [gL_tok_take x hx i]
  | succ j ih =>
    have hp : (0 : ℝ) ≤ 1.25^j := by positivity
    have e (s : List ℕ) (hv : Valid s) :
        Bnd (flat (tau^[j] s)) ((10+1.25*s.length)*1.25^j) := by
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
          linarith [(g_growth j k hk.1 hk.2).1]
    rw [Function.iterate_succ_apply,tau_single]
    have hlen : ((tauT x).length : ℝ) ≤ 2 := by obtain ⟨a,b⟩ := hx; interval_cases x <;> norm_num [tauT]
    intro i
    rw [pow_succ]
    nlinarith [e _ (tauT_valid x) i]

lemma iter_prefix_bound (J N : ℕ) (_hN : N ≤ (iter (J + 1)).length) :
    |gL ((iter (J + 1)).take N)| ≤ 10 * 1.25 ^ J + 3 := by
  rw [iter_eq]
  linarith [block J 3 (by decide) N]

/-! ### The length of the iterates -/

/-- The weight of a token: lam - 1, lam (lam - 1), lam for the tokens 1, 2, 3. -/
noncomputable def wt (k : ℕ) : ℝ := if k = 1 then lam - 1 else if k = 2 then lam * (lam - 1) else lam

/-- The weight of a token list; tau multiplies it by lam. -/
noncomputable def Phi (s : List ℕ) : ℝ := (s.map wt).sum

lemma Phi_append (u v : List ℕ) : Phi (u ++ v) = Phi u + Phi v := by
  simp [Phi]

lemma Phi_tau (s : List ℕ) (hs : Valid s) : Phi (tau s) = lam * Phi s := by
  obtain ⟨-, -, hp⟩ := lam_spec
  induction s with
  | nil => simp [Phi, tau]
  | cons k s ih =>
    obtain ⟨⟨hk1, hk3⟩, hs'⟩ := valid_cons hs
    rw [tau_cons, Phi_append, ih hs', show k :: s = [k] ++ s from rfl, Phi_append, mul_add]
    congr 1
    interval_cases k <;> simp [Phi, tauT, wt] <;>
      first | ring1 | linear_combination (-1 : ℝ) * hp

lemma Phi_iter (J : ℕ) : Phi (tau^[J] [3]) = lam ^ (J + 1) := by
  induction J with
  | zero => simp [Phi, wt]
  | succ J ih =>
    rw [Function.iterate_succ_apply', Phi_tau _ (tauIter_valid J _ valid_three), ih, pow_succ]
    ring

lemma length_ge_Phi (s : List ℕ) (hs : Valid s) : 5 / 3 * Phi s ≤ ((flat s).length : ℝ) := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  induction s with
  | nil => simp [Phi, flat]
  | cons k s ih =>
    obtain ⟨⟨hk1, hk3⟩, hs'⟩ := valid_cons hs
    rw [flat_cons, length_append, show k :: s = [k] ++ s from rfl, Phi_append]
    push_cast
    have := ih hs'
    have hk : 5 / 3 * Phi [k] ≤ ((tok k).length : ℝ) := by
      interval_cases k <;> simp [Phi, wt, tok] <;> norm_num <;> nlinarith
    linarith

lemma iter_length_ge (J : ℕ) : 5 / 3 * lam ^ (J + 1) ≤ ((iter (J + 1)).length : ℝ) := by
  rw [iter_eq J, ← Phi_iter J]
  exact length_ge_Phi _ (tauIter_valid J _ valid_three)

lemma iter_length_mono {m n : ℕ} (h : m ≤ n) : (iter m).length ≤ (iter n).length :=
  (iter_prefix h).length_le

/-! ### Counting along the fixed point -/

lemma iter_letters (n : ℕ) : ∀ x ∈ iter n, x ≤ 1 := by
  intro x hx
  cases n with
  | zero => simp [iter] at hx; omega
  | succ n =>
    rw [iter_eq] at hx
    simp only [flat, mem_flatMap, tok, mem_append, mem_replicate,
      mem_singleton] at hx
    obtain ⟨k, -, hk⟩ := hx
    omega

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
    constructor <;> simp [count_singleton]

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

lemma pow_bound (J : ℕ) (hJ : 10 ≤ J) : 30 * 1.25 ^ J + 9 < lam ^ J := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  induction J, hJ using Nat.le_induction with
  | base =>
    have : (1.8019 : ℝ) ^ 10 ≤ lam ^ 10 := pow_le_pow_left₀ (by norm_num) hl1 10
    norm_num at this ⊢
    linarith
  | succ J hJ ih =>
    rw [pow_succ, pow_succ]
    have hp : 0 ≤ lam ^ J := by positivity
    nlinarith

lemma iter10_length : (iter 10).length = 793 := by decide +kernel

/-- For N > 793 there is a level J >= 10 with (5/3) lam^J < N and |D(N)| <= 10 1.25^J + 3. -/
lemma level (N : ℕ) (hN : 793 < N) :
    ∃ J, 10 ≤ J ∧ 5 / 3 * lam ^ J < (N : ℝ) ∧ |D N| ≤ 10 * 1.25 ^ J + 3 := by
  have hex : ∃ J, N ≤ (iter (J + 1)).length := ⟨N, by have := iter_length (N + 1); omega⟩
  classical
  have hJN : N ≤ (iter (Nat.find hex + 1)).length := Nat.find_spec hex
  have h9 := iter10_length
  have hJ10 : 10 ≤ Nat.find hex := by
    by_contra h
    have := iter_length_mono (show Nat.find hex + 1 ≤ 10 by omega)
    omega
  have hmin : (iter (Nat.find hex)).length < N := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    omega
  have hlen := iter_length_ge (Nat.find hex - 1)
  rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hlen
  refine ⟨Nat.find hex, hJ10, ?_, ?_⟩
  · have : ((iter (Nat.find hex)).length : ℝ) < N := by exact_mod_cast hmin
    linarith
  · rw [D_eq (Nat.find hex + 1) N hJN]
    exact iter_prefix_bound _ N hJN

/-- Over every prefix of W longer than 793 letters, |D| < N / 5. -/
lemma D_small (N : ℕ) (hN : 793 < N) : |D N| < (N : ℝ) / 5 := by
  obtain ⟨J, hJ, hNr, hD⟩ := level N hN
  have hp := pow_bound J hJ
  linarith

/-- |D(N)|^2 <= 6084 N for sufficiently large N. -/
lemma D_sq (N : ℕ) (h : 794 ≤ N) : D N ^ 2 ≤ 6084 * N := by
  obtain ⟨hl1, hl2, -⟩ := lam_spec
  obtain ⟨J, hJ, hNr, hD⟩ := level N h
  have hp : 0 ≤ (1.25 : ℝ) ^ J := by positivity
  have h1 : D N ^ 2 ≤ (10 * 1.25 ^ J + 3) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have h2 : ((1.25 : ℝ) ^ J) ^ 2 ≤ lam ^ J := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) J
  rify at h
  nlinarith [sq_nonneg ((1.25 : ℝ) ^ J - 1)]

/-! ### The positions of 0 -/

/-- The limit, (1 + c)/c = lam^2/(lam^2 - 1) = 1.44504... -/
noncomputable def m0 : ℝ := (1 + cc) / cc

lemma m0_bounds : 1.4449 ≤ m0 ∧ m0 ≤ 1.4451 := by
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

/-- A linear scan of a word, checking 10000 (t + 1) < 24449 Z(t + 1) at each letter 0. -/
def chk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, z =>
    if x = 0 then decide (10000 * (t + 1) < 24449 * (z + 1)) && chk l (t + 1) (z + 1)
    else chk l (t + 1) z

lemma chk_spec : ∀ (L : List ℕ) (t z : ℕ), chk L t z = true →
    ∀ i < L.length, L.getD i 0 = 0 →
      10000 * (t + i + 1) < 24449 * (z + (L.take (i + 1)).count 0) := by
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

lemma chk_iter : chk (iter 10) 0 0 = true := by decide +kernel

lemma check_small : ∀ t < 793, (iter 10).getD t 0 = 0 →
    10000 * (t + 1) < 24449 * ((iter 10).take (t + 1)).count 0 := by
  intro t ht hW
  have h := chk_spec (iter 10) 0 0 chk_iter t (by rw [iter10_length]; exact ht) hW
  simpa using h

lemma bound_small (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 793) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := m0_bounds
  let t := Nat.nth (fun i => W i = 0) (n - 1)
  have ht : t+1=a n := rfl
  have hlen := iter10_length
  have hc := check_small t (by omega)
    (by rw [← W_eq 10 t (by omega)];exact Nat.nth_mem_of_infinite zeros_infinite _)
  simp only [← (counts_eq 10 (a n) (by omega)).1,ht,(a_spec n hn).1] at hc
  have hle : n ≤ a n := by have := O_add_Z (a n); have := (a_spec n hn).1;omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc' : (10000 : ℝ) * (a n) < 24449 * n := by
    exact_mod_cast hc
  have hle' : (n : ℝ) ≤ a n := by exact_mod_cast hle
  have h1 : (a n : ℝ) / n < 2.4449 := by
    rw [div_lt_iff₀ hnpos]
    linarith
  have h2 : 1 ≤ (a n : ℝ) / n := by
    rw [le_div_iff₀ hnpos]
    linarith
  constructor <;> linarith

lemma bound_large (n : ℕ) (hn : 1 ≤ n) (ha : 793 < a n) :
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

end OMA.S_oeis_a288373

open OMA.S_oeis_a288373 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288373.main := by
  obtain ⟨hm1, hm2⟩ := m0_bounds
  obtain ⟨hc1, hc2⟩ := cc_bounds
  have hc : 0 < cc := by linarith
  have hbound : ∀ n : ℕ, 1 ≤ n → -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
    intro n hn
    exact (le_or_gt (a n) 793).elim (bound_small n hn) (bound_large n hn)
  refine ⟨m0, ⟨by linarith, by linarith⟩, ?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (6084 * 3 / cc ^ 2)).sqrt
  rw [Real.sqrt_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 794] with n hnLarge
  have hn : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hZ, hO⟩ := a_spec n hn
  have hle : n ≤ a n := by have := O_add_Z (a n); omega
  have ha1 : (1 : ℝ) ≤ a n := by exact_mod_cast (le_trans hn hle)
  have hsq := D_sq (a n) (le_trans hnLarge hle)
  have hb := hbound n hn
  have ha3 : (a n : ℝ) ≤ 3 * n := by
    have h1 : (a n : ℝ) / n < 2.4451 := by linarith [hb.1]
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
  have e2 : 6084 * 3 / cc ^ 2 * (cc ^ 2 * (n : ℝ) ^ 2) = 6084 * 3 * n ^ 2 := by
    field_simp
  rw [e2]
  nlinarith [hD3, hnpos]
