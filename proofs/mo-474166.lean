import OMAStatements.S_mo_474166

/-!
# Proof of MathOverflow 474166 (Binomial-Free Algorithm for OEIS A329369)

Problem: Mikhail Kurkov's conjectured binomial-free algorithm `a1(n)` for OEIS A329369
(MathOverflow 474166), characterized by `a(0) = 1` and
`a(2^m (2k + 1)) = ∑_{j=0}^m C(m + 1, j) a(2^j k)` (Ehrenborg and Steingrimsson, Prop. 2.5).
Credit: @bdolan02

Proof overview:
1. `a (2 * k + 1) = a k`, so `a n = a A` where `A` is the odd part of `n + 1` minus one.
2. Writing `T v d b = ∑_{u<d} C(d, u) v (b + u)`, Pascal's identity shows that the `j` loop
   keeps `v2 (d + 1) = T v3 d (b + 1)` and `v4 (m + 1) = T v3 (m + 1) 1`.
3. Induction on the loop building `v1`: every nonzero `A = 2^B (2k + 1)` prepends `B` to the
   list for `2^B k`, and after that list has been processed `v3 (r + 1) = a (2^r k)`.
-/

namespace OMA.P_mo_474166

open OMA.S_mo_474166

/-- The binomial transform of `v` from `b`, without its top term. -/
def T (v : ℕ → ℕ) (d b : ℕ) : ℕ := ∑ u ∈ Finset.range d, d.choose u * v (u + b)

lemma T_succ (v : ℕ → ℕ) (d b : ℕ) :
    T v (d + 1) b = T v d b + T v d (b + 1) + v (d + b) := by
  have h := Finset.sum_choose_succ_mul (fun u _ => v (u + b)) d
  simp [Finset.sum_range_succ, T, add_assoc, add_comm 1] at h ⊢
  linarith

/-- One new entry of `v2`, computed from the previous vector `f`. -/
lemma step {v f : ℕ → ℕ} {n d : ℕ} (h1 : f 1 = v n) (h2 : f 2 = v (n + 1))
    (hf : ∀ d b, 2 ≤ d → d + b = n → f (d + 1) = T v d (b + 1)) (hd : 2 ≤ d) :
    ∀ b, d + b = n + 1 → f 1 + d * f 2 + ∑ s ∈ Finset.Ico 3 (d + 1), f s = T v d (b + 1) := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro b hb
    obtain rfl : n = b + 1 := by omega
    simp [T, Finset.sum_range_succ, h1, h2, add_comm]
  | succ d hd ih =>
    intro b hb
    rw [Finset.sum_Ico_succ_top (by omega), T_succ, ← hf d b hd (by omega), ← ih (b + 1) (by omega),
      show d + (b + 1) = n + 1 by omega, ← h2]
    ring

lemma jfold (v w : ℕ → ℕ) (n : ℕ) :
    let r := (List.range (n + 1)).foldl (fun s t => jStep v s (t + 2)) (fun _ => 0, v, w)
    r.2.2 = r.1 ∧ r.1 1 = v (n + 1) ∧ r.1 2 = v (n + 2) ∧
      (∀ d b, 2 ≤ d → d + b = n + 1 → r.1 (d + 1) = T v d (b + 1)) ∧
      ∀ m ≤ n + 1, r.2.1 (m + 1) = T v (m + 1) 1 := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, rfl, fun d b _ _ => by omega, fun m hm => ?_⟩
    interval_cases m <;> simp [jStep, T, List.range_succ, Finset.sum_range_succ]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    generalize (List.range (n + 1)).foldl (fun s t => jStep v s (t + 2)) (fun _ => 0, v, w) = r at ih ⊢
    obtain ⟨h0, h1, h2, hk, hm⟩ := ih
    have gk : ∀ d b, 2 ≤ d → d + b = n + 2 →
        (jStep v r (n + 3)).1 (d + 1) = T v d (b + 1) := fun d b hd hb => by
      simpa (disch := omega) only [jStep, h0, if_neg, if_pos, Nat.add_sub_cancel]
        using step h1 h2 hk hd b hb
    refine ⟨rfl, rfl, rfl, gk, fun m hm' => ?_⟩
    change Function.update r.2.1 (n + 3) _ (m + 1) = _
    obtain rfl | h := eq_or_lt_of_le hm'
    · rw [Function.update_self]
      exact step (v := v) (n := n + 2) rfl rfl gk (by omega) 0 (by omega)
    · rw [Function.update_of_ne (by omega)]
      exact hm m (by omega)

lemma pv (B k : ℕ) : padicValNat 2 (2 ^ B * (2 * k + 1)) = B := by
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

lemma decomp {f A : ℕ} (h0 : A ≠ 0) (hf : A ≤ f + 1) :
    ∃ B k, A = 2 ^ B * (2 * k + 1) ∧ vals (f + 1) A = B :: vals f (2 ^ B * k) ∧
      2 ^ B * k ≤ f ∧ ∀ b, 2 ^ b ∣ A → b ≤ B := by
  obtain ⟨B, m, ⟨k, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd h0
  refine ⟨B, k, rfl, ?_, ?_, fun b hb => by simpa only [pv] using (padicValNat_dvd_iff_le h0).1 hb⟩
  · rw [vals, if_neg h0, pv, pow_succ, Nat.mul_div_mul_left _ _ (by positivity),
      show (2 * k + 1) / 2 = k by omega, mul_comm k]
  · have := Nat.one_le_two_pow (n := B)
    rw [show 2 ^ B * (2 * k + 1) = 2 * (2 ^ B * k) + 2 ^ B by ring] at hf
    omega

/-- After the list for `2 ^ B * k` has been processed, `v3` holds `a (2 ^ r * k)`. -/
lemma outer {a : ℕ → ℕ} (ha0 : a 0 = 1)
    (hrec : ∀ m k : ℕ, a (2 ^ m * (2 * k + 1)) =
      ∑ j ∈ Finset.range (m + 1), (m + 1).choose j * a (2 ^ j * k)) :
    ∀ f B k, 1 ≤ B → 2 ^ B * k ≤ f → ∀ t : List ℕ,
      let l := (vals f (2 ^ B * k)).reverse
      ∀ r ≤ B, (if l.length = 0 then fun _ => 1 else
        ((List.range l.length).foldl (iStep (l ++ B :: t)) 0).2.1) (r + 1) = a (2 ^ r * k) := by
  intro f
  induction f with
  | zero =>
    intro B k _ h
    obtain rfl : k = 0 := by simpa using h
    simp [vals, ha0]
  | succ f ih =>
    intro B k hB hle t l r hr
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · simp [l, vals, ha0]
    obtain ⟨C, j, hC, hv, hj, hmax⟩ := decomp (by positivity) hle
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (hmax B (dvd_mul_right _ _))
    obtain rfl : k = 2 ^ c * (2 * j + 1) :=
      Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos B) (by rw [hC, pow_add, mul_assoc])
    have h3 := ih (B + c) j (by omega) hj (B :: t)
    dsimp only at h3
    simp only [l, hv, List.reverse_cons, List.length_append, List.length_singleton, Nat.succ_ne_zero,
      if_false, List.append_assoc, List.singleton_append, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, iStep]
    generalize (vals f (2 ^ (B + c) * j)).reverse = l' at h3 ⊢
    generalize (List.range l'.length).foldl (iStep (l' ++ (B + c) :: B :: t)) 0 = st at h3 ⊢
    rw [if_pos (by simp), show (l' ++ (B + c) :: B :: t).getD l'.length 0 = B + c by simp,
      show (l' ++ (B + c) :: B :: t).getD (l'.length + 1) 0 = B by simp]
    obtain ⟨b, hb⟩ : ∃ b, B + c = b + 1 := ⟨B + c - 1, by omega⟩
    rw [show r + 1 + (B + c) - B = r + c + 1 by omega]
    rw [hb] at h3 ⊢
    rw [(jfold _ _ b).2.2.2.2 (r + c) (by omega), ← mul_assoc, ← pow_add, hrec]
    exact Finset.sum_congr rfl fun u hu => congrArg _ (h3 u (by simp at hu; omega))

end OMA.P_mo_474166

open OMA.S_mo_474166 OMA.P_mo_474166 in
theorem OMA.solution : type_of% @OMA.S_mo_474166.main := by
  intro a ha0 hrec n
  obtain ⟨s, m, ⟨u, rfl⟩, h⟩ := Nat.exists_eq_two_pow_mul_odd n.succ_ne_zero
  replace h : n + 1 = 2 ^ s * (2 * u + 1) := h
  have hs : ∀ s, a (2 ^ s * (2 * u + 1) - 1) = a (2 * u) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have : 0 < 2 ^ s * (2 * u + 1) := by positivity
      have hodd := hrec 0 (2 ^ s * (2 * u + 1) - 1)
      simp at hodd
      rw [← ih, ← hodd, pow_succ', mul_assoc]
      congr 1
      omega
  have hn : a n = a (2 * u) := by
    rw [← hs s, ← h, Nat.add_sub_cancel]
  simp only [a1]
  rw [hn, h, pv, Nat.mul_div_cancel_left _ (by positivity), Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp [ha0]
  obtain ⟨B, k, hA, hv, hle, hmax⟩ := decomp (f := 2 * u - 1) (A := 2 * u) (by omega) (by omega)
  have hB : 1 ≤ B := hmax 1 (dvd_mul_right 2 u)
  have h3 := outer ha0 hrec _ B k hB hle []
  dsimp only at h3
  rw [show 2 * u - 1 + 1 = 2 * u by omega] at hv
  rw [if_neg (by omega), hv, List.reverse_cons]
  simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil, iStep, Nat.add_sub_cancel]
  generalize (vals (2 * u - 1) (2 ^ B * k)).reverse = l' at h3 ⊢
  generalize (List.range l'.length).foldl (iStep (l' ++ [B])) 0 = st at h3
  rw [show (l' ++ [B]).getD l'.length 0 = B by simp]
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  obtain ⟨-, h1, h2, hk, -⟩ := jfold (if l'.length = 0 then fun _ => 1 else st.2.1) st.2.2 b
  change _ = (∑ s ∈ Finset.Ico 1 (b + 3), _) + _
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega), hA, hrec]
  refine Eq.trans ?_ ((step h1 h2 hk (d := b + 2) (by omega) 0 (by omega)).symm.trans (by ring))
  exact Finset.sum_congr rfl fun u hu => (congrArg _ (h3 u (by simp at hu; omega))).symm
